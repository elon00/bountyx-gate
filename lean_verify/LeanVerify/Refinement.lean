import LeanVerify.Correctness
namespace LeanVerify
def bountyx_gateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (bountyx_gateMint bountyx_gateInit 2 (2 * bountyx_gateUnitCostWei)).isSome = true := by decide
example : bountyx_gateMint { bountyx_gateInit with locked := 2 } 1 bountyx_gateUnitCostWei = none := by decide
example : bountyx_gateAcceptOwner bountyx_gateInit 0 = none := by decide
end LeanVerify
