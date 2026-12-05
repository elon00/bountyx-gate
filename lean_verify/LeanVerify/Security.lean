import LeanVerify.Invariants
namespace LeanVerify
theorem bountyx_gate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : bountyx_gateMint st amt val = none := by
  simp [bountyx_gateMint, hLock]

theorem bountyx_gate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * bountyx_gateUnitCostWei) : bountyx_gateMint st amt val = none := by
  unfold bountyx_gateMint
  simp [Nat.not_le_of_lt hUnder]

theorem bountyx_gate_zero_owner_rejected (st : ContractState) :
    bountyx_gateAcceptOwner st 0 = none := by
  simp [bountyx_gateAcceptOwner]
end LeanVerify
