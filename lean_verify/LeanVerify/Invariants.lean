import LeanVerify.Transitions
namespace LeanVerify
def bountyx_gateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= bountyx_gateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
