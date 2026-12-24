import Refine.LargeEngine.Proof.Supply.Groups
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Supply Calls large_engine
theorem dealing_holds : Dealing := by
  intro W t me count first code st s out l without y sound hp hc hme hs fit trio ho hl hy
  have : Fact SeedEngine.Words64 := ⟨W⟩
  have on {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) (L : HeldLaws H (ringOf code)) :=
    deal_on_spec (p := ⟨t, ringOf code, count.val, first.val⟩) (L := L) H hp code hc rfl sound count first me rfl rfl hme hs fit trio ho hl without hy
  unfold supply.deal
  simp only [Std.uncurry_apply_pair, ring_eq, Ring.eq_eq, bind_tc_ok, decide_eq_true_eq]
  generalize ringOf code = ρ at on ⊢
  cases ρ <;> simp only [reduceCtorEq, if_false, if_true]
  exacts [on _ heldBit, on _ heldSmall, on _ heldWide, on _ heldQ, on _ heldHuge]
end Refine.LargeEngine.Proof
