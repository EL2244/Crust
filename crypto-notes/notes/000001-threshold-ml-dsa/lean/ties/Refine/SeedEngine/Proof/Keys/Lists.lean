import Refine.SeedEngine.Proof.Family.Calls
import Refine.SeedEngine.Proof.Keys.Store.Form
/-! # The lists of a holder, on all sets or on a family -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

theorem keys_serves_spec (W : Words64) (t : keys.Terms) (on) : keys.serves t on ⦃ r => (r = true ↔ Kin.Serves t on) ⦄ := by
  cases on
  exacts [valid_spec W t, family_fits_spec W _ t]
/-- What the tag of holder j holds. -/
def Tagged (t : keys.Terms) (on : Option family.Family) (j : ℕ) (g : keys.Tag) : Prop :=
  bytes g.digest.val = Kin.familyOf on ∧ g.cheaters = on.elim t.f (·.f) ∧ g.signers.val = on.elim 0 (·.signers.val) ∧
    nats g.signed.val = on.elim [] fun F => (((nats F.sets.val).zip (nats F.signed.val)).filter (!·.1.testBit j)).map (·.2)
theorem lists_spec (W : Words64) (t : keys.Terms) (on) (kin : ∀ F ∈ on, Kin.Ok F) (h : Kin.Serves t on) (me : Usize) (hm : me.val < 32) :
    keys.lists t on me ⦃ x => nats x.1.val = (Kin.setsOn t on).filter (!·.testBit me.val) ∧
      nats x.2.1.val = (Kin.crewsOn t on).filter (·.testBit me.val) ∧ Tagged t on me.val x.2.2 ⦄ := by
  have ⟨h1, h2, h3, _⟩ := h.valid
  unfold keys.lists
  cases on with
  | none =>
    have p : 2 ^ me.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hm
    step as ⟨i, hi⟩
    have e : i.val = 2 ^ me.val := by
      rw [hi, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
    step with sets_spec W t.n t.f i h1 (by omega) h3 as ⟨held, hheld⟩
    step with covers_of_spec W t me h hm as ⟨crews, hc⟩
    exact ⟨by rw [hheld, e, Store.sets_without]; rfl, hc, rfl, rfl, rfl, rfl⟩
  | some F =>
    refine spec_bind (held_spec F me hm (kin F rfl).signed) ?_
    rintro ⟨held, signed⟩ ⟨a, b⟩
    simp only [family.Family.impl.digest, family.Family.cheaters, family.Family.impl.signers, lift, bind_tc_ok, to_vec_eq]
    step with family_covers_spec W F t (kin F rfl) h as ⟨v, hv⟩
    step with with_spec' v.deref me hm as ⟨c, hc⟩
    exact ⟨a, by rw [hc, deref_val, hv], by simp [Kin.familyOf], rfl, rfl, b⟩

end Refine.SeedEngine.Proof
