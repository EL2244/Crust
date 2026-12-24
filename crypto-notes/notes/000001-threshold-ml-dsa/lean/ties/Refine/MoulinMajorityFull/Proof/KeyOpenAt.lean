import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.Laws
import Rust.MoulinMajorityFull.Funs.Key
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

def AtZero {F K : Type} (I : field.Scalar F) (R : F → K → Prop) (landed : Received) (i : Usize)
    (side : quorum.Side) (k : Usize) (n : ℕ) (z : ℕ → K) (ok : Prop) : Prop :=
  key.at_zero I landed i side k ⦃ r => Check.Tab R r.1.val n z ∧ (r.2 = true ↔ ok) ⦄

theorem vec_eq_self {T : Type} (P : core.cmp.PartialEq T T) (h : ∀ x, P.eq x x = ok true) (v : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq P v v = ok true := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  simp only [if_true]
  generalize v.val = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.zip_cons_cons, h a, ih]

theorem eq_self_ok {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (x : F) :
    I.corecmpPartialEqInst.eq x x = ok true := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (L.eq x x)
  rw [e, hr.2 rfl]

@[step] theorem coin_spec {F K : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {R : F → K → Prop}
    {landed : Received} {i k : Usize} {n : ℕ} {z : ℕ → K} {ok : Prop}
    (h : AtZero I R landed i .Old k n z ok) :
    key.coin I landed i k ⦃ r => ∃ v b, r = .Ok (v, b) ∧ Check.Tab R v.val n z ∧ (b = true ↔ ok) ⦄ := by
  obtain ⟨⟨v, b⟩, e, hv, hb⟩ := spec_imp_exists h
  unfold key.coin
  simp only [e, bind_tc_ok, core.hint.black_box, Std.uncurry_apply_pair]
  rw [vec_eq_self _ (eq_self_ok L) v]
  simp only [bind_tc_ok, if_true]
  exact (spec_ok _).2 ⟨v, b, rfl, hv, hb⟩

end Refine.MoulinMajorityFull
