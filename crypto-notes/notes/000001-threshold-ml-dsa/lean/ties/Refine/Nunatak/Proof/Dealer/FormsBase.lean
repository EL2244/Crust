import Refine.Nunatak.Proof.Dealer.Bits
import Refine.Nunatak.Proof.Fill
/-! # Roles and the test of equal bytes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

/-- Roles that are 0, 1 and 2 in some order. -/
def RolesOk (r : nunatak.Roles) : Prop := r.dealer.val < 3 ∧ r.first.val < 3 ∧ r.second.val < 3 ∧
  r.dealer.val ≠ r.first.val ∧ r.dealer.val ≠ r.second.val ∧ r.first.val ≠ r.second.val
theorem roles_valid (r : nunatak.Roles) : nunatak.Roles.valid r ⦃ b => b = true ↔ RolesOk r ⦄ := by
  unfold nunatak.Roles.valid RolesOk
  have e : (3#usize).val = 3 := rfl
  simp only [UScalar.lt_equiv, e, bne_iff_ne, ne_eq, UScalar.eq_equiv]
  split_ifs <;> simp_all [bne_iff_ne, UScalar.eq_equiv]
theorem equal_iff (a b : Slice U8) : nunatak.engine.equal a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold nunatak.engine.equal nunatak.engine.equal_loop
  by_cases h : a.val.length = b.val.length
  swap
  · simp only
    rw [if_pos (by simp [bne_iff_ne, UScalar.eq_equiv, h])]
    exact (WP.spec_ok _).2 ⟨by simp, fun e => absurd (congrArg _ e) h⟩
  simp only
  rw [if_neg (by simp [bne_iff_ne, UScalar.eq_equiv, h])]
  have key := index_loop (fun x : Span × U8 => nunatak.engine.equal_loop.body a b x.1 x.2)
    (fun i d => d.val = 0 ↔ ∀ j < i, a.val[j]! = b.val[j]!) (fun d => d.val = 0 ↔ ∀ j < a.val.length, a.val[j]! = b.val[j]!)
    0#usize a.len 0#u8 (by simp) (by simp) ?_ ?_
  · step with key as ⟨d, hd⟩
    rw [decide_eq_true_iff, UScalar.eq_equiv, show (0#u8).val = 0 from rfl, hd]
    refine ⟨fun h' => List.ext_getElem h fun j h1 h2 => ?_, fun h' j _ => by rw [h']⟩
    have := h' j h1
    rwa [getElem!_pos b.val j h2, getElem!_pos a.val j h1] at this
  · intro i it it' d hi en hd
    have hi : i.val < a.val.length := by simpa using hi
    simp only [nunatak.engine.equal_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, UScalar.val_or, Nat.or_eq_zero_iff, hd, hz, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
      ← UScalar.eq_equiv, hx, hy, getElem!_pos _ i.val (by omega), getElem!_pos _ i.val (by omega)]
  · intro it it' d en hd
    simp only [nunatak.engine.equal_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hd⟩
theorem equal_decide (a b : Slice U8) : nunatak.engine.equal a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (equal_iff a b)
  rw [e]; congr 1; rw [Bool.eq_iff_iff, hr]; simp

end Refine.Nunatak.Engine
