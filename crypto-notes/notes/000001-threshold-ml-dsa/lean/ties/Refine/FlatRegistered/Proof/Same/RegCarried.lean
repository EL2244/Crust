-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Primes
import Refine.FlatRegistered.Proof.Same.RegAbs
import Rust.FlatVerifyRegistered.Funs.RegisteredRounds
/-! # Claims whose start is known later -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify_registered
open Aggregate.Flat (after)
open registered.rounds (Carried)

/-- The value carries the claim y, which began at x. -/
def CarF (c : Carried fq.F) (x y : Fq) : Prop := ∃ u v, IsF c.factor u ∧ IsF c.rest v ∧ y = u * x + v
@[inherit_doc CarF]
def CarG (c : Carried fp.Fp) (x y : Fp) : Prop := ∃ u v, IsG c.factor u ∧ IsG c.rest v ∧ y = u * x + v

theorem carF_after {c : Carried fq.F} {v : Array fq.F 2#usize} {z : fq.F} {x y m₀ m₂ w : Fq} (h : CarF c x y)
    (h0 : IsF v.val[0]! m₀) (h2 : IsF v.val[1]! m₂) (hz : IsF z w) :
    Carried.after fq.F.Insts.CoreOpsArithSubFF fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithMulFF
      fq.F.Insts.CoreOpsArithAddFF c v z ⦃ r => CarF r x (after y m₀ m₂ w) ⦄ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  unfold Carried.after
  refine WP.spec_bind (fq_mul_spec ha hz) fun t ht => WP.spec_bind (fq_after_spec hb h0 h2 hz) fun t' ht' => ?_
  exact (WP.spec_ok _).2 ⟨_, _, ht, ht', by simp only [after]; ring⟩
theorem carG_after {c : Carried fp.Fp} {v : Array fp.Fp 2#usize} {z : fp.Fp} {x y m₀ m₂ w : Fp} (h : CarG c x y)
    (h0 : IsG v.val[0]! m₀) (h2 : IsG v.val[1]! m₂) (hz : IsG z w) :
    Carried.after fp.Fp.Insts.CoreOpsArithSubFpFp fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithMulFpFp
      fp.Fp.Insts.CoreOpsArithAddFpFp c v z ⦃ r => CarG r x (after y m₀ m₂ w) ⦄ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  unfold Carried.after
  refine WP.spec_bind (fp_mul_spec ha hz) fun t ht => WP.spec_bind (fp_after_spec hb h0 h2 hz) fun t' ht' => ?_
  exact (WP.spec_ok _).2 ⟨_, _, ht, ht', by simp only [after]; ring⟩
theorem carF_from {c : Carried fq.F} {z : fq.F} {x y : Fq} (h : CarF c x y) (hz : IsF z x) :
    Carried.from fq.F.Insts.CoreOpsArithSubFF fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreOpsArithMulFF
      fq.F.Insts.CoreOpsArithAddFF c z ⦃ r => IsF r y ⦄ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  unfold Carried.from
  exact WP.spec_bind (fq_mul_spec ha hz) fun t ht => fq_add_spec ht hb
theorem carG_from {c : Carried fp.Fp} {z : fp.Fp} {x y : Fp} (h : CarG c x y) (hz : IsG z x) :
    Carried.from fp.Fp.Insts.CoreOpsArithSubFpFp fp.Fp.Insts.CoreMarkerCopy fp.Fp.Insts.CoreOpsArithMulFpFp
      fp.Fp.Insts.CoreOpsArithAddFpFp c z ⦃ r => IsG r y ⦄ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  unfold Carried.from
  exact WP.spec_bind (fp_mul_spec ha hz) fun t ht => fp_add_spec ht hb

end Refine.FlatRegistered.Code
