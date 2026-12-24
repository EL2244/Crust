import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinHelped.Core.Proof.Field.Wide
import Refine.MoulinHelped.Core.Statement.Readings.Held
import Rust.MoulinHelped.Funs
import Rust.Std.SpecLoop
import Shared.Gauss.Hints.HintRing
open Common MoulinMajority MoulinHelped.MacField
/-! # Sums of products in the guards' fields -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_helped

/-- Element e of the F8 values of a list of words mod q. -/
theorem read8_spec {x : Slice field.Fq} {n : ℕ} {v : Vals} (h : HoldsQ x.val n v) (e : Usize) (he : 8 * e.val + 8 ≤ n) :
    field.F8.Insts.Moulin_coreFieldElementFq.read x e ⦃ r => F8Ok r ∧ f8Of r = (element v e.val).2 ⦄ := by
  have ln : x.val.length = n := by simpa [nats] using congrArg List.length h
  refine spec_mono (f8ElemLaws.read x e (by omega) fun a ha => ?_) fun r ⟨g, cr⟩ => ⟨g, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (ln ▸ hi), Option.map_some, Option.some.injEq] at this
    show _ < _; rw [this]; exact ZMod.val_lt _
  · refine Small.vals8.injective (funext fun c => ?_)
    rw [show f8Of r = f8ElemLaws.val r from rfl]
    erw [cr c]
    simp only [element, MoulinHelped.MacField.wide, skip]
    rw [show (Small.vals8 : Small.F8 ≃ₗ[Fq] _) = MoulinHelped.MacField.coordsq from rfl, LinearEquiv.apply_symm_apply]
    have i8 : 8 * e.val + c.val < x.val.length := by omega
    have := congrArg (·[8 * e.val + c.val]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem i8, List.getElem?_range (ln ▸ i8), Option.map_some, Option.some.injEq] at this
    show ((x.val[8 * e.val + c.val].val : ℕ) : Fq) = _
    rw [this, ZMod.natCast_zmod_val]
/-- inner: the sum of 192 products in F8. -/
theorem inner_spec {x y : Slice field.Fq} {nx ny : ℕ} {vx vy : Vals} (hx : HoldsQ x.val nx vx) (hy : HoldsQ y.val ny vy)
    (h1 : 1536 ≤ nx) (h2 : 1536 ≤ ny) : deposit.inner x y ⦃ r => F8Ok r ∧
      f8Of r = ∑ e ∈ range 192, (element vx e).2 * (element vy e).2 ⦄ := by
  unfold deposit.inner deposit.inner_loop
  have lk : fips.LEN_K = ok 1536#usize := by
    unfold fips.LEN_K fips.K fips.N
    obtain ⟨r, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 6#usize) (y := 256#usize) (by scalar_tac))
    rw [e]; congr 1; exact UScalar.eq_of_val_eq (by simpa using h)
  rw [lk, bind_tc_ok]
  step as ⟨m, em⟩
  have em : m.val = 192 := by simpa using em
  refine index_loop _ (fun p (s : field.F8) => F8Ok s ∧ f8Of s = ∑ e ∈ range p, (element vx e).2 * (element vy e).2)
    _ _ _ _ (by simp) ?_ ?_ ?_
  · have := wide_f8_ZERO; simpa using this
  · rintro p it it' s hp k ⟨g, J⟩
    rw [em] at hp
    simp only [deposit.inner_loop.body, k, bind_tc_ok]
    refine spec_bind (read8_spec hx p (by omega)) fun a ⟨ga, ea⟩ => spec_bind (read8_spec hy p (by omega)) fun b ⟨gb, eb⟩ =>
      spec_bind (f8ElemLaws.mul a b ga gb) fun c ⟨gc, ec⟩ => spec_bind (f8ElemLaws.add s c g gc) fun d ⟨gd, ed⟩ => (spec_ok _).2 ⟨_, rfl, gd, ?_⟩
    show f8ElemLaws.val d = _
    rw [ed, sum_range_succ, ← J, ec]
    show f8Of s + f8Of a * f8Of b = _
    rw [ea, eb]
  · rintro it it' s k J
    simp only [deposit.inner_loop.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, em ▸ J⟩
end Refine.Helped
