import Refine.GlazeJoined.Proof.Commit.Spread
import Refine.GlazeLasting.Proof.Argue.Tossed.Commit.Test
/-! # A law on the subgroup of order 128 -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized)
open Polynomial (C natDegree)
open scoped Polynomial

/-- The polynomial with the weights v at the 26 places. -/
def weigh (v : ℕ → F) : F[X] := through 26 ((List.range 26).map v)
theorem weigh_eq (v : ℕ → F) : weigh v = ∑ c ∈ range 26, v c • unit 26 c := by
  rw [weigh, through_sum (by norm_num) _ 26 (by simp)]
  exact sum_congr rfl fun c hc => by rw [getD_map_range _ (mem_range.1 hc), Polynomial.C_mul']
theorem spread_eq (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) (R : ℕ → F[X]) : g.spreadOn 26 rows pairs (unit 26) R =
    ∑ r ∈ range rows, weigh (fun c => g.1 (26 * r + c)) * R r + ∑ p ∈ range pairs.length, let z := pairs.getD p (0, 0)
      weigh (fun c => g.2.1 (26 * z.1 + c, 26 * z.2 + c)) * (R z.1 * R z.2) := by
  rw [Law.spreadOn, sum_blocks, sum_list _ (0, 0)]
  simp only [weigh_eq, sum_mul, smul_mul_assoc, mul_assoc]
  generalize unit 26 = L
  exact congrArg₂ (· + ·) (sum_congr rfl fun r _ => sum_congr rfl fun c hc => by
    have := mem_range.1 hc
    rw [show (26 * r + c) % 26 = c by omega, show (26 * r + c) / 26 = r by omega]) rfl
theorem spread_degree (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) (R : ℕ → F[X]) (h : ∀ r, (R r).natDegree ≤ 31) :
    (g.spreadOn 26 rows pairs (unit 26) R).natDegree < 128 := by
  have w (v : ℕ → F) : (weigh v).natDegree ≤ 25 := natDegree_le_of (degree_through (by norm_num) _)
  rw [spread_eq]
  refine lt_of_le_of_lt (Polynomial.natDegree_add_le_of_degree_le (n := 87) ?_ ?_) (by norm_num)
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => Polynomial.natDegree_mul_le.trans (by have := w fun c => g.1 (26 * r + c); have := h r; omega)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ => Polynomial.natDegree_mul_le.trans ?_
    exact (add_le_add (w _) (Polynomial.natDegree_mul_le.trans (add_le_add (h _) (h _)))).trans (by norm_num)

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem domain_spec : argument.Setup.domain su ⦃ n => n.val = 2 ^ 7 ⦄ := by
  unfold argument.Setup.domain
  have fs := h.fine.facts
  have := usize_big
  have := fs.degree; have := fs.points
  step with degree_spec h.fine h.p as ⟨i, ei⟩
  step as ⟨j, ej⟩
  have e : (if j.val ≤ 1 then 1 else 2 ^ ((j.val - 1).log2 + 1)) = 2 ^ 7 := by
    have : j.val = 86 ∨ j.val = 88 := by omega
    rcases this with q | q <;> rw [q] <;> decide
  exact spec_mono (core.num.Usize.next_power_of_two_spec j (by rw [e]; omega)) fun r hr => hr.trans e
variable (w : Fp) (hw : Canon w ∧ IsPrimitiveRoot (fp w) (2 ^ 7))
include hw
theorem spread_fn (c : Slice Fp) (A : List F) (hc : Holds c.val A) (hl : A.length ≤ 128) :
    argument.spread su c w ⦃ r => Fn r.val 128 fun x => eval A (fp w ^ x) ⦄ := by
  unfold argument.spread
  have := hc.length
  step with domain_spec h as ⟨n, en⟩
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO n rfl as ⟨a, ea, la⟩
  step as ⟨s, back, _, ls, eb⟩
  step as ⟨s1, e1⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have hb : Holds (back s1).slice.val (A ++ .replicate (128 - A.length) 0) := by
    show Holds (back s1).val _
    rw [eb, e1,
      Glaze.Argument.setSlice_zero _ _ (by rw [ea, List.length_replicate]; omega), ea, List.drop_replicate, en, this]
    exact hc.append (.replicate _ Glaze.zero_canon Glaze.zero_fp)
  step with ntt_spec _ _ hb 7 ⟨by omega, by simp; omega⟩ w hw.1 hw.2 as ⟨r, hr⟩
  simp only [eval_zeros] at hr
  exact hr
theorem weight_fn (v : Fps) (n : ℕ) (hn : n ≤ 128) (G : ℕ → F) (hv : Fn v.val (n * 26) G) (r : Usize) (hr : r.val < n) {γ : Type} (k : Fps → Result γ) (Q : γ → Prop)
    (hk : ∀ y : Fps, Fn y.val 128 (fun x => (weigh fun c => G (26 * r.val + c)).eval (fp w ^ x)) → k y ⦃ Q ⦄) : (do
      let i ← r * su.p.width
      let i1 ← r + 1#usize
      let i2 ← i1 * su.p.width
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Fp) v ⟨i, i2⟩
      let y ← glaze_proof.poly.Interp.coeffs su.places s
      let z ← argument.spread su y.deref w
      k z) ⦃ Q ⦄ := by
  have := usize_big
  have := hv.length
  have vw := h.p.width
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [vw] at ei e2
  step as ⟨s, es, _⟩
  have hs : Fn s.val 26 fun c => G (26 * r.val + c) := by
    rw [es, List.slice, show i2.val - i.val = 26 by omega, show i.val = 26 * r.val by omega]; exact hv.slice _ _ (by omega)
  step with coeffs_spec su.places 26 (by omega) h.places h.bases.2.1 s _ hs (by simp) as ⟨y, hy⟩
  step with spread_fn h w hw y.deref _ (by simpa using hy) (by simp [coeffs]) as ⟨z, hz⟩
  exact hk z (hz.congr fun x _ => eval_coeffs (n := 25) (by omega) _ _)

end Refine.GlazeLasting.Argue.Tossed
