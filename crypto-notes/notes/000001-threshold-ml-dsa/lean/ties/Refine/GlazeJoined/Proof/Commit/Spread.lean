import Refine.GlazeJoined.Proof.Commit.Test
/-! # A law on the subgroup of order 64 -/
noncomputable section
namespace Refine.GlazeJoined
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

theorem natDegree_le_of {p : F[X]} {n : ℕ} (h : p.degree < (n + 1 : ℕ)) : p.natDegree ≤ n :=
  Polynomial.natDegree_le_iff_degree_le.2 (Polynomial.degree_le_iff_coeff_zero _ _ |>.2 fun m hm =>
    Polynomial.coeff_eq_zero_of_degree_lt (h.trans_le (by exact_mod_cast (show n < m by exact_mod_cast hm))))
theorem eval_sum {p : F[X]} {n : ℕ} (h : p.natDegree < n) (x : F) : ∑ u ∈ range n, p.coeff u * x ^ u = p.eval x :=
  (Polynomial.eval_eq_sum_range' h x).symm
theorem eval_coeffs {n : ℕ} (hn : n + 1 ≤ 4096) (V : List F) (x : F) : eval (coeffs (n + 1) (through (n + 1) V)) x = (through (n + 1) V).eval x := by
  rw [coeffs, eval_range, eval_sum (Nat.lt_succ_of_le (natDegree_le_of (degree_through hn V)))]
theorem eval_zeros (c : List F) (n : ℕ) (x : F) : eval (c ++ .replicate n 0) x = eval c x := by
  rw [eval, eval, List.length_append, sum_range_add, sum_eq_zero (s := range _) (f := fun i => _ * x ^ (c.length + i)), add_zero]
  · exact sum_congr rfl fun i hi => by rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
  · intro i _
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
theorem sum_blocks {A : Type} [AddCommMonoid A] (f : ℕ → A) (L n : ℕ) : ∑ p ∈ range (L * n), f p = ∑ r ∈ range n, ∑ c ∈ range L, f (L * r + c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add_one, sum_range_add, ih, sum_range_succ]
theorem list_range {α : Type} (l : List α) (d : α) : (List.range l.length).map (l.getD · d) = l :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]
theorem sum_list {α A : Type} [AddCommMonoid A] (l : List α) (d : α) (f : α → A) : (l.map f).sum = ∑ p ∈ range l.length, f (l.getD p d) := by
  conv_lhs => rw [← list_range l d, List.map_map]
  generalize l.length = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- The polynomial with the weights v at the 17 places. -/
def weigh (v : ℕ → F) : F[X] := through 17 ((List.range 17).map v)
theorem weigh_eq (v : ℕ → F) : weigh v = ∑ c ∈ range 17, v c • unit 17 c := by
  rw [weigh, through_sum (by norm_num) _ 17 (by simp)]
  exact sum_congr rfl fun c hc => by rw [getD_map_range _ (mem_range.1 hc), Polynomial.C_mul']
theorem spread_eq (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) (R : ℕ → F[X]) : g.spread rows pairs (unit 17) R =
    ∑ r ∈ range rows, weigh (fun c => g.1 (17 * r + c)) * R r + ∑ p ∈ range pairs.length, let z := pairs.getD p (0, 0)
      weigh (fun c => g.2.1 (17 * z.1 + c, 17 * z.2 + c)) * (R z.1 * R z.2) := by
  rw [Law.spread, sum_blocks, sum_list _ (0, 0)]
  simp only [weigh_eq, sum_mul, smul_mul_assoc, mul_assoc]
  generalize unit 17 = L
  exact congrArg₂ (· + ·) (sum_congr rfl fun r _ => sum_congr rfl fun c hc => by
    have := mem_range.1 hc
    rw [show (17 * r + c) % 17 = c by omega, show (17 * r + c) / 17 = r by omega]) rfl
theorem spread_degree (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) (R : ℕ → F[X]) (h : ∀ r, (R r).natDegree ≤ 22) :
    (g.spread rows pairs (unit 17) R).natDegree < 64 := by
  have w (v : ℕ → F) : (weigh v).natDegree ≤ 16 := natDegree_le_of (degree_through (by norm_num) _)
  rw [spread_eq]
  refine lt_of_le_of_lt (Polynomial.natDegree_add_le_of_degree_le (n := 60) ?_ ?_) (by norm_num)
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => Polynomial.natDegree_mul_le.trans (by have := w fun c => g.1 (17 * r + c); have := h r; omega)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ => Polynomial.natDegree_mul_le.trans ?_
    exact (add_le_add (w _) (Polynomial.natDegree_mul_le.trans (add_le_add (h _) (h _)))).trans (by norm_num)

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem domain_64 : argument.Setup.domain su ⦃ n => n.val = 2 ^ 6 ⦄ := by
  unfold argument.Setup.domain
  have fs := h.fine.facts
  have := usize_big
  have := fs.degree; have := fs.points
  step with degree_spec h.fine h.p as ⟨i, ei⟩
  step as ⟨j, ej⟩
  have e : (if j.val ≤ 1 then 1 else 2 ^ ((j.val - 1).log2 + 1)) = 2 ^ 6 := by
    have : j.val = 59 ∨ j.val = 61 := by omega
    rcases this with q | q <;> rw [q] <;> decide
  exact spec_mono (core.num.Usize.next_power_of_two_spec j (by rw [e]; omega)) fun r hr => hr.trans e
variable (w : Fp) (hw : Canon w ∧ IsPrimitiveRoot (fp w) (2 ^ 6))
include hw
theorem spread_fn (c : Slice Fp) (A : List F) (hc : Holds c.val A) (hl : A.length ≤ 64) :
    argument.spread su c w ⦃ r => Fn r.val 64 fun x => eval A (fp w ^ x) ⦄ := by
  unfold argument.spread
  have := hc.length
  step with domain_64 h as ⟨n, en⟩
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO n rfl as ⟨a, ea, la⟩
  step as ⟨s, back, _, ls, eb⟩
  step as ⟨s1, e1⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have hb : Holds (back s1).slice.val (A ++ .replicate (64 - A.length) 0) := by
    show Holds (back s1).val _
    rw [eb, e1,
      Glaze.Argument.setSlice_zero _ _ (by rw [ea, List.length_replicate]; omega), ea, List.drop_replicate, en, this]
    exact hc.append (.replicate _ Glaze.zero_canon Glaze.zero_fp)
  step with ntt_spec _ _ hb 6 ⟨by omega, by simp; omega⟩ w hw.1 hw.2 as ⟨r, hr⟩
  simp only [eval_zeros] at hr
  exact hr
theorem weight_fn (v : Fps) (n : ℕ) (hn : n ≤ 128) (G : ℕ → F) (hv : Fn v.val (n * 17) G) (r : Usize) (hr : r.val < n) {γ : Type} (k : Fps → Result γ) (Q : γ → Prop)
    (hk : ∀ y : Fps, Fn y.val 64 (fun x => (weigh fun c => G (17 * r.val + c)).eval (fp w ^ x)) → k y ⦃ Q ⦄) : (do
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
  have hs : Fn s.val 17 fun c => G (17 * r.val + c) := by
    rw [es, List.slice, show i2.val - i.val = 17 by omega, show i.val = 17 * r.val by omega]; exact hv.slice _ _ (by omega)
  step with coeffs_spec su.places 17 (by omega) h.places h.bases.2.1 s _ hs (by simp) as ⟨y, hy⟩
  step with spread_fn h w hw y.deref _ (by simpa using hy) (by simp [coeffs]) as ⟨z, hz⟩
  exact hk z (hz.congr fun x _ => eval_coeffs (n := 16) (by omega) _ _)

end Refine.GlazeJoined
