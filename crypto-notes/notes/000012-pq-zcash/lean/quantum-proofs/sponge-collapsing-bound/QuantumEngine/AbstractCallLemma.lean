import QuantumEngine.CompressedQuerySteps
/-! The call lemma for abstract operators: one call against I, and the sums for the bound on the gap. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem bd_blocks {T P : E →ₗ[ℂ] E} {c : ℝ} (c0 : 0 ≤ c) (p : Proj P) (k : Commute P T) (a : Bd (T * P) c) (b : Bd (T * (1 - P)) c) :
    Bd T c := (bd_sq c0).2 fun v => by
  have a := (bd_sq c0).1 a (P v)
  have b := (bd_sq c0).1 b ((1 - P) v)
  rw [Module.End.mul_apply, p.ap, ← Module.End.mul_apply, ← k.eq] at a
  rw [Module.End.mul_apply, p.compl.ap, ← Module.End.mul_apply, ← ((Commute.one_left T).sub_left k).eq] at b
  rw [← p.pyth (T v), ← p.pyth v, mul_add]; exact add_le_add a b
/-- What the second bound uses of a call A, its type-keeping part A0 and the projector I. -/
structure Step (I A A0 : E →ₗ[ℂ] E) (r : ℝ) : Prop where
  r0 : 0 ≤ r
  a : Bd A 1
  a0 : Bd A0 1
  c : Commute I A0
  out : Bd ((1 - I) * A * I) r
  back : Bd (I * A * (1 - I)) r
  stay : Bd (I * (A - A0) * I) (2 / 3 * r ^ 2)
section one
variable {Q O A K S I I0 : E →ₗ[ℂ] E} {κ s α : ℝ} (h : Qry Q O A K κ) (t : Thin Q O A K S s)
include h t
theorem ses' (a : Bd A α) (α0 : 0 ≤ α) : Bd (S * (cq Q O - O) * S) ((4 + 4 * α) * s ^ 2) := by
  have x : Bd (S * Q * S) (s * s) := fun v => (t.sq h (S v)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (t.qs v) t.s0)
  have e : S * (cq Q O - O) * S = 2 * (2 * (A * (S * Q * S)) - O * (S * Q * S) - S * Q * S * O) := by
    rw [← mul_assoc A, ← mul_assoc A, ← t.sa.eq, mul_assoc S A, ← h.mean, mul_assoc _ S O, t.so.eq, ← mul_assoc O,
      ← mul_assoc O S Q, show O * S * Q = S * O * Q by rw [t.so.eq], cq]; noncomm_ring
  rw [e]
  exact ((((a.mul x α0).two.sub (h.o.con x)).sub (x.con' h.o (mul_self_nonneg s))).two).mono
    (le_of_eq (by ring))
variable (pI : Proj I) (p0 : Proj I0) (cS : Commute I S) (cO : Commute I O) (c0 : Commute I0 S) (c1 : Commute I0 Q)
  (c2 : Commute I0 O) (cI : Commute I0 I) (e : I * (1 - S) = I0 * (1 - S))
include pI p0 cS cO c0 c1 c2 cI e
/-- Off S the projector I reads the rest only (I0).  If I0 ≤ I, as for Bad, a call enters I through S. -/
theorem enter (m : I * I0 = I0) : Bd (I * cq Q O * (1 - I)) (s * √(4 * κ ^ 2 + 2)) := by
  have c : Commute I0 (cq Q O - O) := (cq_comm c1 c2).sub_right c2
  have z : I0 * (1 - I) = 0 := by rw [mul_sub, mul_one, cI.eq, m, sub_self]
  rw [show I * cq Q O * (1 - I) = I * (S * (cq Q O - O)) * (1 - I) + I * (1 - S) * (cq Q O - O) * (1 - I) + I * O * (1 - I) by
      noncomm_ring, e, cO.eq, mul_assoc O, mul_sub I, mul_one, pI.idem, sub_self, mul_zero, add_zero,
    ((Commute.one_right I0).sub_right c0).eq, mul_assoc _ I0, c.eq, mul_assoc (1 - S), mul_assoc _ I0, z, mul_zero, mul_zero, add_zero]
  exact ((proj_bd pI).con (t.se h)).con' (proj_bd pI.compl) (mul_nonneg t.s0 (Real.sqrt_nonneg _))
variable (z : I * S * I0 = 0)
include z
theorem leave : Bd ((1 - I) * cq Q O * I) (s * √(4 * κ ^ 2 + 2)) := by
  have r0 := mul_nonneg t.s0 (Real.sqrt_nonneg (4 * κ ^ 2 + 2))
  have c : Commute I0 (cq Q O - O) := (cq_comm c1 c2).sub_right c2
  have b : Commute I0 (1 - S) := (Commute.one_right _).sub_right c0
  have e1 : (1 - I) * I0 = S * I0 := by
    rw [show (1 - I) * I0 = I0 - I * (1 - S) * I0 - I * S * I0 by noncomm_ring, z, e, b.eq, mul_assoc, p0.idem]; noncomm_ring
  have e2 : I * (1 - I0) = S * (I * (1 - I0)) := by
    rw [← mul_assoc, ← cS.eq, ← sub_eq_zero, ← sub_mul, show I - I * S = I * (1 - S) by noncomm_ring, e, b.eq, mul_assoc,
      mul_sub I0, mul_one, p0.idem, sub_self, mul_zero]
  rw [show (1 - I) * cq Q O * I = (1 - I) * (cq Q O - O) * I + (1 - I) * (O * I) by noncomm_ring, ← cO.eq, ← mul_assoc (1 - I) I,
    sub_mul 1 I I, one_mul, pI.idem, sub_self, zero_mul, add_zero]
  refine bd_blocks r0 p0 ((((Commute.one_right _).sub_right cI).mul_right c).mul_right cI) ?_ ?_
  · rw [mul_assoc, ← cI.eq, ← mul_assoc, mul_assoc _ _ I0, ← c.eq, ← mul_assoc, e1, mul_assoc S, c.eq, ← mul_assoc S]
    exact ((t.se h).con' (proj_bd p0) r0).con' (proj_bd pI) r0
  · rw [mul_assoc, e2, ← mul_assoc, mul_assoc _ _ S]
    exact ((proj_bd pI.compl).con (t.es h)).con' ((proj_bd pI).con (proj_bd p0.compl)) r0
theorem step (a : Bd A α) (α0 : 0 ≤ α) {r : ℝ} (r1 : s * √(4 * κ ^ 2 + 2) ≤ r) (r2 : (4 + 4 * α) * s ^ 2 ≤ 2 / 3 * r ^ 2) :
    Step I (cq Q O) (cq0 Q O S) r := by
  have r0 := mul_nonneg t.s0 (Real.sqrt_nonneg (4 * κ ^ 2 + 2))
  have z' : I0 * S * I = 0 := by rw [c0.eq, mul_assoc, cI.eq, ← mul_assoc, ← cS.eq, z]
  refine ⟨r0.trans r1, h.cq_bd, t.cq0_bd h, cq0_comm cS cO c0 c1 c2 e, (leave h t pI p0 cS cO c0 c1 c2 cI e z).mono r1, ?_,
    Bd.mono ?_ r2⟩
  · have := (leave h.adj t.adj pI p0 cS (comm_adj pI.sym cO) c0 c1 (comm_adj p0.sym c2) cI e z).adj r0
    rw [← h.cq_adj, adj_mul, adj_mul, adjoint_adjoint, sym_adj pI.sym, sym_adj pI.compl.sym, ← mul_assoc] at this
    exact this.mono r1
  have s' := ses' h t a α0
  clear a
  have a : Commute I (1 - S) := (Commute.one_right _).sub_right cS
  have b : Commute I0 (1 - S) := (Commute.one_right _).sub_right c0
  have c : Commute I0 (cq Q O - O) := (cq_comm c1 c2).sub_right c2
  have z1 : I * (S * (cq Q O - O) * (1 - S)) * I = 0 := by
    rw [mul_assoc, mul_assoc, ← a.eq, e, mul_assoc S, ← mul_assoc _ I0, ← c.eq, ← mul_assoc, mul_assoc I0, ← mul_assoc, z,
      zero_mul]
  have z2 : I * ((1 - S) * ((cq Q O - O) * S)) * I = 0 := by
    rw [← mul_assoc, e, b.eq, mul_assoc _ I0, ← mul_assoc I0, c.eq, mul_assoc, mul_assoc _ I0, mul_assoc, z', mul_zero,
      mul_zero]
  rw [t.rest h, mul_add, mul_add, add_mul, add_mul, z1, z2, add_zero, add_zero]
  exact ((proj_bd pI).con s').con' (proj_bd pI) (by positivity)
end one

section sums
variable {V A A0 : ℕ → E →ₗ[ℂ] E} {I Q : E →ₗ[ℂ] E} {r : ℕ → ℝ} (v : ∀ n, Bd (V n) 1) (pI : Proj I) (cv : ∀ n, Commute I (V n))
include v pI cv
theorem prd_cross (a : ∀ n, Bd (A n) 1) (r0 : ∀ n, 0 ≤ r n) (b : ∀ n, Bd (I * A n * (1 - I)) (r n)) (n : ℕ) :
    Bd (I * prd V A n * (1 - I)) (∑ j ∈ range n, r j) := by
  induction n with
  | zero => rw [prd, (cv 0).eq, mul_assoc, mul_sub, mul_one, pI.idem, sub_self, mul_zero]; intro x; simp
  | succ n ih =>
    rw [show I * prd V A (n + 1) * (1 - I) = V (n + 1) * (I * A n * (I * prd V A n * (1 - I))
      + I * A n * (1 - I) * (prd V A n * (1 - I))) by rw [prd, ← mul_assoc I, (cv _).eq]; noncomm_ring, sum_range_succ]
    exact (v _).con ((((proj_bd pI).con (a n)).con ih).add ((b n).con' ((prd_bd v a n).con (proj_bd pI.compl)) (r0 n)))
variable (s : ∀ n, Step I (A n) (A0 n) (r n))
include s
theorem prd_sums (n : ℕ) : Bd ((prd V A n - prd V A0 n) * I) (∑ j ∈ range n, r j + 2 / 3 * ∑ j ∈ range n, r j ^ 2) ∧
    Bd (I * (prd V A n - prd V A0 n) * I) ((∑ j ∈ range n, r j) ^ 2 / 2 + 1 / 6 * ∑ j ∈ range n, r j ^ 2) := by
  induction n with
  | zero => constructor <;> intro x <;> simp [prd]
  | succ n ih =>
    have c := (prd_comm cv (fun n => (s n).c) n).eq
    have w0 := prd_bd v (fun n => (s n).a0) n
    have r0 := (s n).r0
    have x := prd_cross v pI.compl (fun n => (Commute.one_left _).sub_left (cv n)) (fun n => (s n).a) (fun n => (s n).r0)
      (fun n => by rw [sub_sub_cancel]; exact (s n).out) n
    rw [sub_sub_cancel] at x
    have e0 : I * A0 n * I = A0 n * I := by rw [(s n).c.eq, mul_assoc, pI.idem]
    have e1 : I * prd V A0 n * I = I * prd V A0 n := by rw [c, mul_assoc, pI.idem]
    rw [sum_range_succ, sum_range_succ, prd, prd, ← mul_sub]
    constructor
    · rw [mul_assoc, show (A n * prd V A n - A0 n * prd V A0 n) * I = A n * ((prd V A n - prd V A0 n) * I)
        + ((1 - I) * A n * I + I * (A n - A0 n) * I) * prd V A0 n by
          rw [mul_sub I, sub_mul (I * _), e0, sub_mul (_ * _), sub_mul (prd V A n), mul_assoc (A0 n), ← c]; noncomm_ring]
      exact ((v _).con (((s n).a.con ih.1).add (((s n).out.add (s n).stay).con' w0 (by positivity)))).mono (le_of_eq (by ring))
    · rw [← mul_assoc I, (cv _).eq, mul_assoc, mul_assoc, show I * ((A n * prd V A n - A0 n * prd V A0 n) * I)
        = I * A n * (1 - I) * ((1 - I) * prd V A n * I) + I * A n * (I * (prd V A n - prd V A0 n) * I)
          + I * (A n - A0 n) * I * prd V A0 n by
          rw [mul_assoc (1 - I), ← mul_assoc _ (1 - I), mul_assoc _ (1 - I) (1 - I), pI.compl.idem, mul_sub I (prd V A n),
            sub_mul (I * prd V A n), e1, sub_mul (_ * _), mul_assoc (A0 n), ← c]; noncomm_ring]
      exact ((v _).con ((((s n).back.mul x r0).add (((proj_bd pI).con (s n).a).con ih.2)).add
        ((s n).stay.con' w0 (by positivity)))).mono (le_of_eq (by ring))
/-- The verdict on g + b against that of the type-keeping run on g; m bounds the r_j, u ≥ Σ r_j + m. -/
theorem verdict' (pQ : Proj Q) (cq : Commute I Q) (n : ℕ) {m u : ℝ} (m0 : 0 ≤ m) (hm : ∀ j < n, r j ≤ m)
    (hu : ∑ j ∈ range n, r j + m ≤ u) (u1 : u ≤ 1) {g : E} (hg : I g = g) (b : E) :
    -(2 * (‖g‖ * (u ^ 2 / 2 * ‖g‖ + ‖I b‖ + u * ‖b‖))) ≤ ‖Q (prd V A n (g + b))‖ ^ 2 - ‖Q (prd V A0 n g)‖ ^ 2 ∧
    ‖Q (prd V A n (g + b))‖ ^ 2 - ‖Q (prd V A0 n g)‖ ^ 2
      ≤ 2 * (‖g‖ * (u ^ 2 / 2 * ‖g‖ + ‖I b‖ + u * ‖b‖)) + (u * ‖g‖ + ‖b‖) ^ 2 := by
  have R0 : 0 ≤ ∑ j ∈ range n, r j := sum_nonneg fun j _ => (s j).r0
  have R2 : ∑ j ∈ range n, r j ^ 2 ≤ m * ∑ j ∈ range n, r j := by
    rw [mul_sum]; exact sum_le_sum fun j hj => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hm j (mem_range.1 hj)) (s j).r0
  have d := ((prd_sums v pI cv s n).1.mono (d := u) (by nlinarith)) g
  have rt := ((prd_sums v pI cv s n).2.mono (d := u ^ 2 / 2) (by nlinarith [pow_le_pow_left₀ (by positivity) hu 2])) g
  have x := (prd_cross v pI cv (fun n => (s n).a) (fun n => (s n).r0) (fun n => (s n).back) n).mono (d := u) (by linarith) b
  have c := prd_comm cv (fun n => (s n).c) n
  have w := prd_bd v (fun n => (s n).a) n
  have w0 := prd_bd v (fun n => (s n).a0) n
  rw [Module.End.mul_apply, hg] at d
  generalize prd V A n = W at *
  generalize prd V A0 n = W0 at *
  set e := (W - W0) g + W b with he
  have e1 : ‖Q e‖ ≤ u * ‖g‖ + ‖b‖ := (pQ.le' _).trans ((norm_add_le _ _).trans (add_le_add d (by simpa using w b)))
  have e2 : ‖I e‖ ≤ u ^ 2 / 2 * ‖g‖ + ‖I b‖ + u * ‖b‖ := by
    rw [show I e = (I * (W - W0) * I) g + I (W (I b)) + (I * W * (1 - I)) b by
      simp only [he, Module.End.mul_apply, hg, map_add, LinearMap.sub_apply, map_sub, Module.End.one_apply]; abel]
    exact norm_add₃_le.trans (add_le_add (add_le_add rt ((pI.le' _).trans (by simpa using w (I b)))) x)
  have e3 : ‖Q (W0 g)‖ ≤ ‖g‖ := (pQ.le' _).trans (by simpa using w0 g)
  have e4 : ⟪Q (W0 g), Q e⟫_ℂ = ⟪Q (W0 g), I e⟫_ℂ := by
    rw [← pQ.sym, pQ.ap, ← pI.sym, show I (Q (W0 g)) = Q (W0 (I g)) from LinearMap.congr_fun (cq.mul_right c).eq g, hg]
  have e5 : |(⟪Q (W0 g), I e⟫_ℂ).re| ≤ _ := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul e3 e2 (norm_nonneg _) (norm_nonneg _)))
  rw [show W (g + b) = W0 g + e by simp only [he, map_add, LinearMap.sub_apply]; abel, map_add, nadd, e4]
  have := pow_le_pow_left₀ (norm_nonneg _) e1 2
  rw [abs_le] at e5
  constructor <;> nlinarith [sq_nonneg ‖Q e‖, e5.1, e5.2]
end sums

end QueryEngine.IdealPermModel
