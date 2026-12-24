import QuantumEngine.CollapsingSessions
import QuantumRewinding.PotentialStep
/-! Layers of queries: abstract steps. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
section prd
variable {V A A' : ℕ → E →ₗ[ℂ] E} {T T' U U' I Q : E →ₗ[ℂ] E} {ε : ℝ}
theorem prd_comm' (v : ∀ n, Commute I (V n)) : ∀ n, (∀ m < n, Commute I (A m)) → Commute I (prd V A n)
  | 0, _ => v 0
  | n + 1, a => (v _).mul_right ((a n (by omega)).mul_right (prd_comm' v n fun m h => a m (by omega)))
theorem prd_congr : ∀ n, (∀ m < n, A m = A' m) → prd V A n = prd V A' n
  | 0, _ => rfl
  | n + 1, a => by rw [prd, prd, a n (by omega), prd_congr n fun m h => a m (by omega)]
theorem prd_rep (v : ∀ n, Commute T (V n)) (v' : ∀ n, Commute T' (V n)) {j : ℕ} : ∀ n, j < n →
    (∀ m < n, m ≠ j → Commute T (A m) ∧ Commute T' (A m)) →
    T * prd V A n * T' = prd V (Function.update A j (T * A j * T')) n
  | 0, h, _ => absurd h (Nat.not_lt_zero j)
  | n + 1, h, a => by
    rw [prd, prd, ← mul_assoc T, (v _).eq, mul_assoc, mul_assoc]
    congr 1
    by_cases e : n = j
    · subst e
      rw [Function.update_self, prd_congr (A := Function.update A n (T * A n * T')) (A' := A) n fun m h => Function.update_of_ne h.ne _ _, mul_assoc (A n),
        ← (prd_comm' v' n fun m h => (a m (by omega) h.ne).2).eq]
      simp only [mul_assoc]
    · rw [Function.update_of_ne e, ← prd_rep v v' n (by omega) fun m h => a m (by omega), ← mul_assoc, ← mul_assoc,
        (a n (by omega) e).1.eq]
      simp only [mul_assoc]
theorem prd_prod (v : ∀ n, Bd (V n) 1) {e : ℕ → ℝ} (e0 : ∀ m, 0 ≤ e m) (a : ∀ m, Bd (A m) (e m)) :
    ∀ n, Bd (prd V A n) (∏ m ∈ range n, e m)
  | 0 => by simpa [prd] using v 0
  | n + 1 => by rw [Finset.prod_range_succ_comm]; exact (v _).con ((a n).mul (prd_prod v e0 a n) (e0 n))
variable (v : ∀ n, Bd (V n) 1) (a : ∀ m, Bd (A m) 1) (ε0 : 0 ≤ ε) {j j' n : ℕ} (hj : j < n)
  (c : ∀ n, Commute T (V n)) (c' : ∀ n, Commute T' (V n)) (k : ∀ m < n, m ≠ j → Commute T (A m) ∧ Commute T' (A m))
  (b : Bd (T * A j * T') ε)
include v a ε0 hj c c' k b
theorem prd_one : Bd (T * prd V A n * T') ε := by
  rw [prd_rep c c' n hj k]
  refine (prd_prod v (e := fun m => if m = j then ε else 1) (fun m => by split_ifs <;> positivity) (fun m => ?_) n).mono
    (by simp [hj])
  by_cases e : m = j
  · subst e; simpa using b
  · simpa [e] using a m
theorem prd_two (hj' : j' < n) (ne : j ≠ j') (d : ∀ n, Commute U (V n)) (d' : ∀ n, Commute U' (V n))
    (k' : ∀ m < n, m ≠ j' → Commute U (A m) ∧ Commute U' (A m)) (b' : Bd (U * A j' * U') ε)
    (x : Commute U T ∧ Commute U T' ∧ Commute U' T ∧ Commute U' T') : Bd (U * (T * prd V A n * T') * U') (ε * ε) := by
  rw [prd_rep c c' n hj k, prd_rep d d' n hj' fun m h h' => ?_, Function.update_of_ne ne.symm]
  · refine (prd_prod v (e := fun m => (if m = j then ε else 1) * if m = j' then ε else 1)
      (fun m => by split_ifs <;> positivity) (fun m => ?_) n).mono (by rw [Finset.prod_mul_distrib]; simp [hj, hj'])
    by_cases e' : m = j'
    · subst e'; simpa [ne.symm] using b'
    by_cases e : m = j
    · subst e; simpa [e'] using b
    · simpa [e, e'] using a m
  · by_cases e : m = j
    · subst e
      rw [Function.update_self]
      exact ⟨(x.1.mul_right (k' m h h').1).mul_right x.2.1, (x.2.2.1.mul_right (k' m h h').2).mul_right x.2.2.2⟩
    · rw [Function.update_of_ne e]; exact k' m h h'
end prd

theorem prd_grow {V A : ℕ → E →ₗ[ℂ] E} {T : E →ₗ[ℂ] E} (p : Proj T) (v : ∀ n, Bd (V n) 1) (a : ∀ m, Bd (A m) 1)
    (c : ∀ n, Commute T (V n)) {e : ℕ → ℝ} (e0 : ∀ m, 0 ≤ e m) (x : E) :
    ∀ n, (∀ m < n, Bd (T * A m * (1 - T)) (e m)) → ‖T (prd V A n x)‖ ≤ ‖T x‖ + (∑ m ∈ range n, e m) * ‖x‖
  | 0, _ => by
    rw [prd, show T (V 0 x) = V 0 (T x) from LinearMap.congr_fun (c 0).eq x]; simpa using v 0 (T x)
  | n + 1, h => by
    have i := prd_grow p v a c e0 x n fun m k => h m (by omega)
    have b := (h n (by omega)).con' (prd_bd v a n) (e0 n) x
    have d := (proj_bd p).con (a n) (T (prd V A n x))
    rw [show T (prd V A (n + 1) x) = V (n + 1) ((T * A n) (T (prd V A n x)) + (T * A n * (1 - T) * prd V A n) x) by
      simp [prd, show ∀ y, T (V (n + 1) y) = V (n + 1) (T y) from LinearMap.congr_fun (c _).eq], Finset.sum_range_succ]
    linarith [v (n + 1) ((T * A n) (T (prd V A n x)) + (T * A n * (1 - T) * prd V A n) x),
      norm_add_le ((T * A n) (T (prd V A n x))) ((T * A n * (1 - T) * prd V A n) x)]

section two
variable {V A A0 : ℕ → E →ₗ[ℂ] E} {I Q : E →ₗ[ℂ] E} {r : ℕ → ℝ} (v : ∀ n, Bd (V n) 1) (a : ∀ n, Bd (A n) 1)
  (a0 : ∀ n, Bd (A0 n) 1) (r0 : ∀ n, 0 ≤ r n) (pI : Proj I) (cv : ∀ n, Commute I (V n)) (ca : ∀ n, Commute I (A0 n))
  {N : ℕ} (h1 : ∀ n < N, Bd ((A n - A0 n) * I) (r n)) (h2 : ∀ n < N, Bd (I * A n * (1 - I)) (r n))
  (h3 : ∀ n < N, Bd (I * (A n - A0 n) * I) (r n ^ 2 / 2))
include v a a0 r0 pI cv ca h1 h2 h3
theorem prd_retRot : ∀ n ≤ N, Bd ((prd V A n - prd V A0 n) * I) (∑ m ∈ range n, r m) ∧
    Bd (I * (prd V A n - prd V A0 n) * I) ((∑ m ∈ range n, r m) ^ 2 / 2)
  | 0, _ => ⟨fun x => by simp [prd], fun x => by simp [prd]⟩
  | n + 1, h => by
    obtain ⟨i1, i2⟩ := prd_retRot n (by omega)
    have c := (prd_comm cv ca n).eq
    have w := prd_bd v a0 n
    have e : (prd V A (n + 1) - prd V A0 (n + 1)) * I
        = V (n + 1) * (A n * ((prd V A n - prd V A0 n) * I) + (A n - A0 n) * I * prd V A0 n) := by
      rw [mul_assoc _ I, c, prd, prd]; noncomm_ring
    rw [Finset.sum_range_succ]
    refine ⟨e ▸ (v _).con (((a n).con i1).add ((h1 n h).con' w (r0 n))), ?_⟩
    rw [show I * (prd V A (n + 1) - prd V A0 (n + 1)) * I = V (n + 1) * (I * A n * (I * (prd V A n - prd V A0 n) * I)
      + I * A n * (1 - I) * ((prd V A n - prd V A0 n) * I) + I * (A n - A0 n) * I * prd V A0 n) by
        rw [mul_assoc, e, ← mul_assoc, (cv _).eq]; noncomm_ring]
    exact ((v _).con (((((proj_bd pI).con (a n)).con i2).add ((h2 n h).mul i1 (r0 n))).add
      ((h3 n h).con' w (by positivity)))).mono (le_of_eq (by ring))
theorem verdictProj (pQ : Proj Q) (cq : Commute I Q) {u : ℝ} (hu : u = ∑ m ∈ range N, r m) {g : E} (hg : I g = g) (b : E) :
    -(2 * (‖g‖ * (u ^ 2 / 2 * ‖g‖ + ‖I b‖ + u * ‖b‖))) ≤ ‖Q (prd V A N (g + b))‖ ^ 2 - ‖Q (prd V A0 N g)‖ ^ 2 ∧
    ‖Q (prd V A N (g + b))‖ ^ 2 - ‖Q (prd V A0 N g)‖ ^ 2
      ≤ 2 * (‖g‖ * (u ^ 2 / 2 * ‖g‖ + ‖I b‖ + u * ‖b‖)) + (u * ‖g‖ + ‖b‖) ^ 2 := by
  obtain ⟨d, rt⟩ := prd_retRot v a a0 r0 pI cv ca h1 h2 h3 N le_rfl
  have gr := prd_grow pI v a cv r0 b N h2
  have d := d g
  have rt := rt g
  have c := prd_comm cv ca N
  have w := prd_bd v a N
  have w0 := prd_bd v a0 N
  rw [← hu] at d rt gr
  generalize prd V A N = W at *
  generalize prd V A0 N = W0 at *
  simp only [Module.End.mul_apply, hg] at d rt
  set e := (W - W0) g + W b with he
  have e1 : ‖Q e‖ ≤ u * ‖g‖ + ‖b‖ := (pQ.le' _).trans ((norm_add_le _ _).trans (add_le_add d (by simpa using w b)))
  have e2 : ‖I e‖ ≤ u ^ 2 / 2 * ‖g‖ + ‖I b‖ + u * ‖b‖ := by
    rw [he, map_add, add_assoc]; exact (norm_add_le _ _).trans (add_le_add rt gr)
  have e3 : ‖Q (W0 g)‖ ≤ ‖g‖ := (pQ.le' _).trans (by simpa using w0 g)
  have e4 : ⟪Q (W0 g), Q e⟫_ℂ = ⟪Q (W0 g), I e⟫_ℂ := by
    rw [← pQ.sym, pQ.ap, ← pI.sym, show I (Q (W0 g)) = Q (W0 (I g)) from LinearMap.congr_fun (cq.mul_right c).eq g, hg]
  have e5 : |(⟪Q (W0 g), I e⟫_ℂ).re| ≤ _ := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul e3 e2 (norm_nonneg _) (norm_nonneg _)))
  rw [show W (g + b) = W0 g + e by simp only [he, map_add, LinearMap.sub_apply]; abel, map_add, nadd, e4]
  have := pow_le_pow_left₀ (norm_nonneg _) e1 2
  rw [abs_le] at e5
  constructor <;> nlinarith [sq_nonneg ‖Q e‖, e5.1, e5.2]
end two

theorem bil {ι : Type} (s : Finset ι) {V C C0 : ℕ → E →ₗ[ℂ] E} {I : E →ₗ[ℂ] E} {B : ι → ℕ → E →ₗ[ℂ] E} (pI : Proj I)
    (pB : ∀ δ j, Proj (B δ j)) (v : ∀ n, Bd (V n) 1) (a0 : ∀ n, Bd (C0 n) 1) (cv : ∀ n, Commute I (V n))
    (ca : ∀ n, Commute I (C0 n)) (bv : ∀ δ j n, Commute (B δ j) (V n)) (ba : ∀ δ ∈ s, ∀ j n, Commute (B δ j) (C0 n))
    {e : ℕ → ℝ} (e0 : ∀ m, 0 ≤ e m) (x : E) : ∀ n, (∀ m < n, ∀ u, I u = u → (⟪u, (C m - C0 m) (prd V C m x)⟫_ℂ).re
      ≤ ∑ δ ∈ s, e m * (‖B δ m u‖ * ‖x‖ + ‖u‖ * ‖B δ m x‖)) → ∀ u, I u = u →
    (⟪u, (prd V C n - prd V C0 n) x⟫_ℂ).re ≤ ∑ m ∈ range n, ∑ δ ∈ s, e m * (‖B δ m u‖ * ‖x‖ + ‖u‖ * ‖B δ m x‖)
  | 0, _, u, _ => by simp [prd]
  | n + 1, h, u, hu => by
    have back : ∀ {X : E →ₗ[ℂ] E}, Bd X 1 → Commute I X → (∀ δ ∈ s, ∀ j, Commute (B δ j) X) → I (X† u) = X† u ∧ ∀ m,
        ∑ δ ∈ s, e m * (‖B δ m (X† u)‖ * ‖x‖ + ‖X† u‖ * ‖B δ m x‖) ≤ ∑ δ ∈ s, e m * (‖B δ m u‖ * ‖x‖ + ‖u‖ * ‖B δ m x‖) :=
      fun {X} b c c' => ⟨(LinearMap.congr_fun (comm_adj pI.sym c) u).trans (congrArg X† hu), fun m =>
        Finset.sum_le_sum fun δ hδ => by
          have b1 := b.adj one_pos.le u
          have b2 := b.adj one_pos.le (B δ m u)
          rw [← show B δ m (X† u) = X† (B δ m u) from LinearMap.congr_fun (comm_adj (pB δ m).sym (c' δ hδ m)) u] at b2
          rw [one_mul] at b1 b2
          have := e0 m
          gcongr⟩
    have k1 := back (v (n + 1)) (cv _) fun δ _ j => bv δ j _
    have k2 := back ((v (n + 1)).con (a0 n)) ((cv _).mul_right (ca n)) fun δ hδ j => (bv δ j _).mul_right (ba δ hδ j n)
    have i := (bil s pI pB v a0 cv ca bv ba e0 x n (fun m k => h m (by omega)) _ k2.1).trans
      (Finset.sum_le_sum fun m _ => k2.2 m)
    have j := (h n (by omega) _ k1.1).trans (k1.2 n)
    rw [adjoint_inner_left] at i j
    rw [show (prd V C (n + 1) - prd V C0 (n + 1)) x = (V (n + 1) * C0 n) ((prd V C n - prd V C0 n) x)
      + V (n + 1) ((C n - C0 n) (prd V C n x)) by simp [prd], inner_add_right, Complex.add_re, Finset.sum_range_succ]
    exact add_le_add i j
theorem root_sum (n : ℕ) (y : ℕ → ℝ) {z : ℝ} (z0 : 0 ≤ z) (h : ∑ m ∈ range n, y m ^ 2 ≤ z ^ 2) :
    ∑ m ∈ range n, √(m : ℝ) * y m ≤ 0.71 * n * z := by
  have s : ∀ n : ℕ, ∑ m ∈ range n, √(m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Real.sq_sqrt (Nat.cast_nonneg n)]; push_cast; nlinarith
  refine (le_abs_self _).trans (abs_le.2 (abs_le_of_sq_le_sq' ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    ((mul_le_mul (s n) h (by positivity) (by positivity)).trans ?_)) (by positivity)))
  nlinarith [sq_nonneg (n * z)]
theorem blk_keep {I I0 N C : E →ₗ[ℂ] E} (a : Commute I N) (b : Commute I0 N) (c : Commute I0 C) (e : I * N = I0 * N) :
    Commute I (N * C * N) := by
  show _ = _
  rw [← mul_assoc, ← mul_assoc, e, mul_assoc _ _ I, ← a.eq, e, b.eq, mul_assoc _ I0, c.eq, ← b.eq]
  simp only [mul_assoc]

theorem Thin.cross {Q O A K S : E →ₗ[ℂ] E} {κ s : ℝ} (t : Thin Q O A K S s) (h : Qry Q O A K κ) :
    Bd (S * cq Q O * (1 - S)) (s * √(4 * κ ^ 2 + 2)) ∧ Bd ((1 - S) * cq Q O * S) (s * √(4 * κ ^ 2 + 2)) := by
  have e : S * O * S = S * O := by rw [mul_assoc, ← t.so.eq, ← mul_assoc, t.p.idem]
  constructor
  · rw [show S * cq Q O * (1 - S) = S * (cq Q O - O) * (1 - S) + (S * O - S * O * S) by noncomm_ring, e, sub_self, add_zero]
    exact (t.se h).con' (proj_bd t.p.compl) (mul_nonneg t.s0 (Real.sqrt_nonneg _))
  · rw [show (1 - S) * cq Q O * S = (1 - S) * ((cq Q O - O) * S) + (O * S - S * O * S) by noncomm_ring, e, t.so.eq,
      sub_self, add_zero]
    exact (proj_bd t.p.compl).con (t.es h)

section cells
variable {B : Type} [Fintype B] {L : Reg B ℂ →ₗ[ℂ] Reg B ℂ} {P : ℕ → B → Prop} {n : ℕ} {ε : ℝ} {v : Reg B ℂ}
theorem pj_le_range {q : B → Prop} {r : ℕ → B → Prop} (h : ∀ b, q b → ∃ j < n, r j b) (x : Reg B ℂ) :
    ‖pj q x‖ ^ 2 ≤ ∑ j ∈ range n, ‖pj (r j) x‖ ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range fun j => ‖pj (r j) x‖ ^ 2]
  exact pj_union (fun b k => (h b k).elim fun j c => ⟨⟨j, c.1⟩, c.2⟩) x
theorem pj_mono {q r : B → Prop} (h : ∀ b, q b → r b) (x : Reg B ℂ) : ‖pj q x‖ ≤ ‖pj r x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((pj_proj _).le_of (pj_proj _) (pj_mul_of' h) x)
theorem pj_ne {q : B → Prop} {x : Reg B ℂ} {b : B} (h : pj q x b ≠ 0) : q b ∧ x b ≠ 0 := by
  rw [pj_ap] at h; split_ifs at h with c
  exacts [⟨c, h⟩, absurd rfl h]
theorem uq_sum (uq : ∀ b, v b ≠ 0 → ∀ j < n, ∀ j' < n, P j b → P j' b → j = j') :
    ∑ j ∈ range n, ‖pj (P j) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) ((pj_orth (p := fun j b => (j < n ∧ v b ≠ 0) ∧ P j b)
    fun j j' b a a' => uq b a.1.2 j a.1.1 j' a'.1.1 a.2 a'.2).sum_le (range n) v)
  rw [pj_supp (x := v) (p := P j) (q := fun b => (j < n ∧ v b ≠ 0) ∧ P j b) fun b hb =>
    (and_iff_right ⟨mem_range.1 hj, hb⟩).symm]
theorem gainL (g : ∀ j < n, Bd (pj (P j) * L * pj fun b => ¬ P j b) ε) (s : ∀ b, v b ≠ 0 → ∀ j < n, ¬ P j b) :
    ‖pj (fun b => ∃ j < n, P j b) (L v)‖ ^ 2 ≤ n * ε ^ 2 * ‖v‖ ^ 2 := by
  refine (pj_le_range (fun b k => k) _).trans ((Finset.sum_le_card_nsmul _ _ ((ε * ‖v‖) ^ 2) fun j hj => ?_).trans_eq
    (by rw [card_range, nsmul_eq_mul]; ring))
  have := g j (mem_range.1 hj) v
  rw [Module.End.mul_apply, pj_fix_iff.2 fun b hb => s b hb j (mem_range.1 hj)] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2
variable (uq : ∀ b, v b ≠ 0 → ∀ j < n, ∀ j' < n, P j b → P j' b → j = j')
include uq
theorem missL (g : ∀ j < n, Bd ((pj fun b => ¬ P j b) * L * pj (P j)) ε) (s : ∀ b, v b ≠ 0 → ∃ j < n, P j b) :
    ‖pj (fun b => ∀ j < n, ¬ P j b) (L v)‖ ^ 2 ≤ n * ε ^ 2 * ‖v‖ ^ 2 := by
  have e : v = ∑ j ∈ range n, pj (P j) v := by
    ext b
    simp only [WithLp.ofLp_sum, Finset.sum_apply, pj_ap]
    by_cases hb : v b = 0
    · simp [hb]
    obtain ⟨j, hj, c⟩ := s b hb
    rw [Finset.sum_eq_single j (fun j' h ne => if_neg fun c' => ne (uq b hb _ (mem_range.1 h) _ hj c' c))
      (fun h => absurd (mem_range.2 hj) h), if_pos c]
  have k : ‖pj (fun b => ∀ j < n, ¬ P j b) (L v)‖ ≤ ∑ j ∈ range n, ε * ‖pj (P j) v‖ := by
    nth_rw 1 [e]
    rw [map_sum, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => (pj_mono (fun b k => k j (mem_range.1 hj)) _).trans ?_)
    simpa only [Module.End.mul_apply, (pj_proj (P j)).ap] using g j (mem_range.1 hj) (pj (P j) v)
  refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (uq_sum uq) (by positivity)
theorem pairL (g : ∀ j < n, Bd (pj (P j) * L * pj fun b => ¬ P j b) ε) (g2 : ∀ j < n, ∀ j' < n, j ≠ j' →
    Bd (pj (P j') * (pj (P j) * L * pj fun b => ¬ P j b) * pj fun b => ¬ P j' b) (ε * ε)) :
    ‖pj (fun b => ∃ j' < n, ∃ j < j', P j' b ∧ P j b) (L v)‖ ^ 2 ≤ (2.02 * (n * ε ^ 2) + 101 * (n * ε ^ 2) ^ 2) * ‖v‖ ^ 2 := by
  have one : ∀ j < n, ∀ j' < n, j ≠ j' → ‖pj (P j') (L (pj (P j) v))‖ ≤ ε * ‖pj (P j) v‖ := fun j h j' h' ne => by
    have := g j' h' (pj (P j) v)
    rwa [Module.End.mul_apply, pj_fix_iff.2 fun b hb c => ne (uq b (pj_ne hb).2 _ h _ h' (pj_ne hb).1 c)] at this
  have tri : ∀ (y : ℕ → ℝ) (z : ℝ), (∀ j, 0 ≤ y j) → 0 ≤ z → ∀ n : ℕ, ∑ j' ∈ range n, ∑ j ∈ range j', (y j + y j' + z)
      ≤ n * ∑ j ∈ range n, y j + n ^ 2 * z := fun y z y0 z0 n => by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul] at ih ⊢
      push_cast
      nlinarith [y0 n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) z0]
  refine (pj_le_range (fun b k => k) _).trans ((Finset.sum_le_sum fun j' h' => (pj_le_range (fun b k => k) _).trans
    (Finset.sum_le_sum fun j h => ?_)).trans ((tri (fun j => 2.02 * ε ^ 2 * ‖pj (P j) v‖ ^ 2) (101 * (ε * ε * ‖v‖) ^ 2)
      (fun j => by positivity) (by positivity) n).trans ?_))
  · have h' := mem_range.1 h'
    have lt := mem_range.1 h
    have a := (pj_mono (q := fun b => P j' b ∧ P j b) (fun b k => k.1) _).trans (one j (by omega) j' h' lt.ne)
    have a' := (pj_mono (q := fun b => P j' b ∧ P j b) (fun b k => k.2) _).trans (one j' h' j (by omega) lt.ne')
    have c := g2 j (by omega) j' h' lt.ne v
    simp only [Module.End.mul_apply] at c
    rw [← Module.End.mul_apply (pj (P j')), pj_mul] at c
    have e : v = pj (P j) v + pj (P j') v + pj (fun b => ¬ P j b) (pj (fun b => ¬ P j' b) v) := by
      ext b
      simp only [PiLp.add_apply, pj_ap]
      by_cases hb : v b = 0
      · simp [hb]
      have := uq b hb j (by omega) j' h'
      by_cases c1 : P j b <;> by_cases c2 : P j' b <;> simp_all
    have k := norm_add₃_le.trans (add_le_add (add_le_add a a') c)
    rw [← map_add, ← map_add, ← map_add, ← map_add, ← e] at k
    refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans ?_
    nlinarith [sq_nonneg (ε * ‖pj (P j) v‖ - ε * ‖pj (P j') v‖),
      sq_nonneg (ε * ‖pj (P j) v‖ + ε * ‖pj (P j') v‖ - 100 * (ε * ε * ‖v‖))]
  · rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (uq_sum uq) (show 0 ≤ n * (2.02 * ε ^ 2) by positivity)]
omit uq
/-- What a layer needs for one digest. -/
structure Mv (L : Reg B ℂ →ₗ[ℂ] Reg B ℂ) (P : ℕ → B → Prop) (n : ℕ) (ε : ℝ) : Prop where
  ε0 : 0 ≤ ε
  g : ∀ j < n, Bd (pj (P j) * L * pj fun b => ¬ P j b) ε
  m : ∀ j < n, Bd ((pj fun b => ¬ P j b) * L * pj (P j)) ε
  g2 : ∀ j < n, ∀ j' < n, j ≠ j' → Bd (pj (P j') * (pj (P j) * L * pj fun b => ¬ P j b) * pj fun b => ¬ P j' b) (ε * ε)
  m2 : ∀ j < n, ∀ j' < n, j ≠ j' → Bd ((pj fun b => ¬ P j' b) * ((pj fun b => ¬ P j b) * L * pj (P j)) * pj (P j')) (ε * ε)
theorem Mv.adj (h : Mv L P n ε) : Mv L† P n ε := by
  have s := fun q : B → Prop => sym_adj (pj_proj q).sym
  refine ⟨h.ε0, fun j k => ?_, fun j k => ?_, fun j k j' k' ne => ?_, fun j k j' k' ne => ?_⟩
  · simpa only [adj_mul, s, mul_assoc] using (h.m j k).adj h.ε0
  · simpa only [adj_mul, s, mul_assoc] using (h.g j k).adj h.ε0
  · simpa only [adj_mul, s, mul_assoc] using (h.m2 j k j' k' ne).adj (mul_self_nonneg ε)
  · simpa only [adj_mul, s, mul_assoc] using (h.g2 j k j' k' ne).adj (mul_self_nonneg ε)
theorem Mv.leave (h : Mv L P n ε) {O O2 U : B → Prop} (c : Commute (pj fun b => O b ∧ ¬ O2 b) L)
    (c' : Commute (pj fun b => ¬ O b) L) (hU : ∀ b, U b ↔ ((O b ∧ ¬ O2 b) ∧ ∀ j < n, ¬ P j b) ∨
      (¬ O b ∧ (∃ j < n, P j b) ∧ ∀ j < n, ∀ j' < n, P j b → P j' b → j = j')) (s : ∀ b, v b ≠ 0 → U b) :
    ‖pj (fun b => ¬ U b) (L v)‖ ^ 2 ≤ (3.02 * (n * ε ^ 2) + 101 * (n * ε ^ 2) ^ 2) * ‖v‖ ^ 2 := by
  have e : pj (fun b => O b ∧ ¬ O2 b) v + pj (fun b => ¬ O b) v = v := by
    rw [pj_supp (q := O) fun b hb => ⟨And.left, fun o => ((hU b).1 (s b hb)).elim And.left fun k => absurd o k.1⟩, pj_not]
    simp
  have s2 := fun b (hb : pj (fun b => ¬ O b) v b ≠ 0) =>
    (((hU b).1 (s b (pj_ne hb).2)).resolve_left fun k => (pj_ne hb).1 k.1.1).2
  have a1 := gainL h.g (v := pj (fun b => O b ∧ ¬ O2 b) v) fun b hb =>
    (((hU b).1 (s b (pj_ne hb).2)).resolve_right fun k => k.1 (pj_ne hb).1.1).2
  have a2 := missL (fun b hb => (s2 b hb).2) h.m fun b hb => (s2 b hb).1
  have a3 := pairL (fun b hb => (s2 b hb).2) h.g h.g2
  rw [← Module.End.mul_apply L, ← c.eq, Module.End.mul_apply, ← Module.End.mul_apply (pj _), pj_mul] at a1
  rw [← Module.End.mul_apply L, ← c'.eq, Module.End.mul_apply, ← Module.End.mul_apply (pj _), pj_mul] at a2 a3
  have py := (pj_proj O).pyth v
  rw [← pj_not] at py
  have m := pow_le_pow_left₀ (norm_nonneg _) (pj_mono (q := fun b => O b ∧ ¬ O2 b) (fun b k => k.1) v) 2
  refine (pj_le_or' (L v) fun b hb k => ?_).trans ((add_le_add a1 ((pj_le_or (fun b k => k) _).trans
    (add_le_add a2 a3))).trans ?_)
  · have o : (O b ∧ ¬ O2 b) ∨ ¬ O b := by
      by_contra z
      rw [not_or] at z
      rw [← e, map_add, ← Module.End.mul_apply L, ← Module.End.mul_apply L, ← c.eq, ← c'.eq] at hb
      simp only [PiLp.add_apply, Module.End.mul_apply, pj_ap, if_neg z.1, if_neg z.2] at hb
      simp at hb
    rw [hU] at k
    rcases o with o | o
    · exact Or.inl ⟨by_contra fun z => k (Or.inl ⟨o, fun j hj p => z ⟨j, hj, p⟩⟩), o⟩
    · by_cases z : ∃ j < n, P j b
      · refine Or.inr (Or.inr ⟨by_contra fun y => k (Or.inr ⟨o, z, fun j hj j' hj' p p' => ?_⟩), o⟩)
        rcases lt_trichotomy j j' with l | l | l
        exacts [absurd ⟨j', hj', j, l, p', p⟩ y, l, absurd ⟨j, hj, j', l, p, p'⟩ y]
      · exact Or.inr (Or.inl ⟨fun j hj p => z ⟨j, hj, p⟩, o⟩)
  · have t0 : 0 ≤ n * ε ^ 2 := by positivity
    rw [← py]
    generalize n * ε ^ 2 = t at *
    nlinarith [mul_le_mul_of_nonneg_left m t0, mul_nonneg t0 (sq_nonneg ‖pj O v‖), mul_nonneg (sq_nonneg t) (sq_nonneg ‖pj O v‖)]
end cells

end QueryEngine
