import Quantum.Weak.Proof.PairsInd
/-! # The distance of two runs against the weights of their tests -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε ι : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem M_nonneg_ofReal (x : S.Basis → ℂ) : M x = .ofReal (mass x) := rfl
/-- One layer, with terms in ℝ≥0∞. -/
theorem step_pairM {w w' lam : ℝ} (hw : w ^ 2 ≤ 1) (hw' : w' ^ 2 ≤ 1) (h1 : w * w' ≤ 1) (hl : 0 < lam) (P : S.Basis → Prop)
    (a b : S.Basis → ℂ) :
    M (scale w P a - scale w' P b) + .ofReal (1 - w ^ 2) * M (cut P a) + .ofReal (1 - w' ^ 2) * M (cut P b) ≤
      M (a - b) + .ofReal (1 - w * w') * (.ofReal lam * M (cut P a) + .ofReal (1 / lam) * M (cut P b)) := by
  have s := step_pair (lam := lam) h1 hl P a b
  have m1 := mass_nonneg (scale w P a - scale w' P b); have m2 := mass_nonneg (cut P a); have m3 := mass_nonneg (cut P b)
  have m4 := mass_nonneg (a - b)
  have c1 : 0 ≤ 1 - w ^ 2 := by linarith
  have c2 : 0 ≤ 1 - w' ^ 2 := by linarith
  have c3 : 0 ≤ 1 - w * w' := by linarith
  unfold M
  simp only [← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul c2, ← ENNReal.ofReal_mul hl.le,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / lam by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul c3,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Means with weights of sum one pass a bound with two weights through. -/
theorem wsum_comb (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) (D A B : ι → ℝ≥0∞) (c1 c2 C L L' m : ℝ≥0∞)
    (h : ∀ i, w i ≠ 0 → D i + c1 * A i + c2 * B i ≤ m + C * (L * A i + L' * B i)) :
    ∑' i, w i * D i + c1 * ∑' i, w i * A i + c2 * ∑' i, w i * B i ≤
      m + C * (L * ∑' i, w i * A i + L' * ∑' i, w i * B i) := by
  have e1 : ∑' i, w i * D i + c1 * ∑' i, w i * A i + c2 * ∑' i, w i * B i = ∑' i, w i * (D i + c1 * A i + c2 * B i) := by
    rw [wsum_add, wsum_add, wsum_mul, wsum_mul]
  have e2 : m + C * (L * ∑' i, w i * A i + L' * ∑' i, w i * B i) = ∑' i, w i * (m + C * (L * A i + L' * B i)) := by
    rw [wsum_add, wsum_mul, wsum_add, wsum_mul, wsum_mul, ENNReal.tsum_mul_right, hw, one_mul]
  rw [e1, e2]; exact wsum_le h
theorem fsum_comb {m' : ℕ} (D A B : Fin (m' + 1) → ℝ≥0∞) (N : Fin (m' + 1) → ℝ≥0∞) (c1 c2 C L L' m : ℝ≥0∞) (hN : ∑ o, N o = m)
    (h : ∀ o, D o + c1 * A o + c2 * B o ≤ N o + C * (L * A o + L' * B o)) :
    ∑ o, D o + c1 * ∑ o, A o + c2 * ∑ o, B o ≤ m + C * (L * ∑ o, A o + L' * ∑ o, B o) := by
  calc ∑ o, D o + c1 * ∑ o, A o + c2 * ∑ o, B o = ∑ o, (D o + c1 * A o + c2 * B o) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ o, (N o + C * (L * A o + L' * B o)) := Finset.sum_le_sum fun o _ => h o
    _ = _ := by rw [Finset.sum_add_distrib, hN, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
theorem M_op_sub {m' : ℕ} {op : Fin (m' + 1) → Matrix S.Basis S.Basis ℂ} (hop : ∑ i, (op i)ᴴ * op i = 1) (u v : S.Basis → ℂ) :
    ∑ o, M (op o *ᵥ u - op o *ᵥ v) = M (u - v) := by
  simp only [← mulVec_sub]; exact M_op hop _
theorem M_layer (l : Finset (Fin S.K)) (x : S.X → S.V) (a b : S.Basis → ℂ) : M (shift l x a - shift l x b) = M (a - b) := by
  rw [shift_sub, M_shift]

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop)

/-- The distance of the runs at w and w' and the weights of their tests, for any lam > 0. -/
theorem pair_inv {w w' lam : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hw' : 0 ≤ w') (hw1' : w' ≤ 1) (hl : 0 < lam)
    {t : Tree S Q R α} {c ok q d n} (ht : t.Caps c ok q d n) (s u v e) :
    dd E val h hit stop w w' t s u v e + .ofReal (1 - w ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w t u s e +
      .ofReal (1 - w' ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w' t v s e ≤
    M (u - v) + .ofReal (1 - w * w') * (.ofReal lam * wt E val h hit (fun s x => hit s x ∨ stop s x) w t u s e +
      .ofReal (1 / lam) * wt E val h hit (fun s x => hit s x ∨ stop s x) w' t v s e) := by
  have p2 : w ^ 2 ≤ 1 := by nlinarith
  have p2' : w' ^ 2 ≤ 1 := by nlinarith
  have p1 : w * w' ≤ 1 := by nlinarith
  induction t generalizing s u v e q d n with
  | ret a => simp [dd, wt]
  | draw p k ih =>
    simp only [dd, wt]
    exact wsum_comb _ p.tsum_coe _ _ _ _ _ _ _ _ _ fun b hb => ih b (ht b ((PMF.mem_support_iff p b).2 hb)) s u v e
  | ask x k ih =>
    simp only [dd, wt]
    by_cases a : hit s x
    · simp [a]
    · by_cases b : stop s x
      · simp [a, b]
      · simp only [a, b, if_false, or_self]
        exact wsum_comb _ (PMF.tsum_coe _) _ _ _ _ _ _ _ _ _ fun r _ => ih r.1.1 (ht.2 r.1.1) r.1.2 u v r.2
  | act m op k ih =>
    simp only [dd, wt]
    exact fsum_comb _ _ _ _ _ _ _ _ _ _ (M_op_sub ht.1 u v) fun o => ih o (ht.2 o) s _ _ e
  | layer l f k ih =>
    simp only [dd, wt]
    set P := Meets (hit s) l f
    set x := adds val h f s e
    have I := ih ht.2.2.2 s (shift l x (scale w P u)) (shift l x (scale w' P v)) e
    rw [M_layer] at I
    have st := step_pairM (lam := lam) p2 p2' p1 hl P u v
    calc _ = (dd E val h hit stop w w' k s (shift l x (scale w P u)) (shift l x (scale w' P v)) e +
            .ofReal (1 - w ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w k (shift l x (scale w P u)) s e +
            .ofReal (1 - w' ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w' k (shift l x (scale w' P v)) s e) +
          (.ofReal (1 - w ^ 2) * M (cut P u) + .ofReal (1 - w' ^ 2) * M (cut P v)) := by ring
      _ ≤ (M (scale w P u - scale w' P v) + .ofReal (1 - w * w') *
            (.ofReal lam * wt E val h hit (fun s x => hit s x ∨ stop s x) w k (shift l x (scale w P u)) s e +
              .ofReal (1 / lam) * wt E val h hit (fun s x => hit s x ∨ stop s x) w' k (shift l x (scale w' P v)) s e)) +
          (.ofReal (1 - w ^ 2) * M (cut P u) + .ofReal (1 - w' ^ 2) * M (cut P v)) := by gcongr
      _ = (M (scale w P u - scale w' P v) + .ofReal (1 - w ^ 2) * M (cut P u) + .ofReal (1 - w' ^ 2) * M (cut P v)) +
          .ofReal (1 - w * w') * (.ofReal lam * wt E val h hit (fun s x => hit s x ∨ stop s x) w k (shift l x (scale w P u)) s e +
              .ofReal (1 / lam) * wt E val h hit (fun s x => hit s x ∨ stop s x) w' k (shift l x (scale w' P v)) s e) := by ring
      _ ≤ (M (u - v) + .ofReal (1 - w * w') * (.ofReal lam * M (cut P u) + .ofReal (1 / lam) * M (cut P v))) +
          .ofReal (1 - w * w') * (.ofReal lam * wt E val h hit (fun s x => hit s x ∨ stop s x) w k (shift l x (scale w P u)) s e +
              .ofReal (1 / lam) * wt E val h hit (fun s x => hit s x ∨ stop s x) w' k (shift l x (scale w' P v)) s e) :=
          by gcongr
      _ = _ := by ring
end Quantum.Weak
