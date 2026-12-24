import LatticeFold.Extraction
/-! The constants for any number of rounds, and the bad sets of a batching round and two sumcheck rounds. -/
open Finset Polynomial
noncomputable section
namespace LatticeFold
open Classical

theorem rounds_core {r k : ℕ} (r0 : 1 ≤ r) (k0 : 1 ≤ k) {b s Ah Az CR α φ : ℝ} (b0 : 0 < b) (hs : s = max 1 (r / 3 : ℝ))
    (h0 : 0 ≤ Ah) (h1 : Ah ≤ b / 2 ^ 12) (h2 : r.choose 2 * Ah ≤ 3 * (b / 2 ^ 12)) (hz : Az ≤ b / 2 ^ 10 / s)
    (c0 : 0 ≤ CR) (c1 : CR ≤ b / 2 ^ 15 / s) (c2 : (k - 1 : ℕ) * CR ≤ 10 * (b / 2 ^ 15 / s)) (a0 : 0 ≤ α)
    (a1 : α ≤ b / 2 ^ 9 / s) (f0 : 0 ≤ φ) (f1 : φ ^ 2 ≤ b / 64 / s) :
    bound r k (b / (2560 * k * s)) (b / 256 + r * (b / (768 * s))) Ah Az CR α φ ≤ 0.88 * b := by
  have s1 : 1 ≤ s := hs ▸ le_max_left _ _
  have sr : (r : ℝ) ≤ 3 * s := by linarith [hs ▸ le_max_right (1 : ℝ) (r / 3)]
  have rp : (1 : ℝ) ≤ r := Nat.one_le_cast.2 r0
  have kp : (1 : ℝ) ≤ k := Nat.one_le_cast.2 k0
  obtain ⟨c, hc⟩ : ∃ c, c = b / s := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; positivity
  have cs : c * s = b := by rw [hc]; field_simp
  have cb : c ≤ b := by nlinarith
  have rc : r * c ≤ 3 * b := by nlinarith
  have dv : ∀ x : ℝ, b / x / s = c / x := fun x => by rw [hc, div_right_comm]
  rw [dv] at hz c1 c2 a1 f1
  have hA : Ah ≤ c / 2 ^ 12 ∧ (r + 1) * Ah ≤ 4 * (c / 2 ^ 12) := by
    rcases le_total (r : ℝ) 3 with l | l
    · have : c = b := by rw [hc, hs, max_eq_left (by linarith), div_one]
      rw [this]; exact ⟨h1, by nlinarith⟩
    · have e : s = r / 3 := by rw [hs, max_eq_right (by linarith)]
      rw [Nat.cast_choose_two] at h2
      have x0 : 0 ≤ s * Ah := by positivity
      have x : s * Ah * (r - 1) ≤ 2 * (b / 2 ^ 12) := by rw [e]; linarith
      constructor <;> refine le_of_mul_le_mul_left ?_ (show 0 < s by linarith) <;> nlinarith
  have sc := Real.sqrt_nonneg c
  have qc := Real.sq_sqrt cp.le
  have sb := Real.sqrt_nonneg b
  have qb := Real.sq_sqrt b0.le
  have rt : ∀ {d : ℝ} (_ : 0 ≤ d) (x e : ℝ), 0 ≤ e → x ≤ e ^ 2 * d → √x ≤ e * √d := fun d0 x e e0 h =>
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt d0]; exact h⟩
  have sq : ∀ {d : ℝ} (_ : 0 ≤ d) (x e : ℝ), 0 ≤ x → x ≤ e * √d → x ^ 2 ≤ e ^ 2 * d := fun d0 x e x0 h =>
    (pow_le_pow_left₀ x0 h 2).trans_eq (by rw [mul_pow, Real.sq_sqrt d0])
  unfold bound
  simp only []
  have k1 : 40 * (k : ℝ) * (b / (2560 * k * s)) = c / 64 := by rw [hc]; field_simp; norm_num
  have k2 : (r : ℝ) * (b / (768 * s)) = r * c / 768 := by rw [hc]; field_simp
  rw [k1, k2]
  have e1 := rt cp.le (c / 64 + Az + (r + 1) * Ah) 0.13259 (by norm_num) (by linarith [hA.2])
  have e2 := rt cp.le (((k - 1 : ℕ) : ℝ) * CR) 0.01747 (by norm_num) (by linarith)
  have e3 := sq cp.le _ 0.15006 (by positivity) ((add_le_add e1 e2).trans_eq (by ring))
  have u0 := sq_nonneg (√(c / 64 + Az + (r + 1) * Ah) + √(((k - 1 : ℕ) : ℝ) * CR))
  generalize (√(c / 64 + Az + (r + 1) * Ah) + √(((k - 1 : ℕ) : ℝ) * CR)) ^ 2 = u at *
  have e4 := rt cp.le (2 * (u + CR) + α) 0.217 (by norm_num) (by linarith)
  have ef : φ ≤ 0.125 * √c := by
    have := rt cp.le (φ ^ 2) 0.125 (by norm_num) (by linarith)
    rwa [Real.sqrt_sq f0] at this
  have e5 := sq cp.le _ 0.342 (by positivity) ((add_le_add e4 ef).trans_eq (by ring))
  have e6 := rt b0.le (b / 256 + r * c / 768) 0.0884 (by norm_num) (by linarith)
  have e7 := rt b0.le (r * (u + CR)) 0.2601 (by norm_num) (by
    have := mul_le_mul_of_nonneg_left (show u + CR ≤ 0.02255 * c by linarith) (show (0 : ℝ) ≤ r by linarith)
    nlinarith)
  have e8 := sq b0.le _ 0.3485 (by positivity) ((add_le_add e6 e7).trans_eq (by ring))
  have g0 := sq_nonneg (√(b / 256 + r * c / 768) + √(r * (u + CR)))
  generalize (√(b / 256 + r * c / 768) + √(r * (u + CR))) ^ 2 = g at *
  have x0 : 0 ≤ g / r + Ah + α := by positivity
  have x1 : r * (g / r + Ah + α) ≤ 0.1281 * b := by
    have p := mul_le_mul_of_nonneg_left hA.1 (show (0 : ℝ) ≤ r by linarith)
    have q := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ r by linarith)
    rw [mul_add, mul_add, mul_div_cancel₀ _ (by linarith : (r : ℝ) ≠ 0)]
    rw [← mul_div_assoc] at p q
    linarith
  have x2 : r * φ ^ 2 ≤ 3 / 64 * b := by
    have := mul_le_mul_of_nonneg_left f1 (show (0 : ℝ) ≤ r by linarith)
    rw [← mul_div_assoc] at this; linarith
  have x3 := Real.sq_sqrt x0
  generalize g / r + Ah + α = x at *
  have x4 : r * (√x + φ) ^ 2 ≤ (1 + 0.6) * (r * x) + (1 + 1 / 0.6) * (r * φ ^ 2) := by
    have := mul_nonneg (show (0 : ℝ) ≤ r by linarith) (sq_nonneg (0.6 * √x - φ))
    have e : (1 + 0.6) * (r * x) + (1 + 1 / 0.6) * (r * φ ^ 2) - r * (√x + φ) ^ 2 = r * (0.6 * √x - φ) ^ 2 / 0.6 := by
      nth_rw 1 [← x3]; ring
    have : 0 ≤ r * (0.6 * √x - φ) ^ 2 / 0.6 := by positivity
    linarith
  norm_num at e5 x4 ⊢
  linarith

/-- A batching round and two sumcheck rounds. A challenge is a cell value, read as work bits in G, a uniform part and a
rest. Ξ is a polynomial in X₂ whose coefficients are polynomials in X₁. Eqs stands for the equations Y_i = Ev W_i. -/
structure Sumcheck (F St Msg Wt Val G R1 R2 R3 : Type) [Field F] (l D1 D2 D3 : ℕ) where
  e1 : Val ≃ G × (Fin l → F) × R1
  e2 : Val ≃ G × F × R2
  e3 : Val ≃ G × F × R3
  g0 : G
  (H1 H2 : Finset F)
  Wit : St → Msg → Wt → Prop
  Ξ : St → Msg → Wt → (Fin l → F) → F[X][X]
  deg1 : ∀ x m W ρ n, ((Ξ x m W ρ).coeff n).degree < D2
  deg2 : ∀ x m W ρ, (Ξ x m W ρ).degree < D3
  t : St → Msg → (Fin l → F) → F
  Ψ : St → Msg → Wt → MvPolynomial (Fin l) F
  degΨ : ∀ x m W, (Ψ x m W).totalDegree ≤ D1
  evΨ : ∀ x m W ρ, MvPolynomial.eval ρ (Ψ x m W) = ∑ h1 ∈ H1, ∑ h2 ∈ H2, (Ξ x m W ρ).evalEval h1 h2 - t x m ρ
  neΨ : ∀ x m W, ¬ Wit x m W → Ψ x m W ≠ 0
  (s1 s2 : Msg → F[X])
  degs1 : ∀ m, (s1 m).degree < D2
  degs2 : ∀ m, (s2 m).degree < D3
  v : St → (Fin 4 → Msg) → (Fin 3 → Val) → F
  Eqs : St → (Fin 4 → Msg) → (Fin 3 → Val) → Wt → Prop
  hv : ∀ x M ρ W, Eqs x M ρ W → v x M ρ = (Ξ x (M 0) W (e1 (ρ 0)).2.1).evalEval (e2 (ρ 1)).2.1 (e3 (ρ 2)).2.1

namespace Sumcheck
variable {F St Msg Wt Val G R1 R2 R3 : Type} [Field F] {l D1 D2 D3 : ℕ} (S : Sumcheck F St Msg Wt Val G R1 R2 R3 l D1 D2 D3)
/-- The verifier's checks on the earlier rounds. -/
def Vis (x : St) (M : Fin 4 → Msg) (ρ : Fin 3 → Val) : Prop :=
  ((S.e1 (ρ 0)).1 = S.g0 ∧ (S.e2 (ρ 1)).1 = S.g0 ∧ (S.e3 (ρ 2)).1 = S.g0) ∧
    ∑ h ∈ S.H1, (S.s1 (M 1)).eval h = S.t x (M 0) (S.e1 (ρ 0)).2.1 ∧
    ∑ h ∈ S.H2, (S.s2 (M 2)).eval h = (S.s1 (M 1)).eval (S.e2 (ρ 1)).2.1 ∧
    (S.s2 (M 2)).eval (S.e3 (ρ 2)).2.1 = S.v x M ρ
/-- The true polynomials. -/
def true1 (x : St) (M : Fin 4 → Msg) (ρ : Fin 3 → Val) (W : Wt) : F[X] :=
  ∑ h ∈ S.H2, (S.Ξ x (M 0) W (S.e1 (ρ 0)).2.1).eval (C h)
def true2 (x : St) (M : Fin 4 → Msg) (ρ : Fin 3 → Val) (W : Wt) : F[X] :=
  (S.Ξ x (M 0) W (S.e1 (ρ 0)).2.1).map (evalRingHom (S.e2 (ρ 1)).2.1)
/-- The bad sets: zero work bits, and a zero of Ψ, or of the nonzero difference between a message and the true
polynomial. -/
def Bad [Fintype Val] (j : Fin 3) (x : St) (M : Fin 4 → Msg) (ρ : Fin 3 → Val) (W : Wt) : Finset Val :=
  match j with
  | 0 => univ.filter fun v => (S.e1 v).1 = S.g0 ∧ MvPolynomial.eval (S.e1 v).2.1 (S.Ψ x (M 0) W) = 0
  | 1 => univ.filter fun v => (S.e2 v).1 = S.g0 ∧ (S.s1 (M 1) - S.true1 x M ρ W ≠ 0 ∧
      (S.s1 (M 1) - S.true1 x M ρ W).eval (S.e2 v).2.1 = 0)
  | 2 => univ.filter fun v => (S.e3 v).1 = S.g0 ∧ (S.s2 (M 2) - S.true2 x M ρ W ≠ 0 ∧
      (S.s2 (M 2) - S.true2 x M ρ W).eval (S.e3 v).2.1 = 0)

theorem count {T R : Type} [Fintype Val] [Fintype G] [Fintype T] [Fintype R] (e : Val ≃ G × T × R) (g : G) {p : Finset T}
    {δ : ℝ} (h : (p.card : ℝ) ≤ δ * Fintype.card T) {s : Finset Val} (hs : ∀ v, v ∈ s ↔ (e v).1 = g ∧ (e v).2.1 ∈ p) :
    (s.card : ℝ) ≤ δ / Fintype.card G * Fintype.card Val := by
  have G0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨g⟩)
  have a : s.card = (({g} : Finset G) ×ˢ (p ×ˢ (univ : Finset R))).card :=
    card_equiv e fun v => by simp only [hs, mem_product, mem_singleton, mem_univ, and_true]
  rw [a, card_product, card_product, card_singleton, card_univ, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  push_cast
  rw [one_mul, ← mul_assoc, div_mul_cancel₀ _ G0.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
theorem roots_le [Fintype F] {p : F[X]} {D : ℕ} (h : p.degree < D) :
    ((univ.filter fun a => p ≠ 0 ∧ p.eval a = 0).card : ℝ) ≤ D / Fintype.card F * Fintype.card F := by
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_le]
  refine (card_le_card (t := p.roots.toFinset) fun a k => ?_).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' p).trans (natDegree_le_of_degree_le h.le)))
  exact Multiset.mem_toFinset.2 ((mem_roots (mem_filter.1 k).2.1).2 (mem_filter.1 k).2.2)
theorem true1_deg (x M ρ W) : (S.true1 x M ρ W).degree < D2 := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [eval_eq_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  show _ * C h ^ n ∈ _
  rw [← C_pow, mul_comm, C_mul']
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (S.deg1 _ _ _ _ n))

variable [Fintype F] [Fintype Val] [Fintype G] [Fintype R1] [Fintype R2] [Fintype R3]
theorem sparse (j x M ρ W) (h : ¬ S.Wit x (M 0) W) :
    ((S.Bad j x M ρ W).card : ℝ) ≤ (![D1, D2, D3] j : ℕ) / Fintype.card F / Fintype.card G * Fintype.card Val := by
  have F0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  match j with
  | 0 =>
    refine count S.e1 S.g0 (p := univ.filter fun a => MvPolynomial.eval a (S.Ψ x (M 0) W) = 0) ?_ fun v => by
      simp only [Bad, mem_filter, mem_univ, true_and]
    have := MvPolynomial.schwartz_zippel_totalDegree (S.neΨ x _ W h) (univ : Finset F)
    rw [Fintype.piFinset_univ, card_univ] at this
    have b := (NNRat.cast_le (K := ℝ)).2 this
    push_cast at b
    rw [div_le_iff₀ (by positivity)] at b
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (le_of_eq_of_le (by congr) b).trans ?_
    gcongr; exact S.degΨ _ _ _
  | 1 =>
    exact count S.e2 S.g0 (roots_le (D := D2) ((degree_sub_le _ _).trans_lt (max_lt (S.degs1 (M 1)) (S.true1_deg x M ρ W))))
      fun v => by simp only [Bad, mem_filter, mem_univ, true_and]
  | 2 =>
    have d : (S.true2 x M ρ W).degree < D3 := degree_map_le.trans_lt (S.deg2 _ _ _ _)
    exact count S.e3 S.g0 (roots_le (D := D3) ((degree_sub_le _ _).trans_lt (max_lt (S.degs2 (M 2)) d)))
      fun v => by simp only [Bad, mem_filter, mem_univ, true_and]
theorem past (j : Fin 3) (x M M' ρ ρ' W) (hM : ∀ i ≤ j.castSucc, M i = M' i) (hρ : ∀ i < j, ρ i = ρ' i) :
    S.Bad j x M ρ W = S.Bad j x M' ρ' W := by
  have m0 := hM 0 (Fin.zero_le _)
  match j, hM, hρ with
  | 0, _, _ => ext v; simp only [Bad, mem_filter, m0]
  | 1, hM, hρ => ext v; simp only [Bad]; rw [mem_filter, mem_filter]; simp only [true1, m0, hM 1 (by decide), hρ 0 (by decide)]
  | 2, hM, hρ => ext v; simp only [Bad]; rw [mem_filter, mem_filter]; simp only [true2, m0, hM 2 (by decide), hρ 0 (by decide), hρ 1 (by decide)]
theorem lucky (x M ρ W) (v : S.Vis x M ρ) (e : S.Eqs x M ρ W) : ∃ j, ρ j ∈ S.Bad j x M ρ W := by
  obtain ⟨⟨w1, w2, w3⟩, a, b, c⟩ := v
  have t1 : ∀ y, (S.true1 x M ρ W).eval y = ∑ h ∈ S.H2, (S.Ξ x (M 0) W (S.e1 (ρ 0)).2.1).evalEval y h := fun y => by
    rw [true1, eval_finset_sum]
  have t2 : ∀ y, (S.true2 x M ρ W).eval y = (S.Ξ x (M 0) W (S.e1 (ρ 0)).2.1).evalEval (S.e2 (ρ 1)).2.1 y := fun y =>
    map_evalRingHom_eval _ _ _
  by_cases p : S.s2 (M 2) - S.true2 x M ρ W = 0; swap
  · exact ⟨2, mem_filter.2 ⟨mem_univ _, w3, p, by rw [eval_sub, c, t2, S.hv _ _ _ _ e, sub_self]⟩⟩
  by_cases q : S.s1 (M 1) - S.true1 x M ρ W = 0; swap
  · exact ⟨1, mem_filter.2 ⟨mem_univ _, w2, q, by simp only [eval_sub, ← b, t1, sub_eq_zero.1 p, t2, sub_self]⟩⟩
  · exact ⟨0, mem_filter.2 ⟨mem_univ _, w1, by simp only [S.evΨ, ← a, sub_eq_zero.1 q, t1, sub_self]⟩⟩
end Sumcheck

/-- The relation W = 0, batched as Ψ = W·X, over one-point sets. The last message claims W. -/
def zeroCheck (F G : Type) [Field F] (g : G) : Sumcheck F Unit F F (G × F × Unit) G Unit Unit Unit 1 1 1 1 where
  e1 := (Equiv.refl G).prodCongr ((Equiv.funUnique (Fin 1) F).symm.prodCongr (Equiv.refl _))
  e2 := Equiv.refl _
  e3 := Equiv.refl _
  g0 := g
  H1 := {0}
  H2 := {0}
  Wit _ _ W := W = 0
  Ξ _ _ W ρ := C (C (W * ρ 0))
  deg1 _ _ _ _ n := by
    rw [coeff_C]; split_ifs
    · exact degree_C_lt
    · exact WithBot.bot_lt_coe _
  deg2 _ _ _ _ := degree_C_lt
  t _ _ _ := 0
  Ψ _ _ W := MvPolynomial.C W * MvPolynomial.X 0
  degΨ _ _ _ := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  evΨ _ _ _ _ := by simp
  neΨ _ _ _ h := mul_ne_zero (MvPolynomial.C_ne_zero.2 h) (MvPolynomial.X_ne_zero _)
  s1 m := C m
  s2 m := C m
  degs1 _ := degree_C_lt
  degs2 _ := degree_C_lt
  v _ M ρ := M 3 * (ρ 0).2.1
  Eqs _ M _ W := M 3 = W
  hv _ _ _ _ h := by simp [h]
end LatticeFold
