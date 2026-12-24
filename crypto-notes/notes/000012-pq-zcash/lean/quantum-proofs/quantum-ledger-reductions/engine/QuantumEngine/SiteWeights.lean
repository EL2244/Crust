import QuantumEngine.RootMeanBound
/-! τ by site and two families of weights. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical Flags
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) (sg : Seg 𝒜.q) {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
theorem clock_forks_parts {𝒵 : Finset Pt} {q qc Q : ℕ} {ϖ : ℕ → ℕ} (few : L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t) {rb g : ℝ}
    (hR : Wts (qc + rb) g) (hd : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val)
    (hok : ∀ z l, (ok z l).Nonempty) (S : Pt → Finset Val) (sub : ∀ z l, ok z l ⊆ S z) (S8 : ∀ z ∈ 𝒵, QuantumRewinding.dens S z ≤ 1 / 8)
    (p : Pt → Lab → Bas A Pt Val → Prop) (sh : Pt → A → Prop) (hp : ∀ z l b, p z l b → sh z b.1 ∧ b.2 z ∈ ok z l)
    (hshow : ∀ x, ((univ.filter fun z : 𝒵 => sh z x).card : ℝ) ≤ rb)
    (α τβ : Pt → Lab → ℝ) (a : Pt → ℝ) (α0 : ∀ z l, 0 ≤ α z l) (αa : ∀ z l, α z l ≤ a z) (a0 : ∀ z, 0 ≤ a z)
    (hτ : ∀ z l, 0 < τβ z l) {A1 A2 A3 θ τ qh μ : ℝ} (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (n3 : 0 ≤ A3) (θ0 : 0 ≤ θ) (t0 : 0 < τ)
    (h1 : ∀ z ∈ 𝒵, a z * √(QuantumRewinding.dens S z) ≤ A1) (h2 : ∀ z ∈ 𝒵, a z * QuantumRewinding.dens S z ≤ A2)
    (h3 : ∀ x, (∑ z : 𝒵, if sh z x then a z else 0) ≤ A3)
    {k : ℕ} (hk : ∀ j, (univ.filter fun s => sg.v s = j).card ≤ k)
    (hq : ∑ j, ((min q (∑ s ∈ range (sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (hμ : √(2 * qh * A1) + √(qc * A2) + √A3 ≤ μ) :
    ((∀ z ∈ 𝒵, ∀ l, α z l * τβ z l * QuantumRewinding.dens (ok z) l ≤ θ) → ∑ z : 𝒵, ∑ l, α z l *
      (τβ z l * ∑ x, ‖xi L Λ z l (ok z l) (sh z) x‖ ^ 2 / (sg.line d hR).w x) ≤ θ * LamG d (qc + rb) g ^ 2) ∧
    ∑ z : 𝒵, ∑ l, α z l * (4.05 * τ * (sg.n + 1) * ∑ j : Fin (sg.n + 1), ‖chi L Λ z l (ok z l) (min (sg.tj j) 𝒜.q)
        + ((if sg.vm ≤ j then xi L Λ z l (ok z l) (sh z) none else 0)
          + ((if j.1 < sg.n then -(((j : ℝ) + 1) / (sg.n + 1)) else 0 : ℝ) : ℂ) • pj (p z l) (Λ.M z l 𝒜.φ))‖ ^ 2)
      ≤ 4.05 * τ * (sg.n + 1) ^ 2 * μ ^ 2 ∧
    ∑ z : 𝒵, ∑ l, α z l * ((sg.n + 1) * ∑ j, ‖∑ s ∈ univ.filter fun s => sg.v s = j, pZ z.1 (ok z l) (Λ.rest L z l s)‖ ^ 2)
      ≤ (sg.n + 1) * k * (∑ s ∈ range 𝒜.q, c (s + 1) ^ 2) * (2 * μ ^ 2) := by
  have hL := hR.lam d
  have hs := Real.sqrt_pos.2 hR.R0
  have W0 : (0 : ℝ) < sg.n + 1 := by positivity
  have q0 : 0 ≤ qh := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have ms := fun t (ht : t ≤ 𝒜.q) => mass L few hw S a a0 n1 n2 h1 h2 ht
  have wsh : ∑ z : 𝒵, a z * ‖pj (fun b : Bas A Pt Val => sh z b.1) 𝒜.φ‖ ^ 2 ≤ A3 := by
    rw [← mul_one A3, ← 𝒜.φ_norm, reg_norm, mul_sum]
    simp only [pj_norm, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun b _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h3 b.1) (sq_nonneg _))
    rw [sum_mul]; exact sum_congr rfl fun z _ => by split_ifs <;> simp
  have lsum : ∀ (f : 𝒵 → Lab → ℝ) (g : 𝒵 → ℝ), (∀ z l, 0 ≤ f z l) → (∀ z, ∑ l, f z l ≤ g z) →
      ∑ z : 𝒵, ∑ l, α z l * f z l ≤ ∑ z : 𝒵, a z * g z := fun f g f0 h => sum_le_sum fun z _ =>
    (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (αa _ _) (f0 _ _)).trans
      ((mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (h z) (a0 _)))
  refine ⟨fun hθ => ?_, ?_, ?_⟩
  · refine (sum_le_sum (g := fun z : 𝒵 => θ * ∑ x, ‖mV L z (sh z) x‖ ^ 2 / (sg.line d hR).w x) fun z _ => ?_).trans ?_
    · simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      simp only [← mul_div_assoc, ← sum_div]
      refine div_le_div_of_nonneg_right (le_trans (sum_le_sum fun l _ => ?_) ((mul_sum _ _ _).ge.trans
        (mul_le_mul_of_nonneg_left (Mt_sum Λ z (mS x) _) θ0))) ((sg.line d hR).pos x).le
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ZQ_le _ _ _ _) (mul_nonneg (α0 _ _) (hτ _ _).le)).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hθ z z.2 l) (sq_nonneg _)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ θ0
    have k1 := Fi_tot L few le_rfl
    have k2 : ∑ z : 𝒵, ∑ s ∈ range 𝒜.q, ‖Yt L z s‖ ^ 2 ≤ q :=
      (Y_tot L few hw le_rfl).trans (Nat.cast_le.2 (min_le_left _ _))
    have k3 : ∑ z : 𝒵, ‖pNo L z 𝒜.q (pj (fun b : Bas A Pt Val => sh z b.1) 𝒜.φ)‖ ^ 2 ≤ rb :=
      (sum_le_sum fun z _ => (No_proj L _ _).le _).trans (by
        simpa [𝒜.φ_norm] using pj_count (fun (z : 𝒵) (b : Bas A Pt Val) => sh z b.1) (fun b => hshow b.1) 𝒜.φ)
    simp only [Finset.sum_range] at k1 k2
    have k4 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add k1 k3) hs.le) hL.le
    have k5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hR.g0).2 (k2.trans (hd.trans_eq (show d * g ^ 2 = d * g * g by ring)))) hL.le
    rw [div_mul_eq_mul_div] at k5
    rw [Real.div_sqrt, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div] at k4
    simp only [Mx_sum, Seg.line, mV, Option.elim, norm_neg, div_div_eq_mul_div, sum_add_distrib, ← sum_div, ← sum_mul]
    have : LamG d (qc + rb) g ^ 2 = (2 * d * g + √(qc + rb)) * LamG d (qc + rb) g := sq _
    linarith
  · have t := wtri (fun i : Fin (sg.n + 1) × 𝒵 × Lab => α i.2.1 i.2.2) (fun _ => α0 _ _)
      (fun i => chi L Λ i.2.1 i.2.2 (ok i.2.1 i.2.2) (min (sg.tj i.1) 𝒜.q)) _
      (a := √(sg.n + 1) * (√(2 * qh * A1) + √(qc * A2))) (by positivity) (by positivity) (by
        rw [mul_pow, Real.sq_sqrt W0.le, Fintype.sum_prod_type]
        refine le_trans (sum_le_sum fun j _ => ?_) ((root_mean (fun j => 2 * ((min q (∑ s ∈ range (min (sg.tj j) 𝒜.q), ϖ s) : ℕ) : ℝ) * A1)
          (fun _ => by positivity) (m := 2 * qh * A1) (by positivity) (Real.sqrt_nonneg (qc * A2)) ?_).trans_eq (by push_cast; rfl))
        · rw [Fintype.sum_prod_type]
          refine (lsum _ _ (fun _ _ => sq_nonneg _) fun z => ?_).trans (ms _ (min_le_right _ _))
          refine le_trans (sum_le_sum fun l _ => (Z_sub _ (sub z l) _).trans_eq ?_) (Mt_sum Λ z (min (sg.tj j) 𝒜.q) _)
          rw [capp (Z_Mt Λ _ _ _ _)]
        · have := mul_le_mul_of_nonneg_right ((sum_le_sum fun j _ => Nat.cast_le.2
            (min_le_min_left q (sum_le_sum_of_subset (range_subset_range.2 (min_le_left (sg.tj j) 𝒜.q))))).trans hq) n1
          rw [← sum_mul, ← mul_sum, Nat.cast_succ]; linarith)
      (wtri (fun i : Fin (sg.n + 1) × 𝒵 × Lab => α i.2.1 i.2.2) (fun _ => α0 _ _)
        (fun i => if sg.vm ≤ i.1 then xi L Λ i.2.1 i.2.2 (ok i.2.1 i.2.2) (sh i.2.1) none else 0)
        (fun i => ((if i.1.1 < sg.n then -(((i.1 : ℝ) + 1) / (sg.n + 1)) else 0 : ℝ) : ℂ) • pj (p i.2.1 i.2.2) (Λ.M i.2.1 i.2.2 𝒜.φ))
        (a := √(sg.n + 1) * (0.4 * √A3)) (b := √(sg.n + 1) * (0.6 * √A3)) (by positivity) (by positivity) (by
          rw [mul_pow, mul_pow, Real.sq_sqrt W0.le, Real.sq_sqrt n3, Fintype.sum_prod_type]
          refine (sum_le_card_nsmul _ _ (0.4 ^ 2 * A3) fun j _ => ?_).trans_eq (by simp)
          rw [Fintype.sum_prod_type]
          refine (lsum _ (fun z => 1 / 8 * ‖pj (fun b : Bas A Pt Val => sh z b.1) 𝒜.φ‖ ^ 2) (fun _ _ => sq_nonneg _)
            fun z => ?_).trans (by simp only [mul_left_comm (a _), ← mul_sum]; linarith)
          refine le_trans (sum_le_sum fun l _ => ?_) ((mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left
            ((Mt_sum Λ z 𝒜.q _).trans ((No_proj L z 𝒜.q).le _)) (by norm_num)))
          split_ifs
          · exact ((Z_sub _ (sub z l) _).trans (ZQ_le _ _ _ _)).trans (mul_le_mul_of_nonneg_right (S8 z z.2) (sq_nonneg _))
          · rw [norm_zero, zero_pow two_ne_zero]; positivity) (by
          rw [mul_pow, mul_pow, Real.sq_sqrt W0.le, Real.sq_sqrt n3]
          have u := (lsum (fun z l => ‖pj (p z l) (Λ.M z l 𝒜.φ)‖ ^ 2) _ (fun _ _ => sq_nonneg _) fun z =>
            le_trans (sum_le_sum fun l _ => ((pj_proj _).le_of (pj_proj fun b : Bas A Pt Val => sh z b.1)
              (pj_mul_of' fun b k => (hp z l b k).1) _).trans_eq (by rw [capp (Y := Λ.M z l) (pj_comm _ _)]))
              ((Λ.M_orth z).sum_le univ _)).trans wsh
          simp only [Fintype.sum_prod_type, nsmul, mul_left_comm (α _ _), ← mul_sum, ← sum_mul]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false, neg_sq, zero_pow two_ne_zero,
            add_zero]
          refine (mul_le_mul (sq_gauss sg.n).1 u (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            mul_nonneg (α0 _ _) (sq_nonneg _)) (by positivity)).trans ?_
          nlinarith [mul_nonneg W0.le n3]))
    rw [← mul_add, ← mul_add, mul_pow, Real.sq_sqrt W0.le, Fintype.sum_prod_type_right, Fintype.sum_prod_type] at t
    have t2 := t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show _ ≤ μ by linarith) 2) W0.le)
    simp only [mul_left_comm (α _ _), ← mul_sum] at t2 ⊢
    exact (mul_le_mul_of_nonneg_left t2 (by positivity)).trans_eq (by ring)
  · have one : ∀ s : Fin 𝒜.q, ∑ z : 𝒵, ∑ l, α z l * ‖pZ z.1 (ok z l) (Λ.rest L z l s)‖ ^ 2 ≤ c (s + 1) ^ 2 * (2 * μ ^ 2) :=
      fun s => by
        refine (lsum _ (fun z => c (s + 1) ^ 2 * ‖pZ z.1 (S z) (asked L z (s + 1))‖ ^ 2) (fun _ _ => sq_nonneg _)
          fun z => ?_).trans ?_
        · refine (sum_le_sum fun l _ => Z_sub _ (sub z l) _).trans ?_
          simp only [Labels.rest, map_sub, capp (Z_Mt Λ _ _ _ _)]
          simp only [Labels.Mt, At_step s.2]
          exact (Λ.step s s.2 z).jump (uA 𝒜 _) (𝒜.uniU _) (𝒜.uniO _) (Λ.query s s.2 z) _
        · simp only [mul_left_comm (a _), ← mul_sum]
          refine mul_le_mul_of_nonneg_left ((ms _ s.2).trans ?_) (sq_nonneg _)
          have u : √(2 * ((min q (∑ i ∈ range (s + 1), ϖ i) : ℕ) : ℝ) * A1) ^ 2 ≤ 2 * √(2 * qh * A1) ^ 2 := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (min_le_left q (∑ i ∈ range (s + 1), ϖ i))).trans hq2) n1]
          have u2 : √(2 * ((min q (∑ i ∈ range (s + 1), ϖ i) : ℕ) : ℝ) * A1) ≤ 2 * √(2 * qh * A1) :=
            (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg √(2 * qh * A1)]) (by positivity)).2
          have u3 := pow_le_pow_left₀ (by positivity) (show √(2 * qh * A1) + √(qc * A2) ≤ μ by linarith [Real.sqrt_nonneg A3]) 2
          nlinarith [mul_le_mul_of_nonneg_right u2 (Real.sqrt_nonneg (qc * A2)), sq_nonneg √(qc * A2)]
    refine (sum_le_sum fun (z : 𝒵) _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => norm_grp _ _ (hk j)) W0.le) (α0 z l)).trans ?_
    simp only [← mul_sum, sum_fiberwise, mul_left_comm (α _ _)]
    rw [mul_assoc, mul_assoc, Finset.sum_range, sum_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (sum_le_sum fun s _ => one s))
      (Nat.cast_nonneg _)) W0.le
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin 𝒜.q)))]
    exact sum_congr rfl fun z _ => sum_comm

/-- μ ≥ μ(π) for the weights π. -/
def Mu (𝒵 : Finset Pt) (S : Pt → Finset Val) (sh : Pt → A → Prop) (qh qc : ℝ) (π : Pt → Lab → ℝ) (μ : ℝ) : Prop :=
  ∃ (a : Pt → ℝ) (A1 A2 A3 : ℝ), (∀ z l, π z l ≤ a z) ∧ (∀ z, 0 ≤ a z) ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ A3 ∧
    (∀ z ∈ 𝒵, a z * √(QuantumRewinding.dens S z) ≤ A1) ∧ (∀ z ∈ 𝒵, a z * QuantumRewinding.dens S z ≤ A2) ∧
    (∀ x, (∑ z : 𝒵, if sh z x then a z else 0) ≤ A3) ∧ √(2 * qh * A1) + √(qc * A2) + √A3 ≤ μ
theorem clock_forks_sites {𝒵 : Finset Pt} {q qc Q : ℕ} {ϖ : ℕ → ℕ} (few : L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t)
    {rb g : ℝ} (hR : Wts (qc + rb) g) (hd : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (S : Pt → Finset Val) (sub : ∀ z l, ok z l ⊆ S z) (S8 : ∀ z ∈ 𝒵, QuantumRewinding.dens S z ≤ 1 / 8)
    (p : Pt → Lab → Bas A Pt Val → Prop) (sh : Pt → A → Prop) (hp : ∀ z l b, p z l b → sh z b.1 ∧ b.2 z ∈ ok z l)
    (hshow : ∀ x, ((univ.filter fun z : 𝒵 => sh z x).card : ℝ) ≤ rb) (α τ τβ : Pt → Lab → ℝ) (α0 : ∀ z l, 0 ≤ α z l)
    (t0 : ∀ z l, 0 < τ z l) (hτ : ∀ z l, 0 < τβ z l) {θ qh ν μ μ' : ℝ} (θ0 : 0 ≤ θ) (ν0 : 0 < ν)
    (hθ : ∀ z ∈ 𝒵, ∀ l, α z l * τβ z l * QuantumRewinding.dens (ok z) l ≤ θ) {k : ℕ}
    (hk : ∀ j, (univ.filter fun s => sg.v s = j).card ≤ k)
    (hq : ∑ j, ((min q (∑ s ∈ range (sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (m : Mu 𝒵 S sh qh qc α μ) (m' : Mu 𝒵 S sh qh qc (fun z l => α z l * τ z l * ν) μ') :
    ∑ z : 𝒵, ∑ l, α z l * ev (cfilt L sg hR (p z l) z (ok z l) (τ z l) (τβ z l)) (Λ.M z l 𝒜.φ)
      ≤ θ * (2 * d * g + √(qc + rb)) ^ 2 + 4.05 * (sg.n + 1) ^ 2 * μ' ^ 2 / ν
        + (sg.n + 1) * k * (∑ s ∈ range 𝒜.q, c (s + 1) ^ 2) * (2 * μ ^ 2) := by
  obtain ⟨a, A1, A2, A3, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := m
  obtain ⟨a', A1', A2', A3', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := m'
  have x := clock_forks_parts L sg Λ few hw hR hd ok hok S sub S8 p sh hp hshow α τβ a α0 b1 b2 hτ b3 b4 b5 θ0 one_pos b6 b7 b8 hk hq hq2 b9
  have y := (clock_forks_parts L sg Λ few hw hR hd ok hok S sub S8 p sh hp hshow _ τβ a'
    (fun z l => mul_nonneg (mul_nonneg (α0 z l) (t0 z l).le) ν0.le) c1 c2 hτ c3 c4 c5 θ0 (inv_pos.2 ν0) c6 c7 c8 hk hq hq2 c9).2.1
  refine (sum_le_sum fun (z : 𝒵) _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (csite L sg hR Λ z (few.use z z.2) l (hok z l) (p z l) (sh z) (hp z l) (t0 z l) (hτ z l)) (α0 z l)).trans ?_
  simp only [mul_add (α _ _), sum_add_distrib]
  refine add_le_add (add_le_add (x.1 hθ) (le_of_eq_of_le (sum_congr rfl fun z _ => sum_congr rfl fun l _ => ?_)
    (y.trans_eq (by ring)))) x.2.2
  have e : ∀ u v w s : ℝ, u * (4.05 * v * w * s) = u * v * ν * (4.05 * ν⁻¹ * w * s) := fun u v w s => by field_simp
  exact e _ _ _ _

end QueryEngine.LayerBudget
