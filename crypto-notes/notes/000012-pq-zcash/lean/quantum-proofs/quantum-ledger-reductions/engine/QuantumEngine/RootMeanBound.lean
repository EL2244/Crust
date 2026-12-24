import QuantumEngine.MarkWeights
/-! The theorem clock_forks_core. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem root_mean {n : ℕ} (x : Fin n → ℝ) (x0 : ∀ j, 0 ≤ x j) {m y : ℝ} (m0 : 0 ≤ m) (y0 : 0 ≤ y) (h : ∑ j, x j ≤ n * m) :
    ∑ j, (√(x j) + y) ^ 2 ≤ n * (√m + y) ^ 2 := by
  have a := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun j => √(x j))
  simp only [Real.sq_sqrt (x0 _), card_univ, Fintype.card_fin] at a
  have b : ∑ j, √(x j) ≤ n * √m := abs_le_of_sq_le_sq' (by
    rw [mul_pow, Real.sq_sqrt m0]; nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) |>.2
  simp only [add_sq, Real.sq_sqrt (x0 _), Real.sq_sqrt m0, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right b y0]
theorem norm_grp {ι : Type} (s : Finset ι) (x : ι → E) {k : ℕ} (h : s.card ≤ k) : ‖∑ i ∈ s, x i‖ ^ 2 ≤ k * ∑ i ∈ s, ‖x i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)))

open Classical Flags
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) (sg : Seg 𝒜.q) {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
theorem Z_Mt (z : Pt) (S : Finset Val) (t : ℕ) (l : Lab) : Commute (pZ z S) (Λ.Mt z t l) :=
  fr_comm (uA 𝒜 t) (Z_At z S t) (pj_comm _ _)
theorem Mt_sum (z : Pt) (t : ℕ) (x : Sp A Pt Val) : ∑ l, ‖Λ.Mt z t l x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  (fr_orth (uA 𝒜 t) (Λ.M_orth z)).sum_le univ x
theorem Z_sub (z : Pt) {S S' : Finset Val} (h : S ⊆ S') (x : Sp A Pt Val) : ‖pZ z S x‖ ^ 2 ≤ ‖pZ z S' x‖ ^ 2 :=
  (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun _ k => h k) x
/-- Sites are pairs (z, l), z ∈ 𝒵; W = n + 1; at most k steps belong to a vertex. -/
theorem clock_forks_core {𝒵 : Finset Pt} {q qc Q : ℕ} {ϖ : ℕ → ℕ} (few : L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t) {rb g : ℝ}
    (hR : Wts (qc + rb) g) (hd : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val)
    (hok : ∀ z l, (ok z l).Nonempty) (S : Pt → Finset Val) (sub : ∀ z l, ok z l ⊆ S z) (S8 : ∀ z ∈ 𝒵, QuantumRewinding.dens S z ≤ 1 / 8)
    (p : Pt → Lab → Bas A Pt Val → Prop) (sh : Pt → A → Prop) (hp : ∀ z l b, p z l b → sh z b.1 ∧ b.2 z ∈ ok z l)
    (hshow : ∀ x, ((univ.filter fun z : 𝒵 => sh z x).card : ℝ) ≤ rb)
    (α τβ : Pt → Lab → ℝ) (a : Pt → ℝ) (α0 : ∀ z l, 0 ≤ α z l) (αa : ∀ z l, α z l ≤ a z) (a0 : ∀ z, 0 ≤ a z)
    (hτ : ∀ z l, 0 < τβ z l) {A1 A2 A3 θ τ qh μ : ℝ} (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (n3 : 0 ≤ A3) (θ0 : 0 ≤ θ) (t0 : 0 < τ)
    (h1 : ∀ z ∈ 𝒵, a z * √(QuantumRewinding.dens S z) ≤ A1) (h2 : ∀ z ∈ 𝒵, a z * QuantumRewinding.dens S z ≤ A2)
    (h3 : ∀ x, (∑ z : 𝒵, if sh z x then a z else 0) ≤ A3) (hθ : ∀ z ∈ 𝒵, ∀ l, α z l * τβ z l * QuantumRewinding.dens (ok z) l ≤ θ)
    {k : ℕ} (hk : ∀ j, (univ.filter fun s => sg.v s = j).card ≤ k)
    (hq : ∑ j, ((min q (∑ s ∈ range (sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (hμ : √(2 * qh * A1) + √(qc * A2) + √A3 ≤ μ) :
    ∑ z : 𝒵, ∑ l, α z l * ev (cfilt L sg hR (p z l) z (ok z l) τ (τβ z l)) (Λ.M z l 𝒜.φ)
      ≤ θ * LamG d (qc + rb) g ^ 2 + 4.05 * τ * (sg.n + 1) ^ 2 * μ ^ 2
        + (sg.n + 1) * k * (∑ s ∈ range 𝒜.q, c (s + 1) ^ 2) * (2 * μ ^ 2) := by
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
  refine (sum_le_sum fun (z : 𝒵) _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (csite L sg hR Λ z (few.use z z.2) l (hok z l) (p z l) (sh z) (hp z l) t0 (hτ z l)) (α0 z l)).trans ?_
  simp only [mul_add (α _ _), sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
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

/-- The uniform line: k = 2h, T_A = mk, T = ek, step s + 1 belongs to the vertex j with t_(j−1) ≤ s < t_j = jk + k/2. -/
def useg {Q h m e : ℕ} (h0 : 0 < h) (hQ : Q = m * (2 * h)) (me : m ≤ e) : Seg Q where
  n := e
  v s := ⟨(s + h) / (2 * h), (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    have := s.2; have := Nat.mul_le_mul_right (2 * h) me; rw [add_mul]; omega)⟩
  vm := ⟨m, by omega⟩
  tj j := j * (2 * h) + h
  hv s j := by
    rw [Fin.le_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
theorem useg_card {Q h m e : ℕ} (h0 : 0 < h) (hQ : Q = m * (2 * h)) (me : m ≤ e) (j) :
    (univ.filter fun s => (useg h0 hQ me).v s = j).card ≤ 2 * h := by
  refine le_trans (card_le_card_of_injOn (fun s => (s.1 + h) % (2 * h)) (fun s _ => ?_) fun s hs s' hs' e' => ?_)
    (card_range (2 * h)).le
  · exact mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs hs' e'
    have d : (s.1 + h) / (2 * h) = (s'.1 + h) / (2 * h) := congrArg Fin.val (hs.trans hs'.symm)
    have a := Nat.div_add_mod (s.1 + h) (2 * h)
    have b := Nat.div_add_mod (s'.1 + h) (2 * h)
    rw [d, e'] at a
    exact Fin.ext (by omega)
/-- The mean of min(q, t_j) is at most q̂ = q − q²/2T + k, and q ≤ 2q̂. -/
theorem useg_mean {h e q : ℕ} (h0 : 0 < h) (hq : q ≤ e * (2 * h)) :
    ∑ j : Fin (e + 1), ((min q (j * (2 * h) + h) : ℕ) : ℝ) ≤ (e + 1) * (q - q ^ 2 / (2 * (e * (2 * h))) + 2 * h) ∧
    (q : ℝ) ≤ 2 * (q - q ^ 2 / (2 * (e * (2 * h))) + 2 * h) := by
  have hh : (0 : ℝ) < h := by positivity
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have qe : (q : ℝ) ≤ e * (2 * h) := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos e with rfl | e0
  · obtain rfl : q = 0 := by omega
    simp
  have ee : (1 : ℝ) ≤ e := by exact_mod_cast e0
  have y : (q : ℝ) ^ 2 / (2 * (e * (2 * h))) ≤ q / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [mul_le_mul_of_nonneg_left qe q0]
  refine ⟨?_, by linarith⟩
  set J := q / (2 * h) with hJ
  have J1 : (J : ℝ) * (2 * h) ≤ q := by exact_mod_cast Nat.div_mul_le_self q (2 * h)
  have J2 : (q : ℝ) ≤ J * (2 * h) + 2 * h := by exact_mod_cast (Nat.lt_div_mul_add (a := q) (show 0 < 2 * h by omega)).le
  have J3 : J ≤ e + 1 := (Nat.div_le_of_le_mul (by rwa [mul_comm])).trans (Nat.le_succ e)
  have s : ∀ n : ℕ, ∑ j ∈ range n, ((q : ℝ) - (j * (2 * h) + h)) = n * q - n ^ 2 * h := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have a : ∑ j ∈ range J, ((q : ℝ) - (j * (2 * h) + h)) ≤ ∑ j ∈ range (e + 1), ((q : ℝ) - (min q (j * (2 * h) + h) : ℕ)) :=
    (sum_le_sum fun j _ => sub_le_sub_left (by exact_mod_cast min_le_right _ _) _).trans
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 J3) fun j _ _ => sub_nonneg.2 (by exact_mod_cast min_le_left _ _))
  rw [s, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Finset.sum_range, Nat.cast_succ] at a
  have b : e * ((q : ℝ) ^ 2 / (2 * (e * (2 * h)))) ≤ J * q - J ^ 2 * h + h := by
    rw [show e * ((q : ℝ) ^ 2 / (2 * (e * (2 * h)))) = q ^ 2 / (4 * h) by field_simp; ring, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 2 * h - (q - (J : ℝ) * (2 * h)) by linarith) (show 0 ≤ 2 * h + (q - (J : ℝ) * (2 * h)) by linarith)]
  nlinarith
/-- With width ϖ: q̂ = min(q, q − q²/2ϖT + ϖk). -/
theorem useg_qhat {h e q ϖ : ℕ} (h0 : 0 < h) (w0 : 0 < ϖ) (hq : q ≤ ϖ * (e * (2 * h))) :
    ∑ j : Fin (e + 1), ((min q (ϖ * (j * (2 * h) + h)) : ℕ) : ℝ)
      ≤ (e + 1) * min (q : ℝ) (q - q ^ 2 / (2 * (ϖ * (e * (2 * h)))) + ϖ * (2 * h)) ∧
    (q : ℝ) ≤ 2 * min (q : ℝ) (q - q ^ 2 / (2 * (ϖ * (e * (2 * h)))) + ϖ * (2 * h)) := by
  have a := useg_mean (h := ϖ * h) (e := e) (q := q) (by positivity) (hq.trans_eq (by ring))
  rw [show ((q : ℝ) - q ^ 2 / (2 * (e * (2 * (ϖ * h : ℕ)))) + 2 * (ϖ * h : ℕ))
    = q - q ^ 2 / (2 * (ϖ * (e * (2 * h)))) + ϖ * (2 * h) by push_cast; ring] at a
  simp only [show ∀ j : ℕ, j * (2 * (ϖ * h)) + ϖ * h = ϖ * (j * (2 * h) + h) from fun j => by ring] at a
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ two_pos.le]
  exact ⟨le_min ((sum_le_card_nsmul _ _ (q : ℝ) fun j _ => Nat.cast_le.2 (min_le_left _ _)).trans_eq (by simp)) a.1,
    le_min (by linarith [Nat.cast_nonneg (α := ℝ) q]) a.2⟩
/-- A step is lam layers, of which the first has width ϖ and the others are idle. -/
theorem block_width {lam : ℕ} (l0 : 0 < lam) (ϖ t : ℕ) : (∑ s ∈ range (lam * t), if s % lam = 0 then ϖ else 0) = ϖ * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_eq_single_of_mem 0 (Finset.mem_range.2 l0) fun x hx ne => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hx), if_neg ne]]
    simp [Nat.mul_succ]
theorem block_card {Q h m e lam : ℕ} (l0 : 0 < lam) (h0 : 0 < lam * h) (hQ : Q = m * (2 * (lam * h))) (me : m ≤ e) (j) :
    (univ.filter fun s => (useg h0 hQ me).v s = j ∧ s.1 % lam = 0).card ≤ 2 * h := by
  refine le_trans (card_le_card_of_injOn (fun s => (s.1 / lam + h) % (2 * h)) (fun s _ => ?_) fun s hs s' hs' e' => ?_)
    (card_range (2 * h)).le
  · exact mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by have := Nat.pos_of_mul_pos_left h0; omega)))
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs hs' e'
    have d : (s.1 + lam * h) / (2 * (lam * h)) = (s'.1 + lam * h) / (2 * (lam * h)) := congrArg Fin.val (hs.1.trans hs'.1.symm)
    rw [mul_left_comm, ← Nat.div_div_eq_div_mul _ lam, ← Nat.div_div_eq_div_mul _ lam, Nat.add_mul_div_left _ _ l0,
      Nat.add_mul_div_left _ _ l0] at d
    have a := Nat.div_add_mod (s.1 / lam + h) (2 * h)
    have b := Nat.div_add_mod (s'.1 / lam + h) (2 * h)
    rw [d, e'] at a
    refine Fin.ext ?_
    rw [← Nat.div_add_mod s.1 lam, ← Nat.div_add_mod s'.1 lam, hs.2, hs'.2, show s.1 / lam = s'.1 / lam by omega]

end QueryEngine.LayerBudget
