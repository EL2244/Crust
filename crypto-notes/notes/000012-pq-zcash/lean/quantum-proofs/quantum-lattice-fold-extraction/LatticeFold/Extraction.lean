import LatticeFold.LateSteps
import LatticeFold.ShortBound
/-! The extraction theorem: the steps averaged over the keys, and the constants. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

theorem le_sq_add {x a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : ∀ c > 0, x ≤ (1 + c) * a + (1 + 1 / c) * b) :
    x ≤ (√a + √b) ^ 2 := by
  refine le_of_forall_pos_le_add fun e e0 => ?_
  have sa := Real.sqrt_nonneg a
  have sb := Real.sqrt_nonneg b
  have qa := Real.sq_sqrt a0
  have qb := Real.sq_sqrt b0
  set d := e / (√a + √b + 1) with hd
  have d0 : 0 < d := by positivity
  have de : d * (√a + √b + 1) = e := div_mul_cancel₀ _ (by positivity)
  have := h ((√b + d) / (√a + d)) (by positivity)
  have u : (√b + d) / (√a + d) * a ≤ (√b + d) * √a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (mul_nonneg (add_nonneg sb d0.le) sa) d0.le]
  have v : 1 / ((√b + d) / (√a + d)) * b ≤ (√a + d) * √b := by
    rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg sa d0.le) sb) d0.le]
  nlinarith
theorem mean_sum {α ι : Type} [Fintype α] (w : α → ℝ) (s : Finset ι) (f : ι → α → ℝ) :
    mean w (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, mean w (f i) := by
  simp only [mean, mul_sum]; exact sum_comm
theorem le_of_sqrt {x y z φ : ℝ} (φ0 : 0 ≤ φ) (h : √x ≤ √y + φ) (k : y ≤ z) : x ≤ (√z + φ) ^ 2 :=
  (show x ≤ √x ^ 2 by rcases le_total 0 x with a | a; exacts [(Real.sq_sqrt a).ge, a.trans (sq_nonneg _)]).trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans (add_le_add (Real.sqrt_le_sqrt k) le_rfl)) 2)
theorem late_count (r : ℕ) : ∑ j : Fin r, ((univ.filter fun t : Fin (r + 1) => 0 < t ∧ t ≤ j.castSucc).card : ℝ) = r.choose 2 := by
  have : ∀ j : Fin r, (univ.filter fun t : Fin (r + 1) => 0 < t ∧ t ≤ j.castSucc).card = j := fun j => by
    rw [show (univ.filter fun t : Fin (r + 1) => 0 < t ∧ t ≤ j.castSucc) = Ioc 0 j.castSucc by ext; simp, Fin.card_Ioc]; simp
  simp only [this]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K : Type} [Fintype A] [Fintype K]
/-- The computational hypotheses: bounds on the advantages of the reductions, averaged over the keys. -/
structure Hard (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A) (Ah Az CR α φ : ℝ) : Prop where
  fork : ∀ t, gap wK (fun κ => (𝔯 κ).P.valid t) (fun κ => (𝔯 κ).gameFork t) 1 ≤ Ah
  first : gap wK (fun κ => (𝔯 κ).P.valid 0) (fun κ => (𝔯 κ).gameFirst) 1 ≤ Ah
  late : ∀ j t, 0 < t → t ≤ j.castSucc → gap wK (fun κ => (𝔯 κ).P.valid t) (fun κ => (𝔯 κ).gameLate j t) 1 ≤ Ah
  resp : gap wK (fun κ => (𝔯 κ).P.validZ) (fun κ => (𝔯 κ).gameResp) 1 ≤ Az
  coll : mean wK (fun κ => (𝔯 κ).collide) ≤ CR
  stop : √(mean wK fun κ => (𝔯 κ).viewStop viewOf) ≤ √(mean wK (fun κ => (𝔯 κ).viewStop fun _ => ()) + α) + φ
  stale : √(mean wK fun κ => (𝔯 κ).viewStale viewOf) ≤ √(mean wK (fun κ => (𝔯 κ).viewStale fun _ => ()) + α) + φ
/-- Under every key the prover makes q queries, and the amplifications have the thresholds and errors of the lemmas on
freshness tests (τ₀, β₀) and on forks (η b, with τ = η b/a). -/
def Tuned (𝔯 : K → Run 𝕊 μ0 ε A) (q : ℕ) (τ0 β0 ηb : ℝ) : Prop := ∀ κ, (𝔯 κ).𝒜.q = q ∧ (𝔯 κ).τ0 = τ0 ∧ (𝔯 κ).β0 = β0 ∧
  (𝔯 κ).τ1 = (8 * Fintype.card 𝕊.O * (ηb / (4 * (q + 1) * (q + (𝕊.r + 1))))) ^ 2 ∧ (𝔯 κ).β1 = ηb
/-- The bound of the general form, for r = R − 1 earlier rounds, with fresh = aτ₀ + (R − 1)β₀. -/
def bound (r k : ℕ) (ηb fresh Ah Az CR α φ : ℝ) : ℝ :=
  let r0 := 40 * k * ηb + Az + (r + 1) * Ah
  let s0 := (√r0 + √((k - 1 : ℕ) * CR)) ^ 2 + CR
  let γ1 := (√fresh + √(r * s0)) ^ 2 / r + Ah
  (√(2 * s0 + α) + φ) ^ 2 + 16 / 7 * (r * (√(γ1 + α) + φ) ^ 2 + r.choose 2 * Ah)

theorem rise_le {wK : K → ℝ} {X Lb : Type} [Fintype X] {G : K → Type} [∀ κ, NormedAddCommGroup (G κ)]
    [∀ κ, InnerProductSpace ℂ (G κ)] [∀ κ, FiniteDimensional ℂ (G κ)] {V : K → Lb → X → Prop} {g : ∀ κ, Game ℂ (G κ) X Lb} :
    mean wK (fun κ => rise (V κ) (g κ)) ≤ gap wK V g 1 := by
  refine le_trans (le_of_eq ?_) (neg_le_abs _)
  simp only [rise, mean_sub, neg_sub]
theorem Tuned.sane {𝔯 : K → Run 𝕊 μ0 ε A} {q τ0 β0 ηb} (t : Tuned 𝔯 q τ0 β0 ηb) (τp : 0 < τ0) (βp : 0 < β0) (β1 : β0 < 1)
    (ηp : 0 < ηb) (η1 : ηb < 1) (κ) : (𝔯 κ).Sane := by
  obtain ⟨-, a, b, c, d⟩ := t κ
  have : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨𝕊.o0⟩)
  exact ⟨a ▸ τp, b ▸ βp, b ▸ β1, by rw [c]; positivity, d ▸ ηp, d ▸ η1⟩

/-- The steps under weights that need not sum to 1, from bounds on the loss of a fork and on the freshness tests. -/
theorem weighted_core {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) {𝔯 : K → Run 𝕊 μ0 ε A} {τ0 β0 ηb fr Ah Az CR α φ : ℝ}
    {cF cS : K → ℝ} (r0 : 0 < 𝕊.r) (sane : ∀ κ, (𝔯 κ).Sane) (hτ : ∀ κ, (𝔯 κ).τ0 = τ0) (hβ : ∀ κ, (𝔯 κ).β0 = β0)
    (ηp : 0 ≤ ηb) (frp : 0 ≤ fr)
    (hF : ∀ κ j, ∑ y : 𝕊.Head, ‖((𝔯 κ).diag fun _ b => (𝔯 κ).good b ∧ ((𝔯 κ).out b.1).1 = y) ((𝔯 κ).start 1)
      - (𝔯 κ).fork j y (fun _ _ => True) (((𝔯 κ).diag fun _ b => (𝔯 κ).good b ∧ ((𝔯 κ).out b.1).1 = y) ((𝔯 κ).start 1))‖ ^ 2
      ≤ cF κ) (mF : mean wK cF ≤ 10 * ηb) (hS : ∀ κ, ∑ j, ev ((𝔯 κ).stale j) (𝔯 κ).𝒜.φ ≤ cS κ) (mS : mean wK cS ≤ fr)
    (hε : 16 * kappa τ0 β0 ^ 2 * ∑ j, ε j ≤ 1) (φ0 : 0 ≤ φ) (h : Hard wK 𝔯 Ah Az CR α φ) :
    mean wK (fun κ => (𝔯 κ).fail) ≤ bound 𝕊.r 𝕊.k ηb fr Ah Az CR α φ := by
  have mono : ∀ {f g : K → ℝ}, (∀ x, f x ≤ g x) → mean wK f ≤ mean wK g := fun h =>
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (k0 x)
  have nn : ∀ {f : K → ℝ}, (∀ x, 0 ≤ f x) → 0 ≤ mean wK f := fun h => sum_nonneg fun x _ => mul_nonneg (k0 x) (h x)
  have rp : (0 : ℝ) < 𝕊.r := Nat.cast_pos.2 r0
  have Ah0 : 0 ≤ Ah := (abs_nonneg _).trans h.first
  have Az0 : 0 ≤ Az := (abs_nonneg _).trans h.resp
  have c0 : ∀ κ, 0 ≤ (𝔯 κ).collide := fun κ => sum_nonneg fun _ _ => Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity
  have CR0 : 0 ≤ CR := (nn c0).trans h.coll
  unfold bound
  simp only []
  set ρ0 := 40 * (𝕊.k : ℝ) * ηb + Az + (𝕊.r + 1) * Ah with hρ
  set s0 := (√ρ0 + √((𝕊.k - 1 : ℕ) * CR)) ^ 2 + CR with hs
  set γ1 := (√fr + √(𝕊.r * s0)) ^ 2 / 𝕊.r + Ah with hγ
  have i : mean wK (fun κ => (𝔯 κ).rej0) ≤ ρ0 := by
    refine (mono fun κ => step_i (hF κ)).trans ?_
    · rw [mean_add, mean_add, mean_mul, mean_sum]
      have := mul_le_mul_of_nonneg_left mF (by positivity : (0 : ℝ) ≤ 4 * 𝕊.k)
      have := sum_le_sum fun j (_ : j ∈ univ) => rise_le.trans (h.fork j)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
      linarith [rise_le.trans h.resp]
  have ii : mean wK (fun κ => (𝔯 κ).lossEq) ≤ s0 := by
    rw [hs, ← sub_le_iff_le_add]
    refine le_sq_add (by positivity) (by positivity) fun c cp => ?_
    have := mono fun κ => step_ii (𝔯 := 𝔯 κ) cp
    rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul] at this
    have a := mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ 1 + c)
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.coll (Nat.cast_nonneg (𝕊.k - 1))) (by positivity : 0 ≤ 1 + 1 / c)
    linarith [h.coll]
  have s00 : 0 ≤ s0 := by positivity
  have iii : mean wK (fun κ => (𝔯 κ).viewStop fun _ => ()) ≤ 2 * s0 := by
    refine (mono fun κ => (stop_world0 _).trans_le step_iii_stop).trans ?_
    rw [mean_mul]; linarith
  have iv : mean wK (fun κ => (𝔯 κ).viewStale fun _ => ()) ≤ γ1 := by
    have a : 𝕊.r * mean wK (fun κ => world0 ((𝔯 κ).P.valid 0) (𝔯 κ).gameFirst 1) ≤ (√fr + √(𝕊.r * s0)) ^ 2 := by
      refine le_sq_add (by positivity) (by positivity) fun c cp => ?_
      rw [← mean_mul]
      refine (mono fun κ => (le_div_iff₀' rp).1 (step_iii_from (sane κ) r0 cp (hS κ))).trans ?_
      rw [mean_add, mean_mul, mean_mul, mean_mul]
      gcongr
    have b := rise_le.trans h.first
    simp only [rise, mean_sub] at b
    simp only [stale_world0]
    linarith [(le_div_iff₀' rp).2 a]
  have v1 := le_of_sqrt φ0 h.stop (add_le_add iii le_rfl)
  have v2 := le_of_sqrt φ0 h.stale (add_le_add iv le_rfl)
  have p0 : ∀ κ, 0 ≤ (𝔯 κ).lostW := fun κ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have vi := mono fun κ => step_vi (sane κ) r0
  simp only [hτ, hβ] at vi
  rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul, mean_mul, mean_sum] at vi
  have g : ∑ j : Fin 𝕊.r, mean wK (fun κ => ∑ t : Fin (𝕊.r + 1) with 0 < t ∧ t ≤ j.castSucc,
      rise ((𝔯 κ).P.valid t) ((𝔯 κ).gameLate j t)) ≤ 𝕊.r.choose 2 * Ah := by
    rw [← late_count, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mean_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun t k => rise_le.trans (h.late j t (mem_filter.1 k).2.1 (mem_filter.1 k).2.2)
  simp only [fail_eq]
  rw [mean_add]
  have := mul_le_mul_of_nonneg_right hε (nn p0)
  have := mul_le_mul_of_nonneg_left v2 rp.le
  linarith

theorem general_core {wK : K → ℝ} (l : Law wK) {𝔯 : K → Run 𝕊 μ0 ε A} {q : ℕ} {τ0 β0 ηb Ah Az CR α φ : ℝ} (r0 : 0 < 𝕊.r)
    (τp : 0 < τ0) (βp : 0 < β0) (β1 : β0 < 1) (ηp : 0 < ηb) (η1 : ηb < 1) (t : Tuned 𝔯 q τ0 β0 ηb)
    (hμ : μ0 / Fintype.card 𝕊.O ≤ ηb / (4 * (q + 1) * (q + (𝕊.r + 1)))) (hε : 16 * kappa τ0 β0 ^ 2 * ∑ j, ε j ≤ 1)
    (φ0 : 0 ≤ φ) (h : Hard wK 𝔯 Ah Az CR α φ) :
    mean wK (fun κ => (𝔯 κ).fail) ≤ bound 𝕊.r 𝕊.k ηb (4 * (q + 1) * (q + (𝕊.r + 1)) * τ0 + 𝕊.r * β0) Ah Az CR α φ := by
  have sane := t.sane τp βp β1 ηp η1
  have O0 : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨𝕊.o0⟩)
  have ha : ∀ κ, (𝔯 κ).a = 4 * (q + 1) * (q + (𝕊.r + 1)) := fun κ => by rw [Run.a, (t κ).1]
  refine weighted_core l.w0 r0 sane (fun κ => (t κ).2.1) (fun κ => (t κ).2.2.1) ηp.le (by positivity)
    (fun κ j => (fork_loss (sane κ) (by positivity) (t κ).2.2.2.1 (by rwa [div_le_iff₀' O0] at hμ) j).trans_eq ?_)
    (l.const _).le (fun κ => (stale_sum (sane κ)).trans_eq ?_) (l.const _).le hε φ0 h
  · rw [ha, (t κ).2.2.2.2]; field_simp; ring
  · rw [ha, (t κ).2.1, (t κ).2.2.1]

/-- The constants for four rounds. -/
theorem four_bound {k : ℕ} (hk : k ≤ 11) {b : ℝ} (b0 : 0 < b) :
    bound 3 k (b / (2560 * k)) (b / 128) (b / 2 ^ 12) (b / 2 ^ 10) (b / 2 ^ 15) (b / 2 ^ 9) (√b / 8) ≤ 0.88 * b := by
  have sb := Real.sqrt_nonneg b
  have qb := Real.sq_sqrt b0.le
  have rt : ∀ x c : ℝ, 0 ≤ c → x ≤ c ^ 2 * b → √x ≤ c * √b := fun x c c0 h =>
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, qb]; exact h⟩
  have sq : ∀ x y c : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ c * √b → (x + y) ^ 2 ≤ c ^ 2 * b := fun x y c x0 y0 h =>
    (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by rw [mul_pow, qb])
  unfold bound
  simp only []
  have k1 : 40 * (k : ℝ) * (b / (2560 * k)) ≤ b / 64 := by
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · simp; positivity
    · have : (0 : ℝ) < k := Nat.cast_pos.2 kp
      apply le_of_eq; field_simp; norm_num
  have k2 : ((k - 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (by omega : k - 1 ≤ 10)
  have a1 := rt (40 * (k : ℝ) * (b / (2560 * k)) + b / 2 ^ 10 + ((3 : ℕ) + 1) * (b / 2 ^ 12)) 0.13259 (by norm_num)
    (by push_cast; linarith)
  have a2 := rt (((k - 1 : ℕ) : ℝ) * (b / 2 ^ 15)) 0.01747 (by norm_num) (by nlinarith)
  have a3 := sq _ _ 0.15006 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ((add_le_add a1 a2).trans_eq (by ring))
  generalize (√(40 * (k : ℝ) * (b / (2560 * k)) + b / 2 ^ 10 + ((3 : ℕ) + 1) * (b / 2 ^ 12))
    + √(((k - 1 : ℕ) : ℝ) * (b / 2 ^ 15))) ^ 2 = s at *
  have a4 := rt (2 * (s + b / 2 ^ 15) + b / 2 ^ 9) 0.217 (by norm_num) (by linarith)
  have a5 := sq _ (√b / 8) 0.342 (Real.sqrt_nonneg _) (by positivity) ((add_le_add a4 le_rfl).trans_eq (by ring))
  have a6 := rt (b / 128) 0.0884 (by norm_num) (by linarith)
  have a7 := rt ((3 : ℕ) * (s + b / 2 ^ 15)) 0.2601 (by norm_num) (by push_cast; linarith)
  have a8 := sq _ _ 0.3485 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ((add_le_add a6 a7).trans_eq (by ring))
  generalize (√(b / 128) + √((3 : ℕ) * (s + b / 2 ^ 15))) ^ 2 = g at *
  have a9 := rt (g / (3 : ℕ) + b / 2 ^ 12 + b / 2 ^ 9) 0.2067 (by norm_num) (by push_cast; linarith)
  have a10 := sq _ (√b / 8) 0.3317 (Real.sqrt_nonneg _) (by positivity) ((add_le_add a9 le_rfl).trans_eq (by ring))
  norm_num [Nat.choose] at a5 a10 ⊢
  linarith
end LatticeFold
