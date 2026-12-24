import AllLive.Proof.Join.Core
/-! # All steps, joined for a classical adversary -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Real
open Finset hiding image

/-- The steps from the game to the box. -/
structure OuterSteps : Prop where
  (bytes : HidesBytes) (loads : Loads) (fakes : Fakes) (seeds : HidesSeeds) (blinds : Blinds) (starts : Starts)
  (keys : HidesKeys) (names : Names) (tokens : HidesTokens) (draws : Draws) (seals : Seals) (redraws : Redraws) (parts : Parts)
  (factors : Factors) (onces : Onces) (exacts : Exacts) (flats : Flats) (boxes : Boxes) (relays : Relays)
  (fewBad : FewBad) (samples : Samples) (masks : Masks)

theorem hidden_le {G : Setting} {Γ Γ' : Play G} {A : Adversary G} {q M b : ℕ} {n t : ℝ} (h : Hidden Γ Γ' A (.counted q) M b n)
    (hn : 0 < n) (ht : (q : ℝ) + mine G M + b / 2 ≤ t) : Γ.chance A ≤ Γ'.chance A + b * t / n := by
  have := near_le h (add_nonneg (chance_nonneg _ _) (by simp only [Gains.counted]; positivity))
  refine this.trans (add_le_add_right ?_ _)
  simp only [Gains.counted]
  calc _ = b * (q + mine G M + b / 2) / n := by push_cast; field_simp
    _ ≤ _ := by gcongr
theorem pi_le_one (r : Row) (h : 0 < r.N) : r.π ≤ 1 :=
  have : Nonempty r.Party := ⟨⟨0, h⟩⟩
  ciInf_le_of_le (Set.finite_range _).bddBelow ⟨0, h⟩ (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)))
theorem room {G : Setting} {q M Qh : ℕ} (c : G.qc ≤ M) (h : q + G.r.work * (M + 2) ≤ Qh) :
    q + mine G M + G.qc + G.r.N ^ 2 + 16 * G.r.N + 8 ≤ Qh := by
  have : G.r.work = effort G.r + (G.r.N ^ 2 + 30 * G.r.N + 700) := by unfold Row.work effort; ring
  rw [this] at h; unfold mine; nlinarith [Nat.zero_le (G.r.N ^ 2 * M), Nat.zero_le (G.r.N * M)]

theorem term_search {q m g Q n : ℝ} (q0 : 0 ≤ q) (m0 : 0 ≤ m) (g0 : 0 ≤ g) (h : q + m ≤ Q) (hn : 0 < n) :
    g * max 0 ((((1 : ℕ) : ℝ) * q + m) * (1 / n)) ≤ g * Q / n := by
  rw [max_eq_right (by positivity)]
  calc _ = g * (q + m) / n := by push_cast; ring
    _ ≤ _ := by gcongr
theorem term_seal {q m c Q : ℝ} (c0 : 0 ≤ c) (h : q + m + c / 2 ≤ Q) :
    (((1 : ℕ) : ℝ) * q + m) * (c / 2 ^ 384) + c ^ 2 / 2 ^ 385 ≤ c * Q / 2 ^ 384 := by
  have n0 : (0 : ℝ) < 2 ^ 384 := by positivity
  rw [pow_succ 2 384]; generalize (2 : ℝ) ^ 384 = n at n0
  calc _ = c * (q + m + c / 2) / n := by push_cast; field_simp
    _ ≤ _ := by gcongr
theorem term_collide {q m Q : ℝ} (q0 : 0 ≤ q) (m0 : 0 ≤ m) (h : q + m ≤ Q) :
    (((1 : ℕ) : ℝ) * q + m) * (((1 : ℕ) : ℝ) * q + m - 1) / 2 * (1 / 2 ^ 512) ≤ Q ^ 2 / 2 ^ 513 := by
  have n0 : (0 : ℝ) < 2 ^ 512 := by positivity
  rw [pow_succ 2 512]; generalize (2 : ℝ) ^ 512 = n at n0
  have : (((1 : ℕ) : ℝ) * q + m) * (((1 : ℕ) : ℝ) * q + m - 1) / 2 ≤ Q ^ 2 / 2 := by push_cast; nlinarith
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)
theorem term_long {c Q n : ℝ} {N : ℕ} (Q0 : 0 ≤ Q) (N2 : (2 : ℝ) ≤ N) (hn : 0 < n) :
    ((1 : ℕ) : ℝ) * Q / n + ((32 * N : ℕ) : ℝ) * Q / n + c * Q / n ≤ (c + 33 * N) * Q / n := by
  rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ hn.le
  push_cast; nlinarith

set_option maxHeartbeats 800000 in
/-- The steps from the game to the last session game, given a bound `core` on that game. -/
theorem join_gen (h : OuterSteps) {G : Setting} {S : Finset G.Party} {A : Adversary G} {q M Qh : ℕ} (ok : G.r.Ok) (few : #G.C < G.r.T)
    (card : #S = G.r.h) (π0 : 0 < G.r.π) (cnt : Counted A q M) (qc : G.qc ≤ M) (hQ : q + G.r.work * (M + 2) ≤ Qh) {core : ℝ}
    (hc : (stored (startOnce S true) true flat true).chance A ≤ core) :
    (game G).chance A ≤ ε₀ G A Qh + (εA + ε₁ G Qh + exp (Λs G) * core ^ (1 - 1 / 2 ^ 14 : ℝ)) / G.r.π ^ G.r.h := by
  have v : (Gains.counted q).Bounds isOra A := (meets _ _ _ _ _).1 A q cnt.1
  have s := cnt.2
  have rm := room qc hQ
  have rm' : (q : ℝ) + mine G M + G.qc + G.r.N ^ 2 + 16 * G.r.N + 8 ≤ Qh := by exact_mod_cast rm
  have g1 : (honest G : ℝ) ≤ G.r.N := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  have N2 : (2 : ℝ) ≤ G.r.N := by have := ok.size; exact_mod_cast (by omega : 2 ≤ G.r.N)
  have ⟨q0, m0, c0, g0⟩ : (0 : ℝ) ≤ q ∧ (0 : ℝ) ≤ mine G M ∧ (0 : ℝ) ≤ G.qc ∧ (0 : ℝ) ≤ honest G := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have half : ((honest G * (honest G + 1) / 2 : ℕ) : ℝ) = honest G * (honest G + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self _).two_dvd (by norm_num)]; push_cast; rfl
  set σ := startDealt G.r
  have a1 := hidden_le (t := Qh) (h.bytes G A ok few _ M v s) (by positivity) (by push_cast; nlinarith)
  have a2 := h.loads G A ok few _ M v s
  have a3 := h.fakes G A ok few
  have a4 := hidden_le (t := Qh) (h.seeds G A ok few _ M v s) (by positivity) (by push_cast; nlinarith)
  have a5 := hidden_le (t := Qh) (h.blinds G A ok few _ M v s) (by positivity) (by nlinarith)
  have a6 := h.starts G A ok few
  have a7 := hidden_le (t := Qh) (h.keys G A ok few _ M v s σ) (by positivity) (by rw [half]; nlinarith)
  have a8 := h.names G A ok few σ
  have a9 := hidden_le (t := Qh) (h.tokens G A ok few _ M v s σ) (by positivity) (by nlinarith)
  have a10 := h.draws G A ok few σ
  obtain ⟨p, -, a11, a12⟩ := h.seals G A ok few _ M v s σ
  replace a12 := near_le a12 (add_nonneg (chance_nonneg _ _) (by simp only [Gains.counted]; positivity))
  have a13 := h.redraws G A ok few σ
  have a14 := h.parts G A ok few _ M v s σ
  have a15 := h.factors G A ok few _ M v s σ
  have a16 := h.onces h.fewBad G A ok few S false (redrawn true false) true π0
  have a17 := h.exacts h.samples h.masks G A ok few (startOnce S true)
  have a18 := h.flats G A ok few (startOnce S true)
  dsimp only at a6 a10 a13 a18
  rw [half] at a7
  simp only [Gains.counted] at a2 a12 a14 a15
  -- the inner part
  have b1 := Real.rpow_le_rpow (chance_nonneg _ _) (a18.trans hc) (z := 1 - 1 / 2 ^ 14) (by norm_num)
  have b2 := a17.trans (mul_le_mul_of_nonneg_left b1 (exp_pos _).le)
  have P0 : 0 < G.r.π ^ G.r.h := pow_pos π0 _
  have P1 : G.r.π ^ G.r.h ≤ 1 := pow_le_one₀ π0.le (pi_le_one _ (by have := ok.size; omega))
  have e1 : 0 ≤ ε₁ G Qh := by unfold ε₁; positivity
  have b3 : (stored σ false (redrawn true false) true).chance A + ε₁ G Qh ≤
      (εA + ε₁ G Qh + exp (Λs G) * core ^ (1 - 1 / 2 ^ 14 : ℝ)) / G.r.π ^ G.r.h := by
    rw [card] at a16
    have : ε₁ G Qh ≤ ε₁ G Qh / G.r.π ^ G.r.h := le_div_self e1 P0 P1
    refine (add_le_add a16 this).trans ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ P0.le
    have : (0 : ℝ) ≤ 1 / 2 ^ 540 := by positivity
    unfold εA; linarith
  -- the terms
  have Q1 : (q : ℝ) + mine G M ≤ Qh := by nlinarith
  have c1 := term_search q0 m0 g0 Q1 (n := 2 ^ 256) (by positivity)
  have c2 : _ ≤ ε₁ G Qh := term_seal (Q := Qh) (q := q) (m := mine G M) c0 (by nlinarith)
  have c4 := term_collide q0 m0 Q1
  have c5 := c4
  rw [← div_eq_mul_one_div _ (2 ^ 512 : ℝ), show (2 : ℝ) ^ 512 = ((2 ^ 512 : ℕ) : ℝ) by rw [Nat.cast_pow, Nat.cast_ofNat]] at c5
  have c6 := term_long (c := G.qc) (n := 2 ^ 512) (Nat.cast_nonneg Qh) N2 (by positivity)
  have c7 : (honest G : ℝ) * Qh / 2 ^ 256 + honest G * (honest G + 1) / 2 * Qh / 2 ^ 256 =
      (honest G ^ 2 + 3 * honest G) / 2 * Qh / 2 ^ 256 := by generalize (2 : ℝ) ^ 256 = n; ring
  have c8 : ∑ j ∈ G.Cᶜ, (advCpa A j + G.κ.fails) = ∑ j ∈ G.Cᶜ, advCpa A j + honest G * G.κ.fails := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have c9 : (0 : ℝ) ≤ Qh ^ 2 / 2 ^ 513 := by positivity
  have c10 : (7 : ℝ) * Qh ^ 2 / 2 ^ 513 = 7 * (Qh ^ 2 / 2 ^ 513) := mul_div_assoc ..
  unfold ε₀
  simp only [honest] at *
  rw [c8, c10, ← c7]
  linarith
theorem join (h : OuterSteps) (h' : BoxSteps) : Claim := fun G S _ F A q M _ ok few dis card hα π0 qs cnt qc hQ =>
  join_gen h ok few card π0 cnt qc hQ ((h.boxes G A ok few _).trans (box_le h' F A ok few dis card hα qs
    (h.relays G A ok few _ M ((meets _ _ _ _ _).1 A q cnt.1) cnt.2) (by have := room qc hQ; omega)))
end AllLive.Proof
