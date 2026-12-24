import LowerBounds.Rounds.Statement.BalanceSets
import LowerBounds.Rounds.Proof.BalanceCount
/-! # The balance of SampleInBall at the three sets: the proofs

The count is made once, for any map from rows to challenges or failure that is uniform on the challenges. -/
noncomputable section
namespace LowerBounds.Rounds.Sets
open Classical Finset Real Common Fips204 LowerBounds.Oracle
open scoped ENNReal
attribute [local irreducible] challenges
set_option exponentiation.threshold 2100

/-! ## Tails of a count with mean `μ` -/
section Tails
variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [Nonempty S]

/-- A count with mean at most `μ` reaches `t` with chance at most $e^{\mu (s + s^2) - s t}$. -/
theorem above (E : S → Prop) {s μ t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hμ : Fintype.card A * pr E ≤ μ)
    (h : 2000 ≤ s * t - μ * (s + s ^ 2)) : pr (fun G : A → S => t ≤ hits E G) ≤ 1 / 2 ^ 2000 := by
  refine (upper_tail E h0 t).trans ?_
  have e0 : 0 ≤ exp s - 1 := by linarith [add_one_le_exp s]
  have e1 := exp_sub_le (s := s) (by rw [abs_of_nonneg h0]; exact h1)
  have p0 : 0 ≤ pr E := pr_nonneg E
  have c0 : 0 ≤ Fintype.card A * pr E := by positivity
  have step : (Fintype.card A : ℝ) * (pr E * (exp s - 1)) ≤ μ * (s + s ^ 2) := by
    rw [← mul_assoc]; exact mul_le_mul hμ e1 e0 (c0.trans hμ)
  rw [div_le_iff₀ (exp_pos _)]
  calc (1 + pr E * (exp s - 1)) ^ Fintype.card A ≤ exp (μ * (s + s ^ 2)) :=
        (pow_le_exp (by positivity) _).trans (exp_le_exp.2 step)
    _ = exp (-(s * t - μ * (s + s ^ 2))) * exp (s * t) := by rw [← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_neg_le 2000 (by exact_mod_cast h)) (exp_pos _).le

/-- A count with mean at least `μ` stays at `t` or below with chance at most $e^{s t - \mu (s - s^2)}$. -/
theorem below (E : S → Prop) {s μ t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hμ : μ ≤ Fintype.card A * pr E)
    (h : 2000 ≤ μ * (s - s ^ 2) - s * t) : pr (fun G : A → S => (hits E G : ℝ) ≤ t) ≤ 1 / 2 ^ 2000 := by
  refine (lower_tail E h0 t).trans ?_
  have e1 : exp (-s) - 1 ≤ -s + s ^ 2 := by
    have := exp_sub_le (s := -s) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
    linarith [neg_sq s]
  have e2 : -1 ≤ exp (-s) - 1 := by linarith [exp_pos (-s)]
  have p0 : 0 ≤ pr E := pr_nonneg E
  have p1 : pr E ≤ 1 := by linarith [pr_not E, pr_nonneg fun x => ¬ E x]
  have d : 0 ≤ s - s ^ 2 := by nlinarith
  have c0 : 0 ≤ Fintype.card A * pr E := by positivity
  have step : (Fintype.card A : ℝ) * (pr E * (exp (-s) - 1)) ≤ -(μ * (s - s ^ 2)) := by
    rw [← mul_assoc]
    have := mul_le_mul_of_nonneg_left e1 c0
    have := mul_le_mul_of_nonneg_right hμ d
    linarith
  calc (1 + pr E * (exp (-s) - 1)) ^ Fintype.card A * exp (s * t) ≤ exp (-(μ * (s - s ^ 2))) * exp (s * t) :=
        mul_le_mul_of_nonneg_right ((pow_le_exp (by nlinarith) _).trans (exp_le_exp.2 step)) (exp_pos _).le
    _ = exp (-(μ * (s - s ^ 2) - s * t)) := by rw [← exp_add]; ring_nf
    _ ≤ _ := exp_neg_le 2000 (by exact_mod_cast h)

/-- The share of rows that meet an event is their count over the number of rows. -/
theorem pr_rows (E : S → Prop) (G : A → S) : pr (fun a => E (G a)) = hits E G / Fintype.card A := by
  rw [pr_eq, avg, hits_eq]

/-- **The count.** Let a row give each of `B` challenges with one chance, and fail with chance `m`. -/
theorem rows_balanced {C : Type} [Fintype C] [Nonempty A] (f : S → Option C) (c₀ : C) {B m : ℝ}
    (hC : (Fintype.card C : ℝ) = B) (hB : 0 < B) (hB' : B ≤ 2 ^ 258) (hr : 2 ^ 60 * B ≤ Fintype.card A)
    (hm : m * B ≤ 1 / 2 ^ 18) (hm' : m ≤ 1 / 2 ^ 18)
    (hq : ∀ c, pr (fun o => f o = some c) = (1 - m) / B) (hF : pr (fun o => f o = none) = m) :
    1 - 1 / 2 ^ 1000 ≤ pr fun G : A → S => ∀ c, 0.999 / B ≤ pr (fun a => (f (G a)).getD c₀ = c) ∧
      pr (fun a => (f (G a)).getD c₀ = c) ≤ 1.001 / B := by
  have hN : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hm0 : 0 ≤ m := hF ▸ pr_nonneg _
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Fintype.card A / B := ⟨_, rfl⟩
  have hr' : 2 ^ 60 ≤ r := by rw [hrdef, le_div_iff₀ hB]; exact hr
  have hNr : (Fintype.card A : ℝ) = r * B := by rw [hrdef]; field_simp
  let good (G : A → S) : Prop := (∀ c, 0.999 * r < hits (fun o => f o = some c) G ∧
    (hits (fun o => f o = some c) G : ℝ) < 1.0009 * r) ∧ (hits (fun o => f o = none) G : ℝ) < 0.0001 * r
  have bal : ∀ G, good G → ∀ c, 0.999 / B ≤ pr (fun a => (f (G a)).getD c₀ = c) ∧
      pr (fun a => (f (G a)).getD c₀ = c) ≤ 1.001 / B := by
    rintro G ⟨hc, hf⟩ c
    constructor
    · refine le_trans ?_ (pr_mono (E := fun a => f (G a) = some c) fun a h => by rw [h]; rfl)
      rw [pr_rows (fun o => f o = some c) G, div_le_div_iff₀ hB hN, hNr]
      nlinarith [(hc c).1]
    · have sub : ∀ a, (f (G a)).getD c₀ = c → f (G a) = some c ∨ f (G a) = none := fun a h => by
        cases e : f (G a) with
        | none => exact Or.inr rfl
        | some x => rw [e] at h; exact Or.inl (congrArg some h)
      refine ((pr_mono sub).trans (pr_or_le _ _)).trans ?_
      rw [pr_rows (fun o => f o = some c) G, pr_rows (fun o => f o = none) G, ← add_div, div_le_div_iff₀ hN hB, hNr]
      nlinarith [(hc c).2]
  have mean (c : C) : Fintype.card A * pr (fun o => f o = some c) = r * (1 - m) := by rw [hq, hNr]; field_simp
  have tlo (c : C) : pr (fun G : A → S => (hits (fun o => f o = some c) G : ℝ) ≤ 0.999 * r) ≤ 1 / 2 ^ 2000 :=
    below _ (s := 0.0005) (μ := r * (1 - 1 / 2 ^ 18)) (by norm_num) (by norm_num) (by rw [mean]; nlinarith) (by nlinarith)
  have thi (c : C) : pr (fun G : A → S => 1.0009 * r ≤ hits (fun o => f o = some c) G) ≤ 1 / 2 ^ 2000 :=
    above _ (s := 0.00045) (μ := r) (by norm_num) (by norm_num) (by rw [mean]; nlinarith) (by nlinarith)
  have tF : pr (fun G : A → S => 0.0001 * r ≤ hits (fun o => f o = none) G) ≤ 1 / 2 ^ 2000 :=
    above _ (s := 1) (μ := r * (1 / 2 ^ 18)) (by norm_num) (by norm_num) (by rw [hF, hNr]; nlinarith) (by nlinarith)
  have sub : ∀ G, ¬ good G → ((∃ c ∈ univ, (hits (fun o => f o = some c) G : ℝ) ≤ 0.999 * r) ∨
      (∃ c ∈ univ, 1.0009 * r ≤ hits (fun o => f o = some c) G)) ∨ 0.0001 * r ≤ hits (fun o => f o = none) G := by
    intro G h
    simp only [good, not_and_or, not_forall, not_lt] at h
    rcases h with ⟨c, hc | hc⟩ | h
    · exact Or.inl (Or.inl ⟨c, mem_univ _, hc⟩)
    · exact Or.inl (Or.inr ⟨c, mem_univ _, hc⟩)
    · exact Or.inr h
  have union (E : C → (A → S) → Prop) (h : ∀ c, pr (E c) ≤ 1 / 2 ^ 2000) :
      pr (fun G => ∃ c ∈ univ, E c G) ≤ 2 ^ 258 * (1 / 2 ^ 2000) := by
    refine (pr_exists_le univ E).trans ((sum_le_sum fun c _ => h c).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hC]
    exact mul_le_mul_of_nonneg_right hB' (by positivity)
  have bad := (pr_mono sub).trans ((pr_or_le _ _).trans (add_le_add ((pr_or_le _ _).trans
    (add_le_add (union _ tlo) (union _ thi))) tF))
  have sum : (2 : ℝ) ^ 258 * (1 / 2 ^ 2000) + 2 ^ 258 * (1 / 2 ^ 2000) + 1 / 2 ^ 2000 ≤ 1 / 2 ^ 1000 := by norm_num
  have := pr_not good
  calc 1 - 1 / 2 ^ 1000 ≤ pr good := by linarith
    _ ≤ _ := pr_mono bal
end Tails

/-! ## SampleInBall on one row -/
variable {p : Params}

theorem tau_le (hp : Stock p) : p.tau ≤ 64 := by rcases hp with rfl | rfl | rfl <;> decide

/-- What SampleInBall makes of a row of `n` bytes. -/
def ballOf (p : Params) (b : Bound) {n : ℕ} (o : Fin n → Fin 256) : Option R := sampleInBall p (constX (stream o)) b []

theorem sib_withStream {n : ℕ} (X : Xof) (G : Hash p → Fin n → Fin 256) (b : Bound) (y : Hash p) :
    sampleInBall p (withStream p X G) b y.1 = ballOf p b (G y) := by
  have e : (withStream p X G).H y.1 = stream (G y) := by funext i; simp only [withStream, y.2, dif_pos]; rfl
  rw [sib_const, e]; rfl

theorem sib_mem (hp : Stock p) (X : Xof) (b : Bound) (rho : Bytes) {a : R} (h : sampleInBall p X b rho = some a) :
    a.get ∈ challenges p.tau := by
  have e := Count.ball_run (tau_le hp) X b rho
  rw [h, Option.map_some] at e
  exact Count.run_mem ((tau_le hp).trans (by norm_num)) e.symm

theorem chalOf_of (hp : Stock p) {X : Xof} {b : Bound} {c₀ : Chal p} {y : Hash p} {a : R}
    (h : sampleInBall p X b y.1 = some a) : (chalOf p X b c₀ y).1 = a.get := by
  unfold chalOf
  split
  · rename_i c e
    rw [h, Option.some.injEq] at e
    subst e
    rw [dif_pos (sib_mem hp X b y.1 h)]
  · rename_i e; rw [h] at e; cases e

theorem chalOf_none {X : Xof} {b : Bound} {c₀ : Chal p} {y : Hash p} (h : sampleInBall p X b y.1 = none) :
    chalOf p X b c₀ y = c₀ := by
  unfold chalOf
  split
  · rename_i c e; rw [h] at e; cases e
  · rfl

/-- The challenge of a row, if there is one. -/
def rowChal (hp : Stock p) (b : Bound) {n : ℕ} (o : Fin n → Fin 256) : Option (Chal p) :=
  (ballOf p b o).pmap (fun a h => ⟨a.get, h⟩) fun _ h => sib_mem hp _ b [] h

theorem rowChal_none (hp : Stock p) (b : Bound) {n : ℕ} (o : Fin n → Fin 256) :
    rowChal hp b o = none ↔ ballOf p b o = none := Option.pmap_eq_none_iff

theorem rowChal_val (hp : Stock p) (b : Bound) {n : ℕ} (o : Fin n → Fin 256) :
    (rowChal hp b o).map Subtype.val = (ballOf p b o).map Vector.get := by
  rw [rowChal, Option.map_pmap, Option.pmap_eq_map]

theorem rowChal_some (hp : Stock p) (b : Bound) {n : ℕ} (o : Fin n → Fin 256) (c : Chal p) :
    rowChal hp b o = some c ↔ (ballOf p b o).map Vector.get = some c.1 := by
  rw [← rowChal_val hp]
  exact ⟨fun h => by rw [h]; rfl, fun h => Option.map_injective Subtype.val_injective h⟩

theorem chalOf_row (hp : Stock p) {n : ℕ} (X : Xof) (G : Hash p → Fin n → Fin 256) (b : Bound) (c₀ : Chal p) (y : Hash p) :
    chalOf p (withStream p X G) b c₀ y = (rowChal hp b (G y)).getD c₀ := by
  cases e : ballOf p b (G y) with
  | none => rw [(rowChal_none hp b _).2 e, chalOf_none ((sib_withStream X G b y).trans e)]; rfl
  | some a =>
    rw [(rowChal_some hp b _ (chalOf p (withStream p X G) b c₀ y)).2
      (by rw [e, chalOf_of hp ((sib_withStream X G b y).trans e)]; rfl)]
    rfl

/-- The chance that SampleInBall runs out of a uniform row of `n` bytes. -/
def miss (p : Params) (b : Bound) (n : ℕ) : ℝ := (ballOn p b n [] none).toReal

theorem pr_ballOf (b : Bound) (n : ℕ) (a : Option (Fin 256 → ℤ)) :
    pr (fun o : Fin n → Fin 256 => (ballOf p b o).map Vector.get = a) = (ballOn p b n [] a).toReal := by
  rw [ballOn, onBytes, Count.unif_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, pr,
    card_filter]
  rfl

theorem pr_none (b : Bound) (n : ℕ) : pr (fun o : Fin n → Fin 256 => ballOf p b o = none) = miss p b n := by
  rw [miss, ← pr_ballOf]
  congr 1
  funext o
  simp [Option.map_eq_none_iff]

theorem pr_some (hp : Stock p) {b : Bound} {n : ℕ} (h1 : 8 ≤ b.ball) (h2 : b.ball ≤ n) (c : Chal p) :
    pr (fun o : Fin n → Fin 256 => rowChal hp b o = some c) = (1 - miss p b n) / ballSize p.tau := by
  have fair := (Count.ballExact p hp b n [] h1 h2).2.1
  have hc : ballOn p b n [] (some c.1) = (1 - ballOn p b n [] none) / #(challenges p.tau) := (fair c.1).1 c.2
  simp_rw [rowChal_some]
  rw [pr_ballOf, hc, ENNReal.toReal_div, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_natCast, Count.card_challenges]
  rfl

theorem miss_of_rate (hp : Stock p) {b : Bound} {n e : ℕ} (h1 : 8 ≤ b.ball) (h2 : b.ball ≤ n)
    (r : missRate 256 (255 - ·) (b.ball - 8) (256 - p.tau) p.tau ≤ 1 / 2 ^ e) : miss p b n ≤ 1 / 2 ^ e := by
  have : ballOn p b n [] none ≤ 1 / 2 ^ e := (Count.ballExact p hp b n [] h1 h2).1 ▸ r
  have := ENNReal.toReal_mono (by simp) this
  simpa [miss] using this

theorem ball_230_60 : misses 256 (255 - ·) 222 (256 - 60) 60 * 2 ^ 276 ≤ 256 ^ 222 := by
  rw [Count.misses_fast]; decide +kernel

theorem ball_le {τ k : ℕ} (h : ballSize τ ≤ 2 ^ k) : (ballSize τ : ℝ) ≤ 2 ^ k := by exact_mod_cast h
theorem ball39_le : (ballSize 39 : ℝ) ≤ 2 ^ 193 := ball_le (by rw [ball39]; decide +kernel)
theorem ball60_le : (ballSize 60 : ℝ) ≤ 2 ^ 258 := ball_le (by rw [ball60]; decide +kernel)

theorem scaled {m B : ℝ} {e k j : ℕ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 2 ^ e) (hB : B ≤ 2 ^ k) (h : k + j ≤ e) :
    m * B ≤ 1 / 2 ^ j := by
  calc m * B ≤ m * 2 ^ k := mul_le_mul_of_nonneg_left hB hm0
    _ ≤ 1 / 2 ^ e * 2 ^ k := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ 1 / 2 ^ (k + j) * 2 ^ k := by gcongr; norm_num
    _ = 1 / 2 ^ j := by rw [pow_add]; field_simp

theorem miss_le (hp : Stock p) {b : Bound} {n : ℕ} (h1 : cap p ≤ b.ball) (h2 : b.ball ≤ n) :
    miss p b n * ballSize p.tau ≤ 1 / 2 ^ 18 ∧ (256 ≤ b.ball → miss p b n * ballSize p.tau ≤ 1 / 2 ^ 73) := by
  have m0 : 0 ≤ miss p b n := ENNReal.toReal_nonneg
  have low : 221 ≤ b.ball := le_trans (by unfold cap; split_ifs <;> omega) h1
  have h8 : 8 ≤ b.ball := by omega
  rcases id hp with rfl | rfl | rfl
  · have r := miss_of_rate hp h8 h2 (Count.rare.1 b.ball low).1
    exact ⟨scaled m0 r ball39_le (by norm_num), fun _ => scaled m0 r ball39_le (by norm_num)⟩
  · have r := miss_of_rate hp h8 h2 (Count.rare.1 b.ball low).2.1
    exact ⟨scaled m0 r ball49_bounds.2 (by norm_num), fun _ => scaled m0 r ball49_bounds.2 (by norm_num)⟩
  · have h230 : 230 ≤ b.ball := h1
    have r₀ := Count.missRate_le (a := 256) (r := (255 - ·)) (by norm_num) (fun k => by omega) ball_230_60
      (show 222 ≤ b.ball - 8 by omega)
    have r := miss_of_rate hp h8 h2 r₀
    exact ⟨scaled m0 r ball60_le (by norm_num),
      fun h => scaled m0 (miss_of_rate hp h8 h2 (Count.rare.2.1 b.ball h).2.2) ball60_le (by norm_num)⟩

theorem card_hash (p : Params) : (Fintype.card (Hash p) : ℝ) = 256 ^ (p.lambda / 4) := by
  simp [Hash, Str, card_vector]

theorem card_chal (p : Params) : (Fintype.card (Chal p) : ℝ) = ballSize p.tau := by
  rw [Fintype.card_coe, Count.card_challenges]; rfl

/-- The challenges number at least 1 and at most $2^{258}$, and each expects $2^{60}$ hash values or more. -/
theorem sizes (hp : Stock p) : 1 ≤ (ballSize p.tau : ℝ) ∧ (ballSize p.tau : ℝ) ≤ 2 ^ 258 ∧
    (2 : ℝ) ^ 60 * ballSize p.tau ≤ Fintype.card (Hash p) := by
  rw [card_hash]
  have key : 1 ≤ ballSize p.tau ∧ ballSize p.tau ≤ 2 ^ 258 ∧ 2 ^ 60 * ballSize p.tau ≤ 256 ^ (p.lambda / 4) := by
    rcases hp with rfl | rfl | rfl
    · rewrite [show ml44.tau = 39 from rfl, show ml44.lambda / 4 = 32 from rfl, ball39]; decide +kernel
    · rewrite [show ml65.tau = 49 from rfl, show ml65.lambda / 4 = 48 from rfl, ball49]; decide +kernel
    · rewrite [show ml87.tau = 60 from rfl, show ml87.lambda / 4 = 64 from rfl, ball60]; decide +kernel
  exact_mod_cast key

theorem balance_proof : Balance := by
  intro p hp X b n c₀ pk h1 h2
  obtain ⟨B1, B2, B3⟩ := sizes hp
  have : Nonempty (Hash p) := ⟨List.Vector.replicate _ 0⟩
  have h8 : 8 ≤ b.ball := le_trans (by unfold cap; split_ifs <;> omega) h1
  have hm := (miss_le hp h1 h2).1
  have m0 : 0 ≤ miss p b n := ENNReal.toReal_nonneg
  have := rows_balanced (A := Hash p) (fun o : Fin n → Fin 256 => rowChal hp b o) c₀ (card_chal p) (by linarith) B2 B3 hm
    (by nlinarith) (pr_some hp h8 h2) (by simp_rw [rowChal_none]; exact pr_none b n)
  refine this.trans (pr_mono fun G h c => ?_)
  have e : (ballFmt p (withStream p X G) b c₀ pk).chal = fun y => (rowChal hp b (G y)).getD c₀ :=
    funext (chalOf_row hp X G b c₀)
  rw [e]
  exact h c

theorem runs_out_proof : RunsOut := by
  intro p hp X b n y h1 h2
  simp_rw [sib_withStream]
  rw [pr_row (fun o => ballOf p b o = none) y, pr_none]
  exact miss_le hp h1 h2

/-! ## The ties -/

theorem stock_none (X : Xof) (b : Bound) (pk rest : Bytes) : (stock p X b pk).commit none rest = none := by
  unfold stock
  simp only [Option.bind_eq_bind, Option.pure_def]
  split_ifs <;> simp

theorem commit_eq (hp : Stock p) {X : Xof} {b : Bound} {c₀ : Chal p} {pk : Bytes} {y : Hash p} {a : R}
    (h : sampleInBall p X b y.1 = some a) (z : Bytes) :
    (ballFmt p X b c₀ pk).commit ((ballFmt p X b c₀ pk).chal y) z =
      (stockFin p X b pk).commit ((stockFin p X b pk).chal y) z := by
  have e : Vector.ofFn (chalOf p X b c₀ y).1 = a := by
    rw [chalOf_of hp h]; exact Vector.ext fun i hi => by simp [Vector.get]
  simp only [ballFmt, stockFin, e, h]

theorem ties_proof : Ties := by
  intro p hp X b c₀ pk rest H mu ct
  have hne : p.lambda / 4 ≠ 64 + w1Len p := by rcases hp with rfl | rfl | rfl <;> decide
  have iff := has_finite_format_proof p X b pk rest H mu ct hne
  constructor
  · intro h
    obtain ⟨w, z, ho, hc⟩ := iff.1 h
    refine ⟨w, z, ho, ?_⟩
    cases e : sampleInBall p X b (H mu w).1 with
    | none => simp only [stockFin, e, stock_none, Option.bind_none] at hc; cases hc
    | some a => rw [commit_eq hp e]; exact hc
  · rintro ⟨w, z, ho, hc⟩ hs
    have hct : ct = H mu w := (Prod.mk.inj (Option.some.inj ho)).1
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (hct ▸ hs)
    exact iff.2 ⟨w, z, ho, (commit_eq hp e z).symm.trans hc⟩

theorem lands_proof : Lands := by
  intro p hp X b c₀ pk R o w
  constructor
  · rintro ⟨z, ho, hc⟩
    refine ⟨z, ho, ?_⟩
    cases e : sampleInBall p X b (R w).1 with
    | none => simp only [stockFin, e, stock_none, Option.bind_none] at hc; cases hc
    | some a => rw [commit_eq hp e]; exact hc
  · rintro ⟨z, ho, hc⟩ hs
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 hs
    exact ⟨z, ho, (commit_eq hp e z).symm.trans hc⟩

end LowerBounds.Rounds.Sets
