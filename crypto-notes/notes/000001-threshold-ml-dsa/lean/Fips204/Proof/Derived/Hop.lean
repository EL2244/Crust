import Fips204.Proof.Derived.StepName
import Common.OracleGames.Proof.Chains
/-! # From Game 0 to Game 1

The three steps join in root form, for each forger whose gains from calls of H are bounded. So one proof gives the bound for
programs with counted calls and for quantum adversaries. It holds for the chance to win and for the chance to lose. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function
open scoped ENNReal
set_option exponentiation.threshold 512
variable (strong full : Bool) (G : Bytes → ℕ → Fin 256) {b : Bound} {B : RealForger} {N : ℕ}

/-- The term outside the root, for N requests. -/
def hopX (v : Gains) (N : ℕ) : ℝ := v.hideX 1 (N + 2) (1 / 2 ^ 256) + v.hideX 1 (N + 2) ((N + 1) / 2 ^ 512)
/-- The term inside the root: the seed and K, a repeated rnd, two equal names, and the names. -/
def hopE (v : Gains) (N : ℕ) : ℝ := v.hideE 1 (N + 2) (1 / 2 ^ 256) + (N ^ 2 / 2 ^ 256 + (N + 1) * N / 2 ^ 512) +
  v.hideE 1 (N + 2) ((N + 1) / 2 ^ 512)

theorem near_odd (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) {v : Gains} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) (hb : b.tries ≤ 13107)
    (h0 : ∀ μ, 0 ≤ μ → 0 ≤ v.hideX 1 (N + 2) μ ∧ 0 ≤ v.hideE 1 (N + 2) μ) (φ : Bool → Bool) :
    Near (odd φ (fun _ => unif Long) (plainGame N strong full G b call B)).toReal
      (odd φ (fun _ => unif Long) (plainGame N strong full G b (fun _ => sample (unif Long)) B)).toReal (hopX v N) (hopE v N) := by
  obtain ⟨x, hx, h2, h3⟩ := stepName strong full G b φ hv hB hb
  have h1 := (stepRnd (N := N) strong full G b B φ).trans (add_le_add_left h2 _)
  have e : ((N + 1) * N : ℕ) * ENNReal.ofReal (1 / 2 ^ 512) + N * (N / 2 ^ 256 : ℝ≥0∞) =
      .ofReal (N ^ 2 / 2 ^ 256 + (N + 1) * N / 2 ^ 512) := by
    rw [← ENNReal.ofReal_toReal (a := _ + _) (by finiteness)]
    congr 1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast; ring
  rw [add_assoc, e] at h1
  have h1 := toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top hx) ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have a := h0 (1 / 2 ^ 256) (by positivity)
  have c := h0 ((N + 1) / 2 ^ 512) (by positivity)
  exact chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg c.2) (add_nonneg a.2 (by positivity)) c.1
    (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl (stepKey strong full G b φ hv hB)) h3
theorem win_eq (p : Prog Bytes (fun _ => Long) Bool) : win p = (odd id (fun _ => unif Long) p).toReal :=
  congrArg ENNReal.toReal (mean_ind_eq _ true).symm
theorem lose_eq (p : Prog Bytes (fun _ => Long) Bool) : 1 - win p = (odd not (fun _ => unif Long) p).toReal := by
  have := congrArg ENNReal.toReal (mean_ind_add_not (lazy (fun _ => unif Long) p fun _ => none) (· = true))
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)] at this
  rw [win_eq, sub_eq_iff_eq_add', ← ENNReal.toReal_one, ← this]
  simp [odd]

/-- **The step in root form.** -/
theorem hop_near {v : Gains} (hv : v.Bounds Sum.isLeft B) (hB : Sends Sum.isLeft B N) (hb : b.tries ≤ 13107)
    (h0 : ∀ μ, 0 ≤ μ → 0 ≤ v.hideX 1 (N + 2) μ ∧ 0 ≤ v.hideE 1 (N + 2) μ) :
    Near (game0 strong full G b B) (game1 strong full G b B) (hopX v N) (hopE v N) ∧
      Near (1 - game0 strong full G b B) (1 - game1 strong full G b B) (hopX v N) (hopE v N) := by
  rw [game0, game1, forge_plain strong full _ hB, forge_plain strong full _ hB, lose_eq, lose_eq, win_eq, win_eq]
  exact ⟨near_odd strong full G hv hB hb h0 id, near_odd strong full G hv hB hb h0 not⟩

/-- **The step for a quantum adversary** with q quantum calls of H in d layers, h classical calls and N requests. -/
theorem hop_quantum (A : Quantum.Attacker Key (Bytes ⊕ Bytes) Reply (Bytes × Bytes)) {q d h : ℕ}
    (hA : A.Caps Sum.isLeft 1 q d h) (hB : Sends Sum.isLeft A.shadow N) (hb : b.tries ≤ 13107) :
    Near (game0 strong full G b A.shadow) (game1 strong full G b A.shadow) (hopX (.quantum q d h) N) (hopE (.quantum q d h) N) ∧
      Near (1 - game0 strong full G b A.shadow) (1 - game1 strong full G b A.shadow) (hopX (.quantum q d h) N)
        (hopE (.quantum q d h) N) :=
  hop_near strong full G ((Hop.meets _ _ _ _ _).2 A q d h hA) hB hb fun μ hμ => by
    simp only [Gains.quantum]; constructor <;> positivity

/-- **The step for a program** with at most qH calls of H and qS requests. -/
theorem sends_of {qS : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) qS) : Sends Sum.isLeft B qS := fun k => by
  have := (hB k).law
  rwa [show (fun x : Bytes ⊕ Bytes => x.isRight) = fun x => !x.isLeft from funext fun x => by cases x <;> rfl] at this
theorem plain_gap (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) {qH qS : ℕ} (hb : b.tries ≤ 13107)
    (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) : |win (plainGame qS strong full G b call B) -
      win (plainGame qS strong full G b (fun _ => sample (unif Long)) B)| ≤ hideLoss qH qS := by
  have hS := sends_of fun k => (hB k).2
  have one (p) : 0 ≤ win p ∧ win p ≤ 1 := by
    rw [win_eq]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using odd_le_one ..)⟩
  have g0 := one (plainGame qS strong full G b call B)
  have g1 := one (plainGame qS strong full G b (fun _ => sample (unif Long)) B)
  have hq : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have hs : (0 : ℝ) ≤ qS := qS.cast_nonneg
  rcases le_total ((qS : ℝ) + 1) (2 ^ 256) with small | large
  swap
  · have : (1 : ℝ) ≤ hideLoss qH qS := by
      have : (1 : ℝ) ≤ (qH + qS + 1) * (2 / 2 ^ 256) := by rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith
      have : (0 : ℝ) ≤ (qH + qS + 1) * ((11 + qS) / 2 ^ 512) := by positivity
      have : (0 : ℝ) ≤ qS ^ 2 / 2 ^ 256 := by positivity
      rw [hideLoss, mul_add]; linarith
    rw [abs_le]; constructor <;> linarith
  have near := near_odd strong full G ((Hop.meets _ _ _ _ _).1 B qH fun k => (hB k).1.law) hS hb fun μ hμ => by
    simp only [Gains.counted]; constructor <;> positivity
  have n0 := near id; have n1 := near not
  rw [← win_eq, ← win_eq] at n0; rw [← lose_eq, ← lose_eq] at n1
  have x : hopX (.counted qH) qS = 0 := by simp [hopX, Gains.counted]
  have e0 : 0 ≤ hopE (.counted qH) qS := by simp only [hopE, Gains.counted]; positivity
  have e1 : hopE (.counted qH) qS ≤ hideLoss qH qS := by
    have a : ((qS : ℝ) + 1) * qS / 2 ^ 512 ≤ qS / 2 ^ 256 := by
      rw [show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by norm_num, mul_div_mul_comm]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 small)
    have c : ((qH : ℝ) + qS + 2) * (qS + 1) / 2 ^ 512 ≤ (qH + qS + 1) * (11 + qS) / 2 ^ 512 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have d : (0 : ℝ) ≤ qH / 2 ^ 256 := by positivity
    simp only [hopE, hideLoss, Gains.counted]
    push_cast
    generalize (2 : ℝ) ^ 256 = u, (2 : ℝ) ^ 512 = w at *
    simp only [div_eq_mul_inv] at *
    nlinarith
  have n0 := chains.2.2.2 _ _ _ _ g0.1 n0
  have n1 := chains.2.2.2 _ _ _ _ (by linarith) n1
  rw [x, add_zero, Real.sq_sqrt (by linarith)] at n0 n1
  rw [abs_le]; constructor <;> linarith
theorem hop {qH qS : ℕ} (hb : b.tries ≤ 13107) (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    |game0 strong full G b B - game1 strong full G b B| ≤ hideLoss qH qS := by
  have hS := sends_of fun k => (hB k).2
  rw [game0, game1, forge_plain strong full _ hS, forge_plain strong full _ hS]
  exact plain_gap strong full G hb hB

end Fips204.Derived.Hops
