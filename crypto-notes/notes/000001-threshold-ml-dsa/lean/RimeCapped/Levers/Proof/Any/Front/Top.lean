import RimeCapped.Levers.Proof.Any.Front.Mid
import RimeCapped.Levers.Proof.Front.Top
/-! # Any T of N: views, tags, masks and Game 5 from three parts -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Middle
open scoped ENNReal
variable {G : Sharing} (D : Draws G) (w : Win) (𝒜 : Adversary D)

/-- A condition on the key comes out of the test of the forgery. -/
theorem mean_passes (c : Prop) (a : Rho × Mat) (o : Forgery) (s : State G) (T) :
    mean (lawWith (ro (oracle₀ D)) (s.key.elim (pure False) fun t => (c ∧ ·) <$> forged (Any.Code.hash D) (.of a t) o fun _ input =>
      if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input) T) (fun r => ind r.1) =
      ind c * mean (lawWith (ro (oracle₀ D)) (judge₀ D a w o s) T) fun r => ind r.1 := by
  rw [judge₀]
  rcases s.key with _ | t
  · simp only [Option.elim_none, mean_lawWith_pure, ind_false, mul_zero]
  · simp only [Option.elim_some, mean_lawWith_map, ind_and, mean_mul]; rfl
theorem chance_eq : chance D w 𝒜 = (mean (unif (Rho × Mat)) fun a => mean D.key fun key => mean D.checks fun s =>
    ind (key.Passes s) * realWin D a key w (𝒜 (a, key.shown, s))).toReal := by
  rw [chance, Pr, law_eq_lazy, lazy_aside (fun _ => unif Out) _ (oracle₀ D) (fun _ => rfl) (by rintro (_ | _) <;> rfl), ← mean_ind_true, mean_map, play,
    mean_lawWith_sample_seq]
  refine congrArg _ (mean_congr _ fun a _ => ?_)
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [realWin, mean_lawWith_seq, mean_lawWith_seq, ← mean_mul]
  exact mean_congr _ fun r _ => mean_passes D w _ a r.1.1 r.1.2 r.2
theorem core_eq : (mean (unif (Rho × Mat)) fun a => mean D.key fun key => mean D.checks fun s =>
    ind (key.Passes s) * coreWin D a key w (𝒜 (a, key.shown, s))).toReal = Core.chance D w (front D 𝒜) := by
  rw [Core.chance, Pr]
  simp only [law_sample, law_and]
  rfl

theorem errors_le (G : Sharing) (q n : ℕ) : let Q := q + Middle.most G * n + 7
    ((q + G.N * n : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 513 + (Q * (guess n + clash Q n) + n * stale Q + (holders G * G.ρ.Qa : ℕ) / 2 ^ 256) ≤
      .ofReal (onceTerm (hashes G q n) n + guessTerm G (hashes G q n) n) := by
  intro Q
  have h1 : Q + 2 * n ≤ hashes G q n := by
    have : (2 * G.N + (2 * G.ρ.G + 2) * G.ρ.K + 8) * (n + 1) = Middle.most G * n + 2 * n + 7 + (G.N * n + n + 1 + 2 * G.N + (2 * G.ρ.G + 2) * G.ρ.K) := by unfold Middle.most; ring
    unfold hashes; omega
  have h2 : q + G.N * n ≤ Q := by
    have : Middle.most G * n = G.N * n + (2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2)) * n := by unfold Middle.most; ring
    omega
  generalize hashes G q n = H at *
  generalize q + G.N * n = c at *
  clear_value Q
  have e : ((c : ℝ≥0∞) ^ 2 / 2 ^ 513 + (Q * (guess n + clash Q n) + n * stale Q + (holders G * G.ρ.Qa : ℕ) / 2 ^ 256)) =
      .ofReal (c ^ 2 / 2 ^ 513 + (Q * (n / 2 ^ 384 + (Q + n) / 2 ^ 512) + n * (3 * Q / 2 ^ 384 + 2 * Q / 2 ^ 512) +
        (holders G * G.ρ.Qa : ℕ) / 2 ^ 256)) := by
    simp (disch := positivity) only [guess, clash, stale, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have c1 : (Q : ℝ) + 2 * n ≤ H := by exact_mod_cast h1
  have c2 : (c : ℝ) ≤ Q := by exact_mod_cast h2
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have a1 : (c : ℝ) ^ 2 + (2 * Q ^ 2 + 6 * n * Q) ≤ 3 * H ^ 2 := by nlinarith
  have a2 : (0 : ℝ) ≤ n ^ 2 / 2 ^ 385 + 2 * G.ρ.T * holders G * G.ρ.Qa * H / 2 ^ 512 := by positivity
  have a3 : ((c : ℝ) ^ 2 + (2 * Q ^ 2 + 6 * n * Q)) / 2 ^ 513 ≤ 3 * H ^ 2 / 2 ^ 513 := by gcongr
  have a4 : (n * Q : ℝ) / 2 ^ 382 ≤ n * H / 2 ^ 382 := by gcongr; linarith
  have e1 : (2 : ℝ) ^ 384 = 4 * 2 ^ 382 := by rw [show 384 = 2 + 382 from rfl, pow_add]; norm_num
  have e2 : (2 : ℝ) ^ 513 = 2 * 2 ^ 512 := by rw [pow_succ']
  unfold onceTerm guessTerm
  rw [e1]; rw [e2] at a3 ⊢
  push_cast
  generalize (2 : ℝ) ^ 382 = u at *; generalize (2 : ℝ) ^ 512 = v at *; generalize (2 : ℝ) ^ 385 = s at *; generalize (2 : ℝ) ^ 256 = z at *
  have : c ^ 2 / (2 * v) + (Q * (n / (4 * u) + (Q + n) / v) + n * (3 * Q / (4 * u) + 2 * Q / v)) =
      (c ^ 2 + (2 * Q ^ 2 + 6 * n * Q)) / (2 * v) + n * Q / u := by ring
  linarith

theorem frontStep_of (l : Labels) (h : Hide) (k : Link) : FrontStep := by
  intro G h1 h2 h3 h4 h5 _ D w 𝒜 q n c Qh
  have hε : 0 ≤ onceTerm Qh n + guessTerm G Qh n := by unfold onceTerm guessTerm; positivity
  rw [chance_eq, ← core_eq, add_comm]
  refine toReal_le_add_ofReal (mean_ne_top _ fun a => mean_le_one _ fun key => mean_le_one _ fun s =>
    mul_le_one' (ind_le_one _) (PMF.coe_le_one _ _)) hε ?_
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun key _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  by_cases p : key.Passes s
  swap; · rw [ind_neg p, zero_mul]; exact zero_le
  rw [ind_pos p, one_mul, one_mul]
  refine (l G D a key w _ q n (c _).1 (c _).2).trans ((add_le_add_left (h G h1 h2 D a key w _ q n (c _).1 (c _).2) _).trans ?_)
  rw [add_assoc, add_comm _ (_ / 2 ^ 513)]
  exact add_le_add (k G h1 h2 h3 h4 h5 D a key w _) (errors_le G q n)
end RimeCapped.Levers.Any
