import Ml87.Glaze.Game.Proof.Signing.FreshensTable
-- A copy of `Glaze.Game.Proof.Signing.Freshens` at the constants of ML-DSA-87.
/-! # Random oracles give fresh answers -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Function Prem Run
open Finset hiding image pi
open scoped ENNReal
namespace Fresh
variable {Γ : Setting} (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ)

/-- The distributions of the answers. -/
def laws (Γ : Setting) : (z : Bytes ⊕ Ora Γ) → PMF (Hashes Γ z) | .inl _ => Common.unif Out | .inr z => z.law
theorem mean_world {α : Type} (P : (world Γ).Prog α) (F : α → ℝ≥0∞) :
    mean ((world Γ).env.law P) F = mean (lawWith (ro (laws Γ)) P fun _ => none) fun r => F r.1 := by
  rw [show (world Γ).env = .random (laws Γ) from congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)]
  exact (Env.mean_law (.random (laws Γ)) P F).trans (mean_pure ..)
theorem size_empty : Tab.size (fun _ => none : Tab (Hashes Γ)) = 0 := by simp [Tab.size, Tab.dom]

/-- What an attempt draws before steering. -/
abbrev Before := (S → Run.Listed) × (Party Γ.ρ → Twist Γ.R) × (ℤ × Bool) × (S → Run.Drawn)
def before : PMF (Before S) :=
  (pi fun i : S => listed (Γ.Δ.shape #S (Γ.Δ.rest d S i))).bind fun e => (tossed Γ.ρ Γ.R).bind fun ω => (Γ.row #S).coin.bind fun E =>
    (pi fun i : S => committed (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) (e i) (ω i)).map (e, ω, E, ·)
def opened (u : Before S) : Pad 11 := ∑ i, cells (image k.1.2 (u.2.2.2 i).2)
/-- What it does after steering. -/
def after (u : Before S) (o : Option Pick) : PMF (Prop × Option (Option Sig)) :=
  (o.elim (.pure none) fun p => (pi fun i : S => scored (Γ.row #S) (Γ.Δ.rest d S i) (u.1 i).1.κ (u.2.2.2 i).1.2 p.c).map fun θ =>
    if (Γ.row #S).InWindow (u.2.2.1.1 + ∑ i, θ i : ℤ) then some (if ∀ i, (u.1 i).1.Proves (Γ.row #S) (u.2.1 i) p.c (u.2.2.2 i).1.1 (θ i) then
      combine k 0 p (modq (∑ i, (u.2.2.2 i).2.1) + scale p.c (modq d.secret.1)) else none) else none).map (∀ i, (u.1 i).1.Fits, ·)
theorem mean_fresh (F) : mean (fresh S k d) F =
    mean (before S k d) fun u => mean (freshly (Γ.rules #S) k (opened S k u)) fun o => mean (after S k d u o) F := by
  have e (pick) : mean (trial pick S k d) F = mean (before S k d) fun u => mean (after S k d u (pick (opened S k u))) F := by
    simp only [trial, before, mean_bind, mean_map (pi _) (_, _, _, ·)]; rfl
  simp only [fresh, freshly, mean_bind, mean_bind', mean_pure', e]
  exact (congrArg _ (funext fun _ => mean_comm ..)).trans (mean_comm ..)
theorem mean_plain (mu T) (F : _ → ℝ≥0∞) : mean (lawWith (ro (laws Γ)) (plainAttempt S k d mu) T) (fun r => F r.1) = mean (before S k d) fun u =>
    mean (lawWith (ro (laws Γ)) (steered (Γ.rules #S) (world Γ).hash k mu (opened S k u)) T) fun r => mean (after S k d u r.1) F := by
  simp only [plainAttempt, before, mean_bind, mean_map, indep_eq_pi, add_zero]
  iterate 4 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun ⟨o, T'⟩ => ?_))
  cases o with
  | none => exact (mean_lawWith_pure ..).trans (by simp only [after, Option.elim_none, mean_map, mean_pure])
  | some p =>
    simp only [after, Option.elim_some, mean_map]
    exact (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => mean_lawWith_pure ..))
theorem calls_plain (mu) : (plainAttempt S k d mu).Calls (fun _ => true) 128 :=
  .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ =>
    .bind_le (calls_steered ..) (fun o => by cases o; exacts [.pure _ 0, .sample_bind fun _ => .pure _ 0]) le_rfl
variable {S k d}
theorem front_le (g : Good S k d) (i : S) (w : Twist Γ.R) : RatioLe (.ofReal Numbers.es)
    ((Passing.front (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i)) w).map (image k.1.2 ·.2.2)) inside := fun t => by
  obtain ⟨c, f⟩ := exists_fit
  have := shells_prob
  have h n := (Passing.front_within (signer g.row g.even (g.check i i.2).2 f) w t n).1
  rw [← mean_ind_eq, mean_map, ← mul_one (inside t), ← ((freeScore (Γ.row #S) shells).map (·.1)).tsum_coe, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  simp only [freeScore_fst]
  refine le_of_eq_of_le ?_ (ENNReal.tsum_le_tsum h)
  rw [← Passing.mean_tsum]
  simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
/-- The opened sum is nearly uniform. -/
theorem opened_le (g : Good S k d) (G : Pad 11 → ℝ≥0∞) : mean (before S k d) (fun u => G (opened S k u)) ≤ 2 * mean (Common.unif _) G := by
  obtain ⟨⟨t1, t2⟩, -⟩ := Passing.rows_rate _ g.row
  have : Nonempty S := (card_pos.1 (by have := g.size; omega)).to_subtype
  have es : ENNReal.ofReal Numbers.es ^ Fintype.card S ≤ 2 := by
    have a : 0 ≤ Numbers.es ∧ Numbers.es ≤ 1.00001 := by
      unfold Numbers.es smoothFactor
      exact ⟨by norm_num, by norm_num⟩
    rw [Fintype.card_coe, g.size, ← ENNReal.ofReal_pow a.1, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ a.1 a.2 _).trans ((pow_le_pow_right₀ (by norm_num) t2).trans (by norm_num)))
  simp only [before, mean_bind, mean_map, opened, mean_const]
  rw [mean_comm, ← Passing.mean_cells (ι := S)]
  refine mean_le _ fun ω _ => le_of_eq_of_le ?_ (mean_law_le (p := pi fun i : S => (Passing.front (Γ.row #S) k.1.2 (Γ.Δ.rest d S i)
    (Γ.Δ.shape #S (Γ.Δ.rest d S i)) (ω i)).map (image k.1.2 ·.2.2)) (fun w => ?_) _)
  · simp only [Passing.front, pi_map, pi_bind, mean_map, mean_bind]
  · rw [pi_apply, pi_apply]
    refine (prod_le_prod' fun i _ => front_le g i (ω i) (w i)).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ]
    exact mul_le_mul_left es _
theorem near_attempt (g : Good S k d) (mu : Bytes) (n : ℕ) : Near (laws Γ) n 128 (n * 2⁻¹ ^ 377) (fresh S k d) (plainAttempt S k d mu) := by
  refine ⟨calls_plain S k d mu, fun T size F F1 => ?_⟩
  rw [mean_fresh, mean_plain]
  refine (mean_le_add_bad _ (B := fun u => Known T (Γ.rules #S) k mu (opened S k u)) (fun _ => mean_le_one _ fun _ => mean_le_one _ F1) fun u _ h =>
    steer (μ := laws Γ) (fun _ => rfl) T (Γ.rules #S) k mu _ h (le_trans (by gcongr; norm_num) size) _ fun _ => mean_le_one _ F1).trans ?_
  rw [mean_add_const, add_assoc]
  refine add_le_add_right ((add_le_add_right ((opened_le g fun x => ind (Known T (Γ.rules #S) k mu x)).trans
    (mul_le_mul_right (known_rare T (Γ.rules #S) k mu (le_self_add.trans size)) _)) _).trans ?_) _
  rw [mul_left_comm, ← mul_add, ← halves 1 377, pow_one, two_mul (2⁻¹ ^ (1 + 377) : ℝ≥0∞), one_div, ENNReal.inv_pow]
  gcongr
  exact ((congrArg (· * _) (pow_one 2).symm).trans (halves 1 7999)).trans_le (pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num))
end Fresh
open Fresh

theorem freshens : Freshens := by
  refine ⟨fun Γ t k mu x => ?_, fun Γ S k d mu F g F1 => ?_, fun Γ J G few good => ?_⟩
  · rw [statDist_comm]
    refine (statDist_le_toReal (δ := 2⁻¹ ^ 370) (by simp) (excess_le_of_means fun F F1 => ?_)).trans_eq (by simp)
    rw [mean_world]
    refine (Fresh.steer (μ := laws Γ) (n := 2 ^ 6) (fun _ => rfl) _ (Γ.rules t) k mu x (fun ⟨_, h⟩ => h rfl) (by rw [size_empty]; norm_num) F F1).trans
      (add_le_add_right ?_ _)
    rw [Nat.cast_pow, Nat.cast_two]
    exact (halves 6 372).trans_le (pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num))
  · rw [mean_world, ← halves 7 370]
    have := (near_attempt g mu (2 ^ 7)).2 _ (by rw [size_empty]; norm_num) F F1
    rwa [Nat.cast_pow, Nat.cast_two] at this
  · have e : mean ((world Γ).env.law J.plain) (fun r => ind (r.2 ≠ none)) = mean (signingKey Γ) fun x =>
        mean (lawWith (ro (laws Γ)) (digest (world Γ).hash x.1.pk J.M) fun _ => none) fun r =>
          mean (lawWith (ro (laws Γ)) (each J.B fun _ => each Γ.ρ.K fun _ => plainAttempt J.S x.1 x.2 r.1) r.2) fun t => ind (outcome t.1 ≠ none) := by
      simp only [mean_world, Job.plain, signingKey, mean_bind', mean_pure']
      iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
      iterate 2 refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => ?_))
      exact mean_lawWith_pure ..
    rw [e, ← mean_add_const]
    refine mean_mono _ fun x hx => ?_
    by_cases h : G x
    · rw [ind_pos h, one_mul, ← mean_add_const]
      refine le_mean _ fun r hr => ((((near_attempt (good x hx h) r.1 (2 ^ 24)).each _ Γ.ρ.K).each _ J.B).2 r.2 ?_ _ fun _ => ind_le_one _).trans
        (add_le_add_right ?_ _)
      · have := ro_table_grows _ (Prog.Calls.digest (k := 1) (fun _ => .call_one _) x.1.pk J.M).law (fun _ => rfl) _ r hr
        rw [size_empty, zero_add] at this
        refine (add_le_add_left this _).trans ?_
        rw [← Nat.cast_add, Nat.cast_le, ← mul_assoc]
        omega
      · rw [← mul_assoc, ← Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
        refine (mul_le_mul_left (Nat.cast_le.2 few.le) _).trans ?_
        rw [Nat.cast_pow, Nat.cast_two, ← mul_assoc, ← pow_add]
        exact (halves 40 337).trans_le (pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num))
    · rw [ind_neg h, zero_mul]; exact zero_le

end Glaze.Game.Signing
