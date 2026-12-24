import Glaze.Game.Statement.AllKeys
import Glaze.Game.Proof.Seeded.Top
import Glaze.Game.Proof.Keys
import Common.Tools.Entropy
import Common.Hops.Proof.ExpandA.Exact
/-! # The public key is hard to guess, and both parties of a pair hold one key -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest OnEngine Seeding
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ρ : Row}

/-- A Gaussian of deviation 7.2 to 100 puts at most an eighth on each residue. -/
theorem residue {σ : ℝ} (lo : 7.2 ≤ σ) (hi : σ ≤ 100) (c : Fq) : mean (gauss σ) (fun x => ind ((x : Fq) = c)) ≤ 1 / 8 := by
  have s0 : 0 < σ := by linarith
  have e : mean (gauss σ) (fun x => ind ((x : Fq) = c)) = ∑' x : {x : ℤ | (x : Fq) = c}, gauss σ 0 x := by
    rw [tsum_subtype {x : ℤ | (x : Fq) = c} fun x => gauss σ 0 x]
    refine tsum_congr fun x => ?_
    by_cases hx : (x : Fq) = c <;> simp [ind, hx]
  let φ (k : ℤ) : {x : ℤ | (x : Fq) = c} := ⟨c.val + (q : ℕ) * k, by
    show ((c.val + (q : ℕ) * k : ℤ) : Fq) = c
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]⟩
  have sur : Surjective φ := fun ⟨x, hx⟩ => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (c.val : ℤ) x q).1 (by simpa using (show (x : Fq) = c from hx).symm)
    exact ⟨k, Subtype.ext (by simp only [φ]; omega)⟩
  rw [e]
  refine (ENNReal.tsum_le_tsum_comp_of_surjective sur _).trans ?_
  refine (Gauss.tsum_gauss_class s0.ne' 0 (m := (q : ℕ)) (by norm_num [q]) c.val).trans_le ?_
  have w0 : 0 < σ / (((q : ℕ) : ℤ) : ℝ) := div_pos s0 (by norm_num [q])
  have w1 : σ / (((q : ℕ) : ℤ) : ℝ) ≤ 0.7 := by rw [div_le_iff₀ (by norm_num [q])]; norm_num [q]; linarith
  have d : Gauss.delta 0.7 ≤ (2 : ℝ) ^ (-(3 : ℝ)) := by
    have h1 := Gauss.pi_sq_gt
    have h2 := Real.log_two_lt_d9
    apply Gauss.delta_le_rpow (by norm_num) <;> nlinarith
  have d' : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg zero_le_two]; norm_num
  have t : Gauss.theta (σ / (((q : ℕ) : ℤ) : ℝ)) 0 ≤ Gauss.theta 0.7 0 :=
    (Gauss.summable_rho w0 0).tsum_le_tsum (fun j => by
      unfold Gauss.rho
      rw [neg_div, neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg (by gcongr))) (Gauss.summable_rho (by norm_num) 0)
  have r : 0 < √(2 * Real.pi) := by positivity
  rw [show (1 / 8 : ℝ≥0∞) = .ofReal (1 / 8) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Gauss.theta_pos s0 0)).2 (((Gauss.theta_le_zero w0 _).trans t).trans ?_))
  rw [Gauss.theta_zero_eq (by norm_num)]
  have := Gauss.le_theta_zero s0
  nlinarith [mul_le_mul_of_nonneg_left (d.trans_eq d') r.le, mul_le_mul_of_nonneg_right lo r.le]
/-- The high bits of the image of a Gaussian pair, or of its negative, at any offset. -/
theorem image_spread {a : ℝ} (lo : 1 ≤ a) (hi : a ≤ 100) (s : ℤ) (hs : s = 1 ∨ s = -1) : ∃ μ : Mat → ℝ≥0∞, mean (Common.unif Mat) μ ≤ 2⁻¹ ^ 1000 ∧
    ∀ A o t, mean (wide a) (fun e => ind (high (image A (o + s • e)) = t)) ≤ μ A := by
  have r1 : 1 ≤ √a := Real.one_le_sqrt.2 lo
  have r2 : √a ≤ 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨μ, h, m⟩ := spread_of_residue (gauss (√a * 7.2)) (fun x => ((s * x : ℤ) : Fq)) fun c =>
    le_trans (le_of_eq (mean_congr _ fun x _ => ind_congr (by
      rcases hs with rfl | rfl <;> simp [neg_eq_iff_eq_neg]))) (residue (by linarith) (by linarith) (s * c))
  refine ⟨μ, m, fun A o t => ?_⟩
  rw [wide, Gauss.mean_gauss₂, mean_comm]
  refine mean_le _ fun y _ => le_trans (le_of_eq ?_) ((h A (image A o + modq (s • y))).2 t)
  rw [mean_map]
  refine mean_congr _ fun x _ => congrArg (fun z => ind (high z = t)) ?_
  rw [image_add, image, add_left_comm]
  rfl
/-- The key of a deal is a Gaussian pair, or its negative, beside an independent rest. -/
theorem deal_le (row : ρ ∈ rows) : ∃ a : ℝ, 1 ≤ a ∧ a ≤ 100 ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (φ : Pair → ℝ≥0∞) b,
    (∀ o, mean (wide a) (fun e => φ (o + s • e)) ≤ b) → mean (deal ρ) (fun d => φ d.secret) ≤ b := by
  have pu {β : Type} (b : β) : (pure b : PMF β) = PMF.pure b := rfl
  have sizes := (by decide +kernel : ∀ ρ ∈ rows, (1 ≤ ρ.α ∧ ρ.α ≤ 100 ∧ ρ.T - 1 ≤ ρ.N) ∧ (ρ.α₀ = none ∨ ρ.α₀ = some 100)) ρ row
  have whole (φ : Pair → ℝ≥0∞) : mean (deal ρ) (fun d => φ d.secret) = mean (indep fun _ : PieceSet ρ => wide ρ.α) fun s =>
      mean (ρ.α₀.elim (pure 0) fun a => (∑ U, s U + ·) <$> wide a) fun e => φ (∑ U, s U - e) := by
    refine (mean_bind ..).trans (mean_congr _ fun s _ => (mean_bind ..).trans ?_)
    rw [indep_update _ ∅]
    simp only [mean_bind, mean_map, pu, mean_pure, Deal.secret, update_self, mean_const, Row.noise, if_true,
      disjoint_empty_right, filter_true]
  rcases sizes.2 with e | e
  · refine ⟨ρ.α, by exact_mod_cast sizes.1.1, by exact_mod_cast sizes.1.2.1, 1, .inl rfl, fun φ b h => ?_⟩
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simpa using sizes.1.2.2)
    rw [whole, indep_update _ (⟨U, hU⟩ : PieceSet ρ)]
    simp only [e, Option.elim_none, pu, mean_pure, sub_zero, mean_bind, mean_map]
    refine mean_le _ fun s _ => le_trans (le_of_eq (mean_congr _ fun x _ => ?_)) (h (∑ V ∈ univ \ {⟨U, hU⟩}, s V))
    rw [sum_update_of_mem (mem_univ _), one_smul, add_comm]
  · refine ⟨100, by norm_num, le_rfl, -1, .inr rfl, fun φ b h => ?_⟩
    rw [whole]
    simp only [e, Option.elim_some, PMF.monad_map_eq_map, mean_map]
    refine mean_le _ fun s _ => le_trans (le_of_eq ?_) (h 0)
    simp
/-- The guess of the key after a deal that passed. -/
theorem given_le (row : ρ ∈ rows) (pass : Deal ρ → Prop) {R : ℝ≥0∞} (rate : (deal ρ).toOuterMeasure {d | pass d} * R = 1)
    (S : Rho × Mat → Set PK) {h : ℕ} (hS : ∀ a, (S a).encard ≤ h) (r : Rho) : mean (Common.unif Mat) (fun A => mean (given (deal ρ) pass) fun d =>
      ind (PK.of (r, A) (image A d.secret) ∈ S (r, A))) ≤ R * h * 2⁻¹ ^ 1000 := by
  obtain ⟨a, lo, hi, s, hs, k⟩ := deal_le row
  obtain ⟨μ, m, b⟩ := image_spread lo hi s hs
  refine le_trans (mean_mono _ fun A _ => (?_ : _ ≤ R * h * μ A)) ((mean_mul ..).trans_le (by gcongr))
  have one : mean (deal ρ) (fun d => ind (PK.of (r, A) (image A d.secret) ∈ S (r, A))) ≤ h * μ A := by
    refine k (fun x => ind (PK.of (r, A) (image A x) ∈ S (r, A))) _ fun o => ?_
    have := mean_ind_mem_le ((wide a).map fun e => high (image A (o + s • e))) (ε := μ A)
      (fun t => by rw [← mean_ind_eq, mean_map]; exact b A o t) {t | (⟨r, A, t⟩ : PK) ∈ S (r, A)} h (le_trans (by
        rw [← (show Injective fun t => (⟨r, A, t⟩ : PK) from fun _ _ e => by injection e).encard_image]
        exact Set.encard_le_encard (by rintro _ ⟨t, ht, rfl⟩; exact ht)) (hS (r, A)))
    rwa [mean_map] at this
  rw [← one_mul (mean (given ..) _), ← rate, mul_comm _ R, mul_assoc, mul_mean_given, mul_assoc]
  gcongr
  exact (mean_mono _ fun d _ => by split_ifs <;> simp).trans one

variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {d : ℕ}
/-- The guess of the key for the dealer on seeds, beside any further oracles. -/
theorem dealer_spread {O : Type} {RO : O → Type} (ν : (z : O) → PMF (RO z)) (ν' : (z : O ⊕ Ora₄ Γ.ρ) → PMF (Two RO Ora₄.Ans z))
    (e₁ : ∀ z, ν' (.inl z) = ν z) (e₂ : ∀ z, ν' (.inr z) = z.law) (n : Numbers) (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound n.R) (S : Rho × Mat → Set PK) {h : ℕ}
    (hS : ∀ a, (S a).encard ≤ h) : (Env.random ν').Pr ((fun x => x.1.1.pk ∈ S x.1.1.1) <$>
      (All.dealer D oneKey d).via fun z => call (R := Two RO Ora₄.Ans) (.inr z)) ≤ n.R * h / 2 ^ 1000 + seedLoss n d Γ.ρ.N := by
  let F (x : Begin Γ) (_ : Party Γ.ρ → SeedList Γ.ρ) (_ : Tab (Ora₄.Ans (ρ := Γ.ρ))) : ℝ≥0∞ := ind (x.1.1.pk ∈ S x.1.1.1)
  have l : Seeding.Later ∅ n.q F := ⟨fun _ _ => .const (ind_le_one _), fun _ _ _ _ => rfl⟩
  have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
  have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
  have rate := sound.rate
  have pos : 0 < n.R := by
    by_contra z
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
  have rest : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
    rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
  have rate' : (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} * .ofReal n.R = 1 := by
    rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, rate, ENNReal.ofReal_one]
  have := loop_le l (lacks row (by simp)) (lacks row (by simp)) (oneKey := oneKey) rate' d d le_rfl
  have ideal : mean (given (deal Γ.ρ) Γ.Δ.pass) (made F oneKey ∅) ≤ .ofReal n.R * h * 2⁻¹ ^ 1000 := by
    unfold made
    simp only [F, mean_const]
    rw [mean_comm]
    exact mean_le _ fun r _ => (mean_comm ..).trans_le (given_le row _ rate' S hS r.1)
  have real (p : Prog _ (Two RO Ora₄.Ans) Prop) : (Env.random ν').law p = (Env.random ν).law (aside Ora₄.law p) := by
    refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside ν Ora₄.law p)).symm)
    exact congrArg (lazy · p fun _ => none) (funext fun | .inl z => e₁ z | .inr z => e₂ z)
  have start : (Env.random ν).law (aside Ora₄.law ((fun x => x.1.1.pk ∈ S x.1.1.1) <$>
      (All.dealer D oneKey d).via fun z => call (R := Two RO Ora₄.Ans) (.inr z))) True = looping F oneKey d fun _ => none := by
    rw [Env.law_true, aside, serve_map]
    simp only [mean_lawWith_map, keeps_right, mean_const]
    simp only [All.dealer, mean_lawWith_map, setup₄, mean_lawWith_seq, mean_lawWith_pure, ora₄, lawWith_call]; rfl
  rw [Env.Pr, real, start]
  refine (toReal_le_add (by finiteness) (by finiteness) (this.trans (add_le_add ideal le_rfl))).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest, seedLoss]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv, inv_pow]
  push_cast; rfl
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (f : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α}
    (h : Leaves P p) : Leaves P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (h r)
theorem dealer_even : Leaves (fun x => ∀ i j, (x.2.1 i).1.1.1.1.2.2.pair j = (x.2.1 j).1.1.1.1.2.2.pair i) (All.dealer D oneKey d) := by
  rw [All.dealer, setup₄, _root_.map_bind]
  refine leaves_bind (leaves_true _) fun r _ => ?_
  rw [_root_.map_bind]
  exact leaves_bind (leaves_true _) fun A _ i j => by simp only [dealt, min_comm i, max_comm i]
theorem even_seeded : Even (seeded D oneKey d).P (seeded D oneKey d).pair := leaves_via _ dealer_even
theorem spread_seeded (n : Numbers) (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound n.R) (h : ℕ) :
    Spread (seeded D oneKey d).P h (n.R * h / 2 ^ 1000 + seedLoss n d Γ.ρ.N) := fun S hS =>
  dealer_spread (glaze Γ).ν _ (fun _ => rfl) (fun _ => rfl) n row sound S hS
variable {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws}
theorem even_streamed : Even (streamed N oneKey d).P (streamed N oneKey d).pair := leaves_via _ dealer_even
theorem spread_streamed (n : Numbers) (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound n.R) (h : ℕ) :
    Spread (streamed N oneKey d).P h (n.R * h / 2 ^ 1000 + seedLoss n d Γ.ρ.N) := fun S hS =>
  dealer_spread (Streams.oracles N) _ (fun _ => rfl) (fun _ => rfl) n row sound S hS

end Glaze.Game.OnKeys
