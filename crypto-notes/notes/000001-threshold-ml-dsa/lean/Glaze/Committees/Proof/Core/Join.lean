import Glaze.Committees.Proof.Core.Starts
import Glaze.Committees.Proof.Core.Exact
import Glaze.Committees.Proof.Core.Fresh
import Glaze.Committees.Proof.Core.Reject
import Glaze.Committees.Proof.Core.Relay
import Glaze.Committees.Proof.Attempt.Fresh
import Glaze.Committees.Proof.Attempt.Stakes
import Glaze.Committees.Proof.Attempt.Ends
/-! # The steps, joined -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Real Ogive
open scoped ENNReal
open Rime.Constants (Good ec)
open AllLive.Proof (Balanced)
set_option exponentiation.threshold 7000

open Ogive.Core hiding Plan ideal run idealPlan held in
open Ogive.Core.Looping hiding held in
/-- Game 11 for a model with any shift. -/
theorem loops {ρ : Row} {M : Model ρ} (Even : Table → Prop) (χ : PMF Pair) {δ : ℝ} (B : Core.Caller M) (δ0 : 0 ≤ δ) (row : 1183 ^ 2 < ρ.V ∧ ρ.Gridded)
    (lead : ∀ k, M.lead k ∈ M.hidden k) (rate : ∀ A r k x c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1)
    (ends : ∀ A g r s k, Good A → Even g → M.check r s → ∃ r₀ : M.Known → ℝ, (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) ∧
      (∀ x off u, passes A g r (image A s) k x off u ≠ 0 → .ofReal (r₀ x) ≤ passes A g r (image A s) k x off u) ∧
      mean M.known (fun x => .ofReal ((1 - r₀ x / (8 * ec)) ^ M.trials)) ≤ .ofReal δ) :
    (Core.ideal Even χ M).chance B ≤ ec ^ (2 * M.cap) * ((looped χ M).chance B + M.cap * (δ + if ρ.L = 0 then 0 else (M.trials / 2 ^ 700 : ℝ))) := by
  have e1 := one_le_ec
  set f : ℝ := if ρ.L = 0 then 0 else (M.trials / 2 ^ 700 : ℝ) with hf
  have f0 : 0 ≤ f := by rw [hf]; split_ifs <;> positivity
  rw [mul_add]
  refine onTable_le_fixed _ _ _ _ _ _ _ B (by positivity) (by positivity) fun G => ?_
  have c1 : 1 ≤ ENNReal.ofReal (ec ^ 2) := ENNReal.one_le_ofReal.2 (one_le_pow₀ e1)
  have each (w : Start) : fixed G (Core.run Even true (·.key.isSome) (fun w => Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s)
        fun r k x off => some <$> sample (Core.idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off)) (fun w => Sim.last (base w.g) w.a) w (B w.a) Sim.start) true ≤
      ENNReal.ofReal (ec ^ 2) ^ M.cap * (fixed G (Core.run (fun _ => True) false (·.key.isSome) (fun w => Sim.answer w.a.2 (base w.g) fun _ => image w.a.2 w.s)
        (fun w => Sim.last (base w.g) w.a) w (B w.a) Sim.start) true + M.cap * (.ofReal δ + .ofReal f)) := by
    have pick (r : M.Rest) (k : M.Kind) : ∃ r₀ : M.Known → ℝ, Good w.a.2 → Even w.g → M.check r w.s → (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) ∧
        (∀ x off u, passes w.a.2 w.g r (image w.a.2 w.s) k x off u ≠ 0 → .ofReal (r₀ x) ≤ passes w.a.2 w.g r (image w.a.2 w.s) k x off u) ∧
        mean M.known (fun x => .ofReal ((1 - r₀ x / (8 * ec)) ^ M.trials)) ≤ .ofReal δ := by
      by_cases ok : Good w.a.2 ∧ Even w.g ∧ M.check r w.s
      · exact (ends _ _ r _ k ok.1 ok.2.1 ok.2.2).imp fun _ y _ _ _ => y
      · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ ok⟩
    choose r₀ hr using pick
    let e (r : M.Rest) (k : M.Kind) (x : M.Known) : ℝ≥0∞ := .ofReal ((1 - r₀ r k x / (8 * ec)) ^ M.trials) + .ofReal f
    refine (run_le G (Even := Even) (Even' := fun _ => True) (dealt := (·.key.isSome)) (host := fun w => Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s)
        fun r k x off => some <$> sample (Core.idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off))
      (host' := fun w => Sim.answer w.a.2 (base w.g) fun _ => image w.a.2 w.s) w (Inv Even w) (fun σ => ENNReal.ofReal (ec ^ 2) ^ left σ) (Looping.held e (.ofReal δ + .ofReal f)) (fun _ => one_le_pow₀ c1)
      (fun q σ hσ fair F F' le ih => step (e := e) G c1 (fun r k x off F gd ev ck le => ?_) (fun r k gd ev ck => ?_) q σ hσ fair F F' le ih)
      (B w.a) Sim.start ⟨fun _ => rfl, fun _ _ z => (Option.some_ne_none _ z.symm).elim⟩).trans_eq ?_
    · obtain ⟨a, b, -⟩ := hr r k gd ev ck
      exact (loopOne gridDraws ρ M _ _ G r _ k x off (r₀ r k x) F row.1 row.2 gd (lead k) (rate _ r k x) (a x).1 (a x).2 (b x off) le).trans_eq
        (by rw [add_assoc])
    · rw [mean_add_const]; exact add_le_add_left (hr r k gd ev ck).2.2 _
    · simp [left, Looping.held, Sim.start]
  refine (mean_mono _ fun w _ => each w).trans_eq ?_
  rw [mean_mul, mean_add_const, mul_add, ← ENNReal.ofReal_pow (by positivity), ← pow_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add δ0 f0]
  rfl

theorem app_zero (A : Mat) (w : Vec 6 Fq) : w + A.app (modq (0 : Vec 5 ℤ)) = w := by funext i; simp [Mat.app, ringMul, modq]
theorem coreStep : CoreStep := by
  intro Γ τ δ F N B Qh calls
  have e1 := one_le_ec
  have k0 := N.number.1
  have c0 := N.count_nonneg F
  have n0 : 0 ≤ δ.nonce := by
    by_cases good : ∃ A, Good A
    · exact good.elim fun A g => (N.draws.nonce A g).1
    · have := fewBad.1
      rw [chance, show {A | ¬ Good A} = Set.univ from Set.eq_univ_of_forall (not_exists.1 good), (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)] at this
      norm_num at this
  have o0 : 0 ≤ Γ.ρ.omega τ.α τ.cut := le_trans (by positivity) F.weights.2.le
  have α2 := F.sizes.2.2
  have p1 : 0 ≤ 1 - 1 / τ.α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have s5 := loops (M := model Γ τ) Balanced Γ.ρ.dist.exact (relayed τ B) (δ := 1 / 2 ^ 197) (by positivity) ⟨F.wide, F.grid⟩ (fun k => (Three.shapes Γ k).1)
    (fun A r k x c => by dsimp only; split_ifs; exacts [rate_mem, ⟨le_rfl, zero_le_one⟩]) fun A g r s k hA hg ck => ends F N r s k hA hg ck
  rw [Core.keys, if_pos F.sizes.1, add_zero, mul_one_div] at s5
  have s6 := (relays _ B).trans (s5.trans (mul_le_mul_of_nonneg_left (add_le_add_left ((add_le_add_left (Core.solves _ _ _) _).trans_eq (add_comm ..)) _) (by positivity)))
  have s4 := (planned_power (by linarith) (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ e1)) (by linarith)) (le_add_of_nonneg_right (by positivity))) Γ.ρ.dist.exact _ _
    (fun w r k h => stakes F N w.g r w.s k h.1 h.2.2) B).trans (add_le_add_right (mul_le_mul_of_nonneg_left (rpow_le_rpow ENNReal.toReal_nonneg s6 p1) (by positivity)) _)
  have s3 := toReal_le_add_ofReal (planned_ne_top _ B _) (e := ε₂ Γ Qh) (by unfold ε₂; positivity) ((freshens (τ := τ) (exact Γ) Γ.ρ.dist.exact
    (fun A hA k x off w1 => by simpa only [Core.Sim.cellsAt, app_zero] using rare τ F.sizes.1 F.wide hA k x off w1) B Qh calls).trans_eq (by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ε₂]
      congr 2; push_cast; ring))
  have s2 := (exacts (τ := τ) (Λ := sampled Γ) (Λ' := exact Γ) ⟨N.draws.piece.2, ⟨n0, N.draws.nonce⟩, by positivity,
    fun A r s k x c y _ ck pk hy => opens_close F N k x c y ck pk hy⟩ B).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow ENNReal.toReal_nonneg (s3.trans (add_le_add_left s4 _)) (by norm_num)) (exp_pos _).le)
  have A0 : 0 ≤ Three.εA := by unfold Three.εA; positivity
  have s1 := toReal_le_add_ofReal (strict_ne_top τ _ _ B) A0 ((starts τ (sampled Γ) B).trans_eq (add_comm ..))
  rw [ENNReal.toReal_ofReal (chance_nonneg _ _), add_comm] at s1
  refine s1.trans ((add_le_add_right s2 _).trans_eq ?_)
  rw [gain_pow (by positivity) (by positivity) (by linarith)]
  simp only [bound, coreTerm, Three.Λs, Three.εcut, keyTerm, targetTerm, ε₃]
  congr 3
  · ring
  · ring
theorem stock : Stock := fun _ _ _ h => by rw [keyTerm, h]; rfl
end Glaze.Committees
