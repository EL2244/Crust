import Ml87.Glaze.Centred.JointTest.Proof.Close
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Ml87.Glaze.Common.KeyOnly.Proof.Swap
import Ml87.Glaze.Common.Ladder.Proof.ForgerySpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Glaze.Common.Regularity.Proof.Plan
import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Regularity.Proof.MeanIdeal
import Ml87.Glaze.Common.Regularity.Proof.CellsBall
import Ml87.Glaze.Common.Tools.Verify
import Ml87.Glaze.Common.KeyOnly.Proof.Stages
import Ml87.Glaze.Common.KeyOnly.Proof.UnguardedSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Top
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.Hops.Proof.PassMeets
import Ml87.Glaze.Common.Ladder.Proof.Each
import Ml87.Glaze.Common.LowBits.Proof.Prog
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Regularity.Proof.CellsRound
import Ml87.Glaze.Common.KeyOnly.Proof.Unguarded
import Ml87.Glaze.Common.Ladder.Proof.Forgery
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Common.KeyOnly.Proof.Halves
import Ml87.Glaze.Common.Ladder.Proof.Law
import Ml87.Glaze.Common.KeyOnly.Proof.Wrap
import Ml87.Glaze.Common.KeyOnly.Proof.Varying
import Ml87.Glaze.Common.KeyOnly.Proof.HalvesSpec
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Centred.JointTest.Proof.Forges` at the constants of ML-DSA-87.
/-! # Forgery reduces to key-only forgery: the mean over the dealer's data -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test Units
open Finset hiding image
open scoped ENNReal
section One
variable {F : Signer} {C : Caps} (A : Forger F)
/-- The game beside the simulator, at one key. -/
def beside (k : Key) : P Prop := do
  let ((msg, s), _, l, T) ← A.serve (simHost F k.pub) (F.simStart, [], fun _ => none)
  pure ((← accepts (read T) 75 k.pub.pk msg s) ∧ msg ∉ l)
/-- At one good key, the game that opens every attempt lies under a line in the game beside the simulator. -/
theorem one_key {good : Key → Prop} {Φ : ℝ → ℝ} {k : Key} {w q m : ℕ} {c d : ℝ} (hF : F.key = .pure k) (hk : good k)
    (fresh : Fresh F C good) (close : Close F C good Φ) (hε : 0 ≤ C.ε) (light : Light F w) (calls : Law.Calls Sum.isLeft A q)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) m) (hc : 0 ≤ c) (hd : 0 ≤ d) (line : ∀ x, 0 ≤ x → Φ x ≤ c * x + d) :
    Pr (gameAll F C A) ≤ c * Pr (beside A k) + (d + (q + (((C.m + 2) * w + 7) * (m + 2) : ℕ)) * C.Q * C.ε) := by
  have none : F.key.toOuterMeasure {k | ¬ good k} = 0 := by rw [← mean_ind, hF, mean_pure, ind_neg (not_not.2 hk)]
  have u := unguarded F C good A fresh
  have near := (halves F C (.pure k.2) A (.counted q) m w hε light sends (Hop.Pass.meetsCounted _ q fun _ => calls)).1
  simp only [Near, Gains.counted, add_zero, Nat.cast_one, one_mul] at near
  have near := (Real.sqrt_le_sqrt_iff (add_nonneg (show 0 ≤ Pr _ from ENNReal.toReal_nonneg) (by positivity))).1 near
  have h := lift_real (key := F.key) (good := good) (p := written F C A) (p₁ := beside A k) (p₂ := pure False) (p₃ := pure False)
    hc zero_le_one hd fun g => by
      have h := (close (fun ct => g (List.ofFn ct)) k (KeyOnly.around g F k.pub.pk A) hk).trans (line _ ENNReal.toReal_nonneg)
      rw [sim_eq] at h
      have e : fixed (V := fun _ => Out) g (beside A k) True = mean (simRun F A g k.pub) fun r => ind (wins g k.pub.pk r.1 r.2.2) := by
        simp only [beside, fixed_bind, bind_true, fixed_accepts (fixed_read g _), PMF.pure_bind, fixed_pure, pure_true]; rfl
      rw [fixed_written, fixed_false, add_zero, add_zero, none, add_zero, hF, mean_pure, e, ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_toReal (mean_ind_ne_top (simRun F A g k.pub) _), ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) hd]
      exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).ge.trans (ENNReal.ofReal_le_ofReal h)
  rw [KeyOnly.spoilt, none] at u
  rw [pr_false, none] at h
  simp only [ENNReal.toReal_zero] at u h
  linarith
theorem mean_ideal (s : Pair) (φ : Key → ℝ≥0∞) : mean (ideal (.pure s)) φ = mean (Common.unif (Rho × Mat)) fun a => φ (a, s) := by
  simp only [ideal, mean_bind', mean_pure, mean_pure']
/-- For one secret and a uniform matrix, a win beside the simulator is a key-only forgery or a collision. -/
theorem beside_le (s : Pair) {w q m : ℕ} (light : Light F w) (calls : Law.Calls Sum.isLeft A q)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) m) {e : ℝ} (he : ((q + (m * (4 * w) + 3) + 1 : ℕ) : ℝ) ^ 2 / 2 ^ 513 ≤ e) :
    mean (Common.unif (Rho × Mat)) (fun a => law (beside A (a, s)) (fun _ => none) True) ≤
      mean (Common.unif (Rho × Mat)) (fun a => law (toNma F A (a, image a.2 s) >>= fun r =>
        accepts call 75 (.of a (image a.2 s)) r.1 r.2) (fun _ => none) True) + .ofReal e := by
  have h := (halves F ⟨0, 0, 0⟩ (.pure s) A (.counted q) m w le_rfl light sends (Hop.Pass.meetsCounted _ q fun _ => calls)).2
  rw [← forging_eq] at h
  have e1 := mean_ideal s fun k => law (beside A k) (fun _ => none) True
  have e2 := mean_ideal s fun k => law (toNma F A k.pub >>= fun r => accepts call 75 k.pub.pk r.1 r.2) (fun _ => none) True
  refine e1.ge.trans (le_trans ?_ (add_le_add_left e2.le _))
  show law (simulated F (.pure s) A) _ True ≤ law (forging F (.pure s) A) _ True + _
  rw [← ENNReal.ofReal_toReal (law_top (simulated ..)), ← ENNReal.ofReal_toReal (law_top (forging ..)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (le_trans (by positivity) he)]
  refine ENNReal.ofReal_le_ofReal (h.trans ((add_assoc ..).le.trans (add_le_add_right (le_trans ?_ he) _)))
  simp only [Gains.counted, Nat.cast_one, one_mul]
  rw [pow_succ (2 : ℝ) 512]
  have : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = u at *
  generalize m * (4 * w) = j
  push_cast
  have : (0 : ℝ) ≤ q + j := by positivity
  field_simp
  nlinarith
end One
/-- The mean of a line over two draws, the second within a ratio of another. -/
theorem average {α β : Type} (u : PMF α) {μ μ' : PMF β} {G S X : α → β → ℝ≥0∞} {good : α → β → Prop} {c D R e : ℝ} (hc : 0 ≤ c)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (he : 0 ≤ e) (hG : ∀ a d, G a d ≤ 1) (hX : ∀ a d, X a d ≤ 1) (ratio : RatioLe (.ofReal R) μ μ')
    (one : ∀ a d, good a d → G a d ≤ .ofReal c * S a d + .ofReal D) (two : ∀ d, mean u (S · d) ≤ mean u (X · d) + .ofReal e) :
    (mean u fun a => mean μ (G a)).toReal ≤
      c * (R * ((mean u fun a => mean μ' (X a)).toReal + e)) + D + (mean u fun a => mean μ fun d => ind ¬ good a d).toReal := by
  have top : mean u (fun a => mean μ' (X a)) ≠ ⊤ := mean_ne_top _ fun a => mean_le_one _ (hX a)
  have x0 : 0 ≤ (mean u fun a => mean μ' (X a)).toReal := ENNReal.toReal_nonneg
  refine (toReal_le_add (b := .ofReal _) ENNReal.ofReal_ne_top (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_).trans
    (add_le_add_left (ENNReal.toReal_ofReal (by positivity)).le _)
  refine (mean_mono u fun a _ => mean_le_add_bad _ (hG a) fun d _ h => one a d (not_not.1 h)).trans ?_
  simp only [mean_add, mean_mul, mean_const]
  rw [ENNReal.ofReal_add (by positivity) hD, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hR, ENNReal.ofReal_add x0 he,
    ENNReal.ofReal_toReal top, mean_comm u μ', mean_comm u μ S, ← mean_add_const μ']
  gcongr
  exact (ratio.mean_le _).trans (mul_le_mul_right (mean_mono _ fun d _ => two d) _)
theorem beside_eq (T : Test) (N κ o key A k) : beside (F := T.signer κ o N key) A k = beside (F := T.bare o N) A k := by
  have : simHost (T.signer κ o N key) k.pub = simHost (T.bare o N) k.pub := by funext x s; cases x <;> rfl
  rw [beside, this]; rfl
theorem light_bare (T : Test) (N : Test.Counts) (κ : T.Known) (o) : Light (T.bare o N) (64 * (N.L + 1) + 1) :=
  ⟨fun _ x _ => by cases x <;> trivial, (light N κ o (.pure 0)).sim⟩
/-- The game that opens every attempt does not read the bound on masses. -/
theorem hostAll_eq (T : Test) (N κ o key key' k) (ε ε' : ℝ) :
    hostAll (T.signer κ o N key) ⟨N.a, 64, ε⟩ k = hostAll (T.signer κ o N key') ⟨N.a, 64, ε'⟩ k := by
  have : ∀ pk, answerAll (S := T.Latent × Pair) ⟨N.a, 64, ε⟩ pk = answerAll ⟨N.a, 64, ε'⟩ pk := fun pk => by
    funext x s; cases x <;> rfl
  funext x s; cases x
  · rfl
  · rw [hostAll, this]; rfl
theorem forges : Forges := by
  intro T good n N deal pass R A q m meets hL hR calls
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have p0 : 0 < (deal.toOuterMeasure {d | pass d}).toReal := ENNReal.toReal_nonneg.lt_of_ne fun z => by simp [← z] at hR
  have R0 : 0 < R := (mul_pos_iff_of_pos_left p0).1 (hR ▸ one_pos)
  have ratio : RatioLe (.ofReal R) (given deal pass) deal := by
    refine (ratioLe_given deal pass).mono (le_of_eq ?_)
    rw [eq_inv_of_mul_eq_one_right hR, ENNReal.ofReal_inv_of_pos p0, ENNReal.ofReal_toReal (event_ne_top _ _)]
  have sends (o) : Sends Sum.isLeft (fun _ : Unit => A o) m := fun _ => by
    convert (calls o).2 using 1; funext x; cases x <;> rfl
  set e : ℝ := (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513
  set x := keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) with hx
  have e0 : 0 < e := by positivity
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  obtain ⟨-, -, c, D, hc, hD, line, touch⟩ := tangent (stages_ok N meets hL) (y := R * (x + e)) (by positivity)
  let u := Common.unif (Rho × Mat)
  let F (d : T.Known × Pair) (key : PMF Key) := T.signer d.1 (T.seen d.1) N key
  let G (a : Rho × Mat) (d : T.Known × Pair) := law (gameAll (F d (.pure (a, d.2))) (caps n N) (A (T.seen d.1))) (fun _ => none) True
  let S (a : Rho × Mat) (d : T.Known × Pair) := law (beside (F := T.bare (T.seen d.1) N) (A (T.seen d.1)) (a, d.2)) (fun _ => none) True
  let X (a : Rho × Mat) (d : T.Known × Pair) := law (T.forger N A (T.seen d.1) (a, image a.2 d.2) >>= fun r =>
    accepts call 75 (.of a (image a.2 d.2)) r.1 r.2) (fun _ => none) True
  have f0 : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  have e1 : T.forgery N (given deal pass) A = (mean u fun a => mean (given deal pass) (G a)).toReal := by
    refine congrArg ENNReal.toReal (mean_congr u fun a _ => mean_congr _ fun d _ => ?_)
    refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe (PMF.pure_bind (a, d.2) _)) True).symm
    show law ((Prog.serve _ _ _ >>= _) >>= _) _ True = law (Prog.serve _ _ _ >>= _) _ True
    rw [hostAll_eq T N _ _ _ (.pure (a, d.2)) _ 0 (n.k / 2 ^ 7000)]
    refine (congrArg (law · _ True) (Law.bind_assoc ..)).trans ?_
    simp only [F, true_and]
    rfl
  have e2 : x = (mean u fun a => mean deal (X a)).toReal :=
    congrArg ENNReal.toReal (mean_congr u fun a _ => mean_map deal (fun d => (T.seen d.1, d.2)) _)
  have one (a d) (h : good d.1 (a, d.2)) : G a d ≤ .ofReal c * S a d + .ofReal (D + freshTerm n N q m) := by
    have := one_key (F := F d (.pure (a, d.2))) (A (T.seen d.1)) rfl h (fresh N meets _ _ _) (close N meets hL _ _)
      (div_nonneg hk (pow_nonneg zero_le_two _)) (light N _ _ _) (calls _).1 (sends _) hc hD line
    rw [beside_eq] at this
    rw [← ENNReal.ofReal_toReal (a := G a d) (law_top _), ← ENNReal.ofReal_toReal (a := S a d) (law_top _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) (add_nonneg hD f0)]
    refine ENNReal.ofReal_le_ofReal (this.trans (add_le_add_right (add_le_add_right ?_ _) _))
    simp only [caps, freshTerm, ← mul_div_assoc]
    have : ((((64 + 2) * (64 * (N.L + 1) + 1) + 7) * (m + 2) : ℕ) : ℝ) ≤ (2 ^ 13 * (N.L + 2) * (m + 2) : ℕ) :=
      Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.cast_mul (2 ^ 13 * _), Nat.cast_mul (2 ^ 13), Nat.cast_pow, Nat.cast_add N.L, Nat.cast_add m, Nat.cast_ofNat] at this
    gcongr
  have two (d) : mean u (S · d) ≤ mean u (X · d) + .ofReal e := by
    refine beside_le (F := T.bare (T.seen d.1) N) (A (T.seen d.1)) d.2 (light_bare T N d.1 _) (calls _).1 (sends _) ?_
    have : ((q + (m * (4 * (64 * (N.L + 1) + 1)) + 3) + 1 : ℕ) : ℝ) ≤ (q + 2 ^ 8 * (N.L + 2) * m + 4 : ℕ) :=
      Nat.cast_le.2 (by nlinarith)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (this.trans (le_of_eq ?_)) 2) (by positivity)
    push_cast; ring
  have := average u (G := G) (X := X) hc (add_nonneg hD f0) R0.le e0.le (fun _ _ => PMF.coe_le_one ..) (fun _ _ => PMF.coe_le_one ..)
    ratio one two
  rw [← e1, ← e2] at this
  simp only [stages, chain, Real.rpow_one, add_zero] at touch
  rw [mul_assoc _ R, spoilt]
  linarith
end JointTest.Proof
