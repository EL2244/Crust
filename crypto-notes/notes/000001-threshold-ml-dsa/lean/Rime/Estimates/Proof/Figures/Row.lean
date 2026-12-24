import Rime.Estimates.Model.Rows
import Rime.Proof.Figures.Accept
import Rime.Proof.Figures.Join
import Rime.Proof.Figures.Pick
import Rime.Proof.Figures.Samp
import Rime.Proof.Figures.Split
open Common Rime.Constants Rime.Lemmas.GaussianHints Rime.Lemmas.SampleInBall
set_option maxRecDepth 8000
noncomputable section
namespace Rime.Estimates.Figs
open Finset Shared.Games Shared.GamesRime Real Rime.Constants Rime.Lemmas.Sampler Rime.Lemmas.Hybrids.C Rime.Lemmas.Energy
open scoped ENNReal
open Rime.Lemmas.GaussianHints (mP gP dBar)
def Sides (s : Shape) : Prop := 0 < s.nom ∧ s.nom ≤ 2 ^ 60 ∧ 0 < s.lam ∧ s.lam ≤ 64 ∧ 0 < s.off + 4 * s.lam * 2 ^ 30
def Range (ρ : Rime.Row) : Prop := let w : ℤ := 49 * 2 ^ ρ.nb
  2 * ρ.L * (1280 * (bound (32 * ρ.V) 1 * w) + 8 * (1536 * (bound ρ.V 1 * w))) + (1280 * (w * w) + 2 * (1536 * (w * w))) + ρ.lnMZ < 2 ^ 58
def Divides (ρ : Rime.Row) : Prop := ρ.L < q ∧ ∀ k ≤ ρ.t, 1 ≤ k → k ≤ ρ.n - ρ.t + 1 → k ∣ ρ.L
instance (s) : Decidable (Sides s) := by unfold Sides; infer_instance
instance (ρ) : Decidable (Range ρ) := by unfold Range; infer_instance
instance (ρ) : Decidable (Divides ρ) := by unfold Divides; infer_instance
structure Fit (ρ : Row) : Prop where
  (fine : (ofRow ρ).Fine ρ.L) (Z : 2 ^ 30 ≤ ρ.Z ∧ ρ.Z ≤ 2 ^ 50) (range : Range ρ) (sides : Sides (ofRow ρ)) (divides : Divides ρ)
  (nonce : Fits (32 * ρ.V, 1) (ρ.V, 1)) (piece : FitsDist ρ.dist) (hints : ∀ v ∈ ρ.family, Fits (v.1, 1) (v.2, 1))
instance (ρ : Row) : Decidable (Fit ρ) :=
  decidable_of_iff ((ofRow ρ).Fine ρ.L ∧ (2 ^ 30 ≤ ρ.Z ∧ ρ.Z ≤ 2 ^ 50) ∧ Range ρ ∧ Sides (ofRow ρ) ∧ Divides ρ ∧
    Fits (32 * ρ.V, 1) (ρ.V, 1) ∧ FitsDist ρ.dist ∧ ∀ v ∈ ρ.family, Fits (v.1, 1) (v.2, 1))
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩, fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
theorem rows_fit : ∀ ρ ∈ rows, Fit ρ := by decide +kernel

theorem checks_of {s : Shape} (h : Sides s) {nb : ℕ} {N : Pair} (hN : Rime.keyCheck nb s.nom s.lam s.off N) :
    (∀ c, Picked c → 0 ≤ Rime.energy c N ∧ (Rime.energy c N : ℝ) ≤ s.XE * s.nom) ∧ ∑ c ∈ ball 49,
      exp (s.lam * (Rime.energy c N / s.nom)) ≤ #(ball 49) * exp (1 / 2 ^ 13 - s.off / 2 ^ 30) := by
  obtain ⟨n0, n1, l0, l1, hrow⟩ := h
  have n0' : (0 : ℝ) < s.nom := by exact_mod_cast n0
  refine ⟨fun c hc => ⟨energy_nonneg c, ?_⟩, ?_⟩
  · obtain ⟨hb, ha⟩ := (admissible_iff c).1 hc.2
    have := lemE1 (kp nb s.nom s.lam s.off) (by simpa [kp] using n0) (by simp only [kp]; exact_mod_cast n1)
      (by simpa [kp] using l0) (by simpa [kp, s65, ONE] using hrow) s65_fits.1 s65_fits.2.1
      s65_fits.2.2.1 s65_fits.2.2.2.1 s65_fits.2.2.2.2.1 s65_fits.2.2.2.2.2 (by simp [kp]) (by simp [kp])
      CUTf_nonneg _ _ (library_check hN) c hb ha
    rw [← energy_Qint] at this
    have hs : √(2 * ((2048 : ℤ) : ℝ) / ((112896 : ℤ) : ℝ)) = 64 / 336 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    simp only [kp, s65, hs, Int.cast_natCast] at this
    rw [← div_le_iff₀ n0']
    simpa [Shape.XE] using this
  · have := keycheck2_line (by exact_mod_cast n0) (by exact_mod_cast n1) (by positivity) (by exact_mod_cast l1)
      (library_check₂ l0 hrow hN)
    have hc : (0 : ℝ) < #(ball 49) := by exact_mod_cast (ball_nonempty (w := 49) (by norm_num)).card_pos
    rw [avgB, div_le_iff₀ hc] at this
    simp only [energy_Qw]
    rw [mul_comm, show 1 / 2 ^ 13 - (s.off : ℝ) / 2 ^ 30 = -(s.off / 2 ^ 30) + 1 / 2 ^ 13 by ring]
    simpa only [Int.cast_natCast] using this

theorem under_of {ρ : Rime.Row} (hZ : 2 ^ 30 ≤ ρ.Z) (hZ' : ρ.Z ≤ 2 ^ 50) (c : Challenge) (N : Pair) :
    Under (ofRow ρ) ρ.L dMasked c N (flagLaw ρ c N · true) ∧
    ∀ x, 2 * ρ.L * cross c N x + Rime.energy c N + ρ.lnMZ ≤ 0 → flagLaw ρ c N x true = 1 := by
  have cut : ∀ x, 2 * ρ.L * cross c N x + Rime.energy c N + ρ.lnMZ < 2 ^ 58 → flagLaw ρ c N x true =
      .ofReal (Rime.accProb (Rime.trials ρ.Z) (2 * ρ.L * cross c N x + Rime.energy c N + ρ.lnMZ)) := fun x h => by
    rw [← accept_chance, flagLaw]
    exact congrArg (PMF.map · _ true) (funext fun u => by simp only [acceptCut, h, decide_true, Bool.and_true])
  refine ⟨fun x => ?_, fun x h => ?_⟩
  · by_cases h : 2 * ρ.L * cross c N x + Rime.energy c N + ρ.lnMZ < 2 ^ 58
    · have := Rime.accept_claim ρ.Z hZ _ h
      simp only [cut x h]
      exact ⟨ENNReal.ofReal_le_ofReal this.2, ENNReal.ofReal_le_ofReal this.1⟩
    · have z : flagLaw ρ c N x true = 0 := by
        rw [flagLaw, show acceptCut ρ c N x = fun _ => false from funext fun u => by simp only [acceptCut, h, decide_false,
          Bool.and_false]]
        simp [PMF.map_apply]
      simp only [z]
      refine ⟨le_of_eq (ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((min_le_right _ _).trans ?_))), zero_le⟩
      push Not at h
      simp only [ofRow]
      generalize 2 * ρ.L * cross c N x + Rime.energy c N + ρ.lnMZ = E at h
      have hE : (2 : ℝ) ^ 58 ≤ E := by exact_mod_cast h
      have h1 : (0 : ℝ) < ρ.Z := by exact_mod_cast (by omega : 0 < ρ.Z)
      have h2 : (ρ.Z : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hZ'
      have h3 : -(E : ℝ) / ρ.Z ≤ (58 : ℕ) * -1 := by rw [div_le_iff₀ h1]; push_cast; nlinarith
      refine (exp_le_exp.2 h3).trans ?_
      rw [exp_nat_mul, dMasked, show (2 : ℝ) ^ (-58 : ℤ) = (1 / 2) ^ 58 by norm_num]
      exact pow_le_pow_left₀ (exp_pos _).le (by rw [exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [add_one_le_exp 1])) _
  · rw [flagLaw, show acceptCut ρ c N x = fun _ => true from funext fun u => by
      simp only [acceptCut, _root_.Rime.accept, h, decide_true, Bool.true_or, Bool.true_and, decide_eq_true_eq]; linarith]
    exact (congrArg (· true) (PMF.map_const _ true)).trans (PMF.pure_apply_self _)

theorem samp_of_support {v₁ v₂ : ℕ × ℕ} (h : Fits v₁ v₂) {x : Pair} (hx : x ∈ (sampLaw v₁ v₂).support) :
    ∃ X, gaussianSample v₁ v₂ X = some x := by
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have ne : ∃ x ∈ {x : Option Pair | x.isSome = true}, x ∈ ((unif Strings).map (gaussianSample v₁ v₂)).support := by
    by_contra hn
    have v := samp_none h.1
    have one : ((unif Strings).map (gaussianSample v₁ v₂)) none = 1 :=
      (PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun y hy => by
        cases y with
        | none => rfl
        | some y => exact absurd ⟨some y, rfl, hy⟩ hn⟩)
    rw [one, ENNReal.one_le_ofReal] at v
    exact absurd (v.trans (two_le 120 (by norm_num))) (by norm_num)
  rw [given, dif_pos ne, PMF.mem_support_filter_iff] at ho
  obtain ⟨X, -, hX⟩ := (PMF.mem_support_map_iff _ _ _).1 ho.2
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 ho.1
  exact ⟨X, hX⟩

theorem cut_of {ρ : Rime.Row} (hf : Fits (32 * ρ.V, 1) (ρ.V, 1)) (r3 : Range ρ) {N : Pair}
    (hN : Rime.keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N) {c : Challenge} (hc : Picked c) {x : Pair}
    (hx : x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support) (u) : acceptCut ρ c N x u = _root_.Rime.accept ρ.Z ρ.L ρ.lnMZ c N x u := by
  obtain ⟨X, hX⟩ := samp_of_support hf hx
  obtain ⟨⟨o, rfl⟩, -⟩ := hc
  obtain ⟨b1, b2⟩ := samp_bound (WAll.exact_all _ _ hf.2.1.1 hf.2.1.2.1 hf.2.1.2.2).2
    (WAll.exact_all _ _ hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2).2 (Option.mem_def.2 hX)
  have hr := of_decide_eq_true (Bool.and_eq_true_iff.1 hN).1
  have w1 := abs_scale_challenge o N.1 (2 ^ ρ.nb) fun i => abs_le.2 ⟨(hr.1 i).1, (hr.1 i).2.le⟩
  have w2 := abs_scale_challenge o N.2 (2 ^ ρ.nb) fun i => abs_le.2 ⟨(hr.2 i).1, (hr.2 i).2.le⟩
  have i1 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ b1 w1)
  have i2 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ b2 w2)
  have i3 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ w1 w1)
  have i4 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ w2 w2)
  have : 2 * ρ.L * cross (sampleInBall o) N x + Rime.energy (sampleInBall o) N + ρ.lnMZ < 2 ^ 58 := by
    refine lt_of_le_of_lt ?_ r3
    simp only [cross, Rime.energy, dot, sq]
    push_cast at i1 i2 i3 i4
    gcongr
  simp only [acceptCut, this, decide_true, Bool.and_true]

theorem nonce_of {V : ℕ} (h : Fits (32 * V, 1) (V, 1)) :
    moment 16384 (sampLaw (32 * V, 1) (V, 1)) (wide 1 V 0) ≤ .ofReal (exp (16383 * vector)) := by
  have := samp_moment h.1 h.2.1 h.2.2
  rw [wide_one]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] using this
theorem ok_of {s : Shape} {D : ℕ} (F : s.Fine D) : s.Ok D dMasked :=
  F.ok dMasked_le.1 (by nlinarith [F.M_le, F.one_lt_M, dMasked_le.1, dMasked_le.2])
theorem signs_of {s : Shape} {D : ℕ} (F : s.Fine D) {a : ℝ} (ha : 2 ≤ a) : 0 ≤ Constants.fR s a s.bmax ∧ 0 ≤ Constants.fF s a ∧ 0 ≤ s.M * gb s a := by
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 := dMasked_le.1; have mp := mP_nonneg F rises
  have gp := (rises s.ω a s.M _ _ F.ω_pos F.ω_lt ha M1 F.bmax_pos le_rfl).2.2.2
  have en := Shape.env_nonneg F rises ha
  refine ⟨by unfold Constants.fR Lemmas.GaussianHints.fR; rw [← ec_eq]; positivity, ?_, by unfold gb Shape.gbar; positivity⟩
  unfold Constants.fF Lemmas.GaussianHints.fF; exact div_nonneg (by positivity) (by linarith)

theorem step_of {ρ : Rime.Row} (F : (ofRow ρ).Fine ρ.L) (hZ : 2 ^ 30 ≤ ρ.Z ∧ ρ.Z ≤ 2 ^ 50) (hs : Sides (ofRow ρ)) {a : ℝ} (ha : 2 ≤ a)
    {N : Pair} (hN : Rime.keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N) :
    ∃ charge : Challenge → ℝ, (∀ c, 0 ≤ charge c ∧ charge c ≤ Constants.fR (ofRow ρ) a (ofRow ρ).bmax) ∧
    (∀ A, Constants.Good A → ∀ c, Picked c → ∀ w, let x := onCoset A (wide 1 ρ.V 0) w
      moment a (x.bind (flagLaw ρ c N)) (coin (1 / exp (ρ.lnMZ / ρ.Z))) ≤ .ofReal (1 + Constants.fF (ofRow ρ) a) ∧
      x.bind (flagLaw ρ c N) true ≠ 0 ∧ x.bind (flagLaw ρ c N) true ≤ .ofReal ((1 + (ec - 1)) / exp (ρ.lnMZ / ρ.Z)) ∧
      moment a (after x (flagLaw ρ c N) (· = true)) (onCoset A (wide 1 ρ.V (centre ρ.L c N)) w) ≤ .ofReal (1 + charge c)) ∧
    ∀ g, EvenTable g → ∀ key C, Constants.avg (pickLaw g ρ.hidden key C) (·.elim 0 fun c => .ofReal (charge c)) ≤
      .ofReal ((ofRow ρ).M * gb (ofRow ρ) a) := by
  have ok := ok_of F; have acc := fun c => under_of hZ.1 hZ.2 c N; obtain ⟨top, hf, -⟩ := signs_of F ha
  have ck := checks_of hs hN
  set s := ofRow ρ with hs
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 := dMasked_le.1
  have en := Shape.env_nonneg F rises ha
  set K := exp (2 * a * s.dbar dMasked) * ec * s.M with hK
  set R := a ^ 2 * dMasked ^ 2 * s.M * exp (s.bmax ^ 2) / 2 with hR
  have K0 : 0 ≤ K := by positivity
  have R0 : 0 ≤ R := by positivity
  refine ⟨fun c => min (Constants.fR s a s.bmax) (K * (s.env a * exp (s.lam * (Rime.energy c N / s.nom)) + R)),
    fun c => ⟨le_min top (by positivity), min_le_left _ _⟩, fun A hA c hc w => ?_, fun g hg key C => ?_⟩
  · have E := ck.1 c hc
    have hb : s.b (Rime.energy c N) ≤ s.bmax := Shape.b_mono F E.2
    obtain ⟨s1, s2, s3, s4⟩ := Constants.split A s ρ.L dMasked a c N (flagLaw ρ c N) w hA ok ha hb (acc c).1 (acc c).2
    refine ⟨s1.trans (ofReal_one_add hf).le, s2, by rwa [add_sub_cancel], ?_⟩
    rw [← ofReal_one_add (le_min top (by positivity)), ENNReal.ofReal_min, add_min]
    refine le_min (s4 _ F.bmax_pos hb le_rfl) (Shape.under_env F rises ha K0 (by exact_mod_cast E.1) E.2 fun b b0 b1 b2 =>
      (s4 b b0 b1 b2).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)))
    have r := rises s.ω a s.M b _ F.ω_pos F.ω_lt ha M1 b0 b2
    have h1 : dBar Constants.eps s.ω s.M dMasked b ≤ s.dbar dMasked := by
      unfold Shape.dbar dBar; rw [← ec_eq]; exact mul_le_mul_of_nonneg_left (by linarith [r.1]) (by positivity)
    have h2 : exp (b ^ 2) ≤ exp (s.bmax ^ 2) := exp_le_exp.2 (pow_le_pow_left₀ b0.le b2 2)
    have g0 := r.2.2.2
    unfold Lemmas.GaussianHints.fR; rw [← ec_eq, hK, hR]; gcongr
  · refine (mean_le picks hg ρ.hidden key C (fun c => s.lam * (Rime.energy c N / s.nom)) (u := K * s.env a) (R := K * R)
      (by positivity) (by positivity) (exp_pos _).le ck.2 fun c => (min_le_right _ _).trans (le_of_eq (by ring))).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hK, hR]; unfold gb Shape.gbar; ring
end Rime.Estimates.Figs
