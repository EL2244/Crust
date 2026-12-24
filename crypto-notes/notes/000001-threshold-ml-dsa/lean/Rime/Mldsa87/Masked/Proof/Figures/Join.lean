import Rime.Mldsa87.Masked.Proof.Figures.Cells
import Rime.Mldsa87.Masked.Proof.Figures.Even
import Rime.Mldsa87.Masked.Proof.Figures.Rows
import Rime.Mldsa87.Proof.Figures.Mask
import Rime.Mldsa87.Proof.Figures.Rows
import Rime.Mldsa87.Proof.Figures.Smooth
open Common Rime.Constants Rime.Lemmas.GaussianHints Rime.Lemmas.SampleInBall Rime.Mldsa87.Constants Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Constants
open Real Finset Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GaussianHints (mP gP dBar)
open Rime.Constants (rises avg_le_avg avg_add_const)
open Rime.Mldsa87.Constants (few_bad peel split flag_under samp_none samp_moment samp_bound size_sum gaussAt_zero dvd_foldl)

theorem mean_le {g : Table} (hg : EvenTable g) (hidden t C) (x : Challenge → ℝ) {u R T : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hs : ∑ c ∈ ball 60, exp (x c) ≤ #(ball 60) * T) {f : Challenge → ℝ} (hf : ∀ c, f c ≤ u * exp (x c) + R) :
    avg (pickLaw g hidden t C) (·.elim 0 fun c => .ofReal (f c)) ≤ .ofReal (8 * (1 + 2 ^ (-74 : ℤ)) * (u * T) + R) := by
  have h1 : avg (pickLaw g hidden t C) (·.elim 0 fun c => .ofReal (f c)) ≤
      avg (pickLaw g hidden t C) (fun o => o.elim 0 (fun c => .ofReal (u * exp (x c))) + .ofReal R) := avg_le_avg _ fun
    | none => zero_le
    | some c => (ENNReal.ofReal_le_ofReal (hf c)).trans ENNReal.ofReal_add_le
  rw [avg_add_const] at h1
  have h2 := (picks hg hidden t C).2.2 fun c => .ofReal (u * exp (x c))
  have h3 : (∑ c ∈ ball 60 with admissible c, ENNReal.ofReal (u * exp (x c))) / #(ball 60) ≤ .ofReal (u * T) := by
    refine ENNReal.div_le_of_le_mul ((sum_le_sum_of_subset (filter_subset _ _)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity, ← mul_sum, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hs hu])
  refine h1.trans ((add_le_add (h2.trans (mul_le_mul' le_rfl h3)) le_rfl).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add (by positivity) hR, ENNReal.ofReal_mul (p := 8 * _) (by positivity), ENNReal.ofReal_mul (p := 8) (by norm_num),
    ENNReal.ofReal_ofNat]
theorem ofReal_one_add {x : ℝ} (h : 0 ≤ x) : (1 : ℝ≥0∞) + .ofReal x = .ofReal (1 + x) := by
  rw [ENNReal.ofReal_add zero_le_one h, ENNReal.ofReal_one]
theorem Fits.high {v₁ v₂ : ℕ × ℕ} (h : Fits v₁ v₂) : 0 < v₂.2 ∧ v₂.2 ≤ 4 * v₂.1 ∧ v₂.1 ≤ 496 * 4 ^ 12 * v₂.2 :=
  Mldsa87.Constants.Fits.high h
theorem XE_eq (s : Shape) : s.XE = let m : ℝ := -s.off / (s.lam * 2 ^ 30); m + 78 / 457 * (5 - m) + 1 / 2 ^ 20 := by
  simp only [Shape.XE, Shape.xe]; push_cast; ring
theorem eps_lt : 0 ≤ eps ∧ eps < 1 := ⟨eps_pos.le, eps_le.trans_lt (by norm_num)⟩
theorem width_le {V h : ℕ} (k : ℝ) (hV : k * 941 ^ 2 ≤ V) (hh : 1 ≤ h) :
    k * (√32 * 941) ^ 2 ≤ h * (32 * V) ∧ k * 941 ^ 2 ≤ h * V := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have : (V : ℝ) ≤ h * V := le_mul_of_one_le_left (Nat.cast_nonneg V) h1
  rw [mul_pow, sq_sqrt (by norm_num)]; constructor <;> nlinarith
theorem piece_at {d : PieceDist} (h : FitsDist d) : (unif Strings).map d.draw none ≤ .ofReal void ∧
    moment 16384 d.given d.exact ≤ .ofReal (exp (16383 * vector)) := piece_of (by cases d <;> exact h)
theorem common {ρ : Row} (F : ρ.Fine) {a f m : ℝ} (ha : 2 ≤ a) (hf : 0 ≤ f) (hm : 0 ≤ m) : Core.Figures.Common
    ⟨Good, EvenTable, a, ec, deltaA, deltaE, p0, cell, vector, vector, f, m⟩ ρ.t ρ.hidden ρ.dist {ρ.V} where
  order := ha
  e := ⟨one_le_ec, ec_le.trans (by norm_num)⟩
  half := by constructor <;> (simp only [p0]; norm_num)
  signs := ⟨by change 0 ≤ deltaA; unfold deltaA; positivity, by change 0 ≤ deltaE; unfold deltaE; positivity,
    by change 0 ≤ cell; unfold cell; positivity, by change 0 ≤ vector; unfold vector; positivity,
    by change 0 ≤ vector; unfold vector; positivity, hf, hm⟩
  good := few_bad
  even := few_uneven
  flat A hA V hV h h1 m := by
    obtain rfl : V = ρ.V := hV
    have hV : (50 * 941 ^ 2 : ℝ) ≤ ρ.V := by exact_mod_cast F.2.1.1
    have w := width_le (V := ρ.V) 1 (by linarith) h1
    exact Constants.flat hA (by positivity) (by norm_num) eps_lt.1 eps_lt.2 (by linarith [w.1]) (by linarith [w.2]) m
  rate g hg key C := (picks hg ρ.hidden key C).2.1
  cell A off w1 := Cell.cells_hold A ρ.hidden ρ.t off w1
  nonce V hV := by
    obtain rfl : V = ρ.V := hV
    have f := F.2.2.2.2.1
    simpa only [wide, gaussAt_zero, Nat.cast_one, div_one, one_mul, vector, Nat.cast_mul, Nat.cast_ofNat] using
      Constants.samp_moment f.1 f.2.1 f.high
  piece := (piece_at F.2.2.2.2.2).2

theorem _root_.Rime.Mldsa87.MaskedForm.Numbers.holdsMasked : Numbers.HoldsMasked := by
  intro ρ fine a ha
  obtain ⟨-, F, k, uncut, fn, -⟩ := id fine
  set s := ofRow ρ with hs
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 := Numbers.dMasked_le.1
  have top' := rises s.ω a s.M _ _ F.ω_pos F.ω_lt ha M1 F.bmax_pos le_rfl
  have mp := top'.2.2.1; have gp := top'.2.2.2
  have en := Shape.env_nonneg F ha
  have top : 0 ≤ fR s a s.bmax := by unfold fR Lemmas.GaussianHints.fR; rw [← ec_eq]; positivity
  have hf : 0 ≤ fF s a := by
    unfold fF Lemmas.GaussianHints.fF; exact div_nonneg (by positivity) (by linarith)
  set K := exp (2 * a * s.dbar Numbers.dMasked) * ec * s.M with hK
  set R := a ^ 2 * Numbers.dMasked ^ 2 * s.M * exp (s.bmax ^ 2) / 2 with hR
  have K0 : 0 ≤ K := by positivity
  have R0 : 0 ≤ R := by positivity
  have hV : 50 * 941 ^ 2 ≤ ρ.V := F.1
  have Z0 : 2 ^ 30 ≤ ρ.Z := F.2.1
  have Z1 : ρ.Z ≤ 2 ^ 46 := F.2.2.1
  have D0 : 0 < ρ.L := Nat.pos_of_ne_zero fun z => by simp [Row.Z, z] at Z0
  have D1 : ρ.L < 2 ^ 13 := by
    by_contra n
    have : 64 * (2 ^ 13) ^ 2 * (50 * 941 ^ 2) ≤ ρ.Z := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) hV
    omega
  refine ⟨common fine ha hf (by unfold gb Shape.gbar; positivity), ⟨M1, by linarith, top⟩,
    ⟨fun j h1 h2 => dvd_foldl _ _ (.inr (List.mem_range'_1.2 ⟨h1, by omega⟩)), ?_⟩, fun N hN c hc x hx u => ?_, fun N hN => ?_,
    fun A hA h h1 m w x => ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt D0 (D1.trans (by decide))
  · obtain ⟨b1, b2⟩ := Constants.samp_bound fn.1 fn.2.1 fn.high hx
    simp only [keyCheck, Bool.and_eq_true, decide_eq_true_iff] at hN
    exact Mldsa87.Constants.cut_eq (size_sum (filt := 3042) hc.2) hN.1 b1 b2 uncut u
  · have ck : ∀ c, Picked c → 0 ≤ energy c N ∧ (energy c N : ℝ) ≤ s.XE * s.nom := fun c hc =>
      ⟨energy_nonneg c, XE_eq s ▸ energy_le k.1 k.2.1 k.2.2.1 k.2.2.2.2 hN hc.2⟩
    have line := line_le k.1 k.2.1 k.2.2.1 k.2.2.2.2 hN k.2.2.2.1
    refine ⟨fun c => min (fR s a s.bmax) (K * (s.env a * exp (s.lam * (energy c N / s.nom)) + R)),
      fun c => ⟨le_min top (by positivity), min_le_left _ _⟩, fun A hA c hc w => ?_, fun g hg key C => ?_⟩
    · have E := ck c hc
      have hb : s.b (energy c N) ≤ s.bmax := Shape.b_mono F E.2
      have U := Constants.flag_under (D := ρ.L) (L := ρ.lnMZ) Z0 (Z1.trans (by norm_num)) c N
      have sp := fun b (b0 : 0 < b) (b1 : s.b (energy c N) ≤ b) (b2 : b ≤ s.bmax) => Constants.split (a := a) (flagLaw ρ c N) w hA D0
        (lt_of_lt_of_le (by norm_num) hV) rfl F.L_pos d0 ha b0 b1 (F.dBar_le b0 b2) U.1 U.2
      obtain ⟨s1, s2, s3, s4⟩ := sp _ F.bmax_pos hb le_rfl
      refine ⟨s1.trans (ofReal_one_add hf).le, s2, by rwa [add_sub_cancel], ?_⟩
      rw [← ofReal_one_add (le_min top (by positivity)), ENNReal.ofReal_min, add_min]
      refine le_min s4 (Shape.under_env F ha K0 (by exact_mod_cast E.1) E.2 fun b b0 b1 b2 =>
        (sp b b0 b1 b2).2.2.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)))
      have r := rises s.ω a s.M b _ F.ω_pos F.ω_lt ha M1 b0 b2
      have h1 : dBar eps s.ω s.M Numbers.dMasked b ≤ s.dbar Numbers.dMasked := by
        unfold Shape.dbar dBar; rw [← ec_eq]; exact mul_le_mul_of_nonneg_left (by linarith [r.1]) (by positivity)
      have h2 : exp (b ^ 2) ≤ exp (s.bmax ^ 2) := exp_le_exp.2 (pow_le_pow_left₀ b0.le b2 2)
      have g0 := r.2.2.2
      change Lemmas.GaussianHints.fR eps s.ω a s.M Numbers.dMasked b ≤ _
      unfold Lemmas.GaussianHints.fR; rw [← ec_eq, hK, hR]; gcongr
    · refine (mean_le hg ρ.hidden key C (fun c => s.lam * (energy c N / s.nom)) (u := K * s.env a) (R := K * R)
        (by positivity) (by positivity) (exp_pos _).le line fun c => (min_le_right _ _).trans (le_of_eq (by ring))).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      change _ = s.M * gb s a
      rw [hK, hR]; unfold gb Shape.gbar; ring
  · have hV' : (50 * 941 ^ 2 : ℝ) ≤ ρ.V := by exact_mod_cast hV
    have w' := width_le (V := ρ.V) (h := 1) 2 (by linarith) le_rfl
    have := (Constants.peel hA (by positivity) (by norm_num) eps_lt.1 eps_lt.2 w'.1 w'.2 h1 m w x).1
    simp only [wide, Nat.cast_one, one_mul] at this ⊢
    exact this
theorem samples : Samples := ⟨fun _ F => ⟨Constants.samp_none F.2.2.2.2.1.1, (piece_at F.2.2.2.2.2).1⟩, by
  rw [mask_moment_eq (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (maskS_nonneg _ _ _) maskS_le _).trans (le_of_eq ?_))
  rw [← exp_nat_mul]; unfold mask; congr 1; push_cast; ring⟩
theorem claims : Claims := ⟨holdsMasked, rows_fine, samples⟩
end Rime.Mldsa87.MaskedForm.Constants
