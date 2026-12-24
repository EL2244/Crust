import LargeTables.Statement.Programs.Many
import LargeTables.Proof.Join.Runs.Deployed

/-! # The joined bound for many runs, and the bound in numbers -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame Joining Figures
open LargeTables.Wire (translate)
open MoulinCores (bits smoothFactor)
open MoulinCores.Join (bits_pos bits_ofNat bits_add)

/-- One run, from the functionality to the end term. -/
theorem oneRun (over' : OverRuns) (wire : Wire.Translates) (calls : Wire.TranslatorCalls) {p : Profile} {F : Frame p} {X : F.Rules} {d : Chains}
    {C C' : Finset p.Party} {Q : ℕ} (R : F.Runner) {h h' n m e l : ℕ} (J : Setup F X C C') (fit : MoulinTables.ChainsFit d) (dev : p.dev = devs d)
    (cap : Q ≤ 2 ^ 65) (c₁ : R.Calls h h' n m) (c₂ : Runner.Counts R e l) :
    let m' := F.moves n m; let B := moving roundings (translate C Q C' (toWire C C' Q X false R))
    B.Calls h (17 * m') m' ∧ onRuns C C' Q X false (drawn d) R ≤ F.keyTerm (e * (l + 1) + n + m) m + (1 + bits 14) * (2 * (h' + m') * p.luck +
      Real.exp (Q * p.N * bits 88.4) * (p.floor Q h (17 * m') m' + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C Q B h (17 * m') ^ (1 - 1 / 256 : ℝ))) := by
  intro m' B
  obtain ⟨a₂, c₃⟩ := over' p F X C C' Q false (drawn d) _ h h' n m _ _ J c₁ c₂
  set A := toWire C C' Q X false R
  have a₃ := wire p F.rings C C' Q Unit (drawn d) (beside (pure ())) (fun _ => A) h h' m' J.profile J.frame.messages J.sets.1 J.sets.2 fun _ => c₃
  have c₄ := calls p F.rings C C' Q _ A h h' m' c₃
  have under : Under p.dev (drawn d) roundings (Real.exp (bits 88.4)) :=
    dev ▸ Signer.noise d fit (dev ▸ (three_le J.profile).1) (dev ▸ (three_le J.profile).2)
  have a₄ := ((Signer.shown p Unit C Q).1 (drawn d) roundings _ 1 (beside (pure ())) (pure ()) (fun _ => translate C Q C' A) under
    (by rw [ENNReal.ofReal_one]; exact RatioLe.refl _)).1
  have c₅ : B.Calls h (17 * m') m' := by
    simp only [B, Signer.Sampling.moving_eq]
    exact ⟨Signer.Sampling.calls_moving _ _ (fun _ _ _ => rfl) c₄.1, Signer.Sampling.calls_moving _ _ (fun _ _ _ => rfl) c₄.2.1,
      Signer.Sampling.calls_moving _ _ (fun _ _ _ => rfl) c₄.2.2⟩
  rw [game_same C Q (B := B) (by
    simp only [B, Signer.Sampling.moving_eq]; exact (Prog.Same.sample_pure () _).via _), one_mul, ← Real.exp_nat_mul] at a₄
  have a₅ := Signer.unforgeable' p C Q B h (17 * m') m' J.profile (J.sets.2 ▸ card_le_card J.sets.1) cap c₅
  refine ⟨c₅, ?_⟩
  have a₆ := a₃.trans (add_le_add (a₄.trans (mul_le_mul_of_nonneg_left a₅ (Real.exp_pos _).le)) le_rfl)
  have a₇ := a₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a₆ (factor_pos false).le))
  simp only [Nat.cast_mul, factor, Bool.false_eq_true, if_false] at a₇
  linarith

theorem joinedAll_of (runs : AllToRuns) (each : EachRun) (over' : OverRuns) (wire : Wire.Translates) (calls : Wire.TranslatorCalls) : JoinedAll := by
  intro p F X d C C' Q k P N h h' n m J fit dev cap hN hP h₁ m' c
  obtain ⟨a₁, c₁, c₂⟩ := runs p F X C C' Q k (drawn d) P N h h' n m J hN hP
  obtain ⟨a₂, c₃⟩ := each p F X C C' Q k (drawn d) _ h h' n m _ _ c₁ c₂
  have one (i : Fin k) := oneRun over' wire calls (against C C' Q X (drawn d) i (allToRuns C C' X P)) J fit dev cap (c₃ i).1 (c₃ i).2
  refine ⟨fun i => (one i).1, a₁.trans ?_⟩
  rw [add_comm]
  refine add_le_add le_rfl (a₂.trans (sum_le_sum fun i _ => (one i).2.trans_eq ?_))
  rw [show ((N.hashes + 2 * N.steps) * (F.top + 3 + 1) + 2 * m) * (F.top + 3 + 1) + n + (m + n) = c by simp only [c]; ring]
  rfl

set_option exponentiation.threshold 600 in
theorem key_le' {p : Profile} {F : Frame p} (s : F.Sized) {c m : ℕ} (hc : c ≤ 9386 * 2 ^ 128) (hm : m ≤ 2 ^ 128) : F.keyTerm c m ≤ 0.6 / 2 ^ 121 := by
  obtain ⟨dg, mac, -⟩ := s
  have c' : (c : ℝ) ≤ 9386 * 2 ^ 128 := by exact_mod_cast hc
  have m' : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  rw [keyTerm, dg, mac, bits_ofNat 263, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := 9386 * 2 ^ 128 * (1 / 2 ^ 263) + 2 ^ 128 / 2 ^ 256 + 3 * (9386 * 2 ^ 128 : ℝ) ^ 2 / 2 ^ 512) ?_ (by norm_num)
  gcongr
set_option exponentiation.threshold 600 in
theorem floor_le' {p : Profile} {F : Frame p} (s : F.Sized) {Q h m : ℕ} (hh : h ≤ 545 * 2 ^ 128) (hm : m ≤ 2 ^ 128) :
    p.floor Q h (17 * m) m ≤ 0.02 / 2 ^ 121 + Q * bits 165 := by
  have h' : (h : ℝ) ≤ 545 * 2 ^ 128 := by exact_mod_cast hh
  have m' : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  have e : 2 * Q * bits 166 = Q * bits 165 := by rw [show (166 : ℝ) = 165 + (1 : ℕ) by norm_num, bits_add]; ring
  simp only [Profile.floor, Profile.luck, e, s.2.2.1]
  refine add_le_add ?_ le_rfl
  rw [bits_ofNat 217, bits_ofNat 299, bits_ofNat 490]
  push_cast
  refine le_trans (b := 1 / 2 ^ 217 + 1 / 2 ^ 299 + (545 * 2 ^ 128 + 2 ^ 18 * (17 * 2 ^ 128 + 1)) * (17 * 2 ^ 128 + 1) * (1 / 2 ^ 490) +
    (2 ^ 128 : ℝ) * (1 / 2 ^ 256)) ?_ (by norm_num)
  gcongr
  norm_num

set_option exponentiation.threshold 600 in
theorem deployedAll_of (joined : JoinedAll) : DeployedAll := by
  intro p F X d C C' Q k P N h h' n m a J s fit dev cap hN hP c₁ c₂ c₃ c₄ c₅ c₇
  refine ⟨(joined p F X d C C' Q k P N h h' n m J fit dev cap hN hP).1, ?_⟩
  have j := (joined p F X d C C' Q k P N h h' n m J fit dev cap hN hP).2
  set m' := F.moves n (m + n)
  have hm : m + n ≤ 2 ^ 128 := le_trans (by simp only [m', moves]; omega) c₇
  have g := engine_le J.profile.sizes.1 s c₁ c₂ c₃
  have kk : F.keyTerm (((N.hashes + 2 * N.steps) * (F.top + 4) + 2 * m) * (F.top + 4) + 2 * n + m) (m + n) ≤ 0.6 / 2 ^ 121 := by
    refine key_le' s ?_ (by omega)
    have t : F.top + 4 ≤ 68 := by have := s.2.2.2.2.2.2.2; omega
    have u : N.hashes + 2 * N.steps ≤ 2 * 2 ^ 128 := by simp only [Setting.Counts.calls] at c₁; omega
    have v := Nat.mul_le_mul u t
    have w : (N.hashes + 2 * N.steps) * (F.top + 4) + 2 * m ≤ 138 * 2 ^ 128 := by omega
    have := Nat.mul_le_mul w t
    omega
  have w : 2 * (h' + m' : ℝ) * p.luck ≤ 0.032 / 2 ^ 121 := by
    have a₁ : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c₅
    have a₂ : (m' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c₇
    rw [Profile.luck, s.2.2.1]; push_cast
    calc _ ≤ 2 * (2 ^ 128 + 2 ^ 128 : ℝ) * (1 / 2 ^ 256) := by gcongr; norm_num
      _ ≤ _ := by norm_num
  have q0 : 0 ≤ Q * bits 165 := by have := bits_pos 165; positivity
  refine j.trans ?_
  rw [add_assoc (bits 120), mul_sum]
  refine add_le_add (g.trans (by rw [bits_ofNat 120]; norm_num)) ?_
  rw [show (k : ℝ) * (bits 121 + 1.0001 * Q * bits 165) = ∑ _i : Fin k, (bits 121 + 1.0001 * Q * bits 165) by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul], ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  set y := endTerm C Q (reducedAt X d C C' Q P i) (h + 544 * m) (17 * m')
  have y0 : 0 ≤ y := Signer.Join.endTerm_nonneg ..
  have e : smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ) ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a)) :=
    mul_le_mul (Signer.Join.factor_le cap) (Signer.Join.power_le y0) (by positivity) (by positivity)
  have z : 0 ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a)) := by have := bits_pos a; positivity
  have last : 1.0001 * (2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a))) ≤ 2 ^ (0.191 + a / 256) * max y (bits a) := by
    refine (mul_le_mul_of_nonneg_right milli z).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have inner : Real.exp (Q * p.N * bits 88.4) * (p.floor Q (h + 544 * m) (17 * m') m' + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ)) ≤
      1.000031 * (0.02 / 2 ^ 121 + Q * bits 165 + 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a))) :=
    (mul_le_mul_of_nonneg_left (add_le_add (floor_le' s (by omega) c₇) e) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (noise_le J.profile.sizes.1 cap) (by positivity))
  have f₁ : (1 + bits 14 : ℝ) ≤ 1.000062 := factor_le false
  have outer := (mul_le_mul_of_nonneg_left (add_le_add w inner) (show (0 : ℝ) ≤ 1 + bits 14 from (factor_pos false).le)).trans
    (mul_le_mul_of_nonneg_right f₁ (by positivity))
  rw [bits_ofNat 121, mul_assoc (1.0001 : ℝ)]
  generalize 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a)) = Z at *
  generalize Q * bits 165 = W at *
  have u : (0 : ℝ) < 1 / 2 ^ 121 := by positivity
  rw [div_eq_mul_one_div] at kk
  rw [div_eq_mul_one_div 0.032, div_eq_mul_one_div 0.02] at outer
  clear w inner e g j
  generalize (1 : ℝ) / 2 ^ 121 = U at *
  linarith

end LargeTables.Run
