import LargeTables.Proof.Join.Runs.Joined

/-! # The joined bound in numbers -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame
open MoulinCores (bits smoothFactor)
open MoulinCores.Join (bits_pos bits_ofNat bits_add)

namespace Figures
variable {p : Profile} {F : Frame p}
set_option exponentiation.threshold 600 in
theorem engine_le (n : p.N ≤ 256) (s : F.Sized) {N : Setting.Counts} (c : N.calls ≤ 2 ^ 128) (a : N.salts ≤ 2 ^ 128) (b : N.names ≤ 2 ^ 128) :
    F.setting.bound N F.load ≤ 0.88 / 2 ^ 120 := by
  obtain ⟨dg, mac, -, r₁, r₂, r₃, r₄, -⟩ := s
  have all : N.all F.setting ≤ 258 * 2 ^ 128 := by
    have : 1 + Fintype.card F.setting.H ≤ 257 := by rw [show Fintype.card F.setting.H = p.N from Fintype.card_fin _]; omega
    have := Nat.mul_le_mul this c
    rw [Setting.Counts.all]; omega
  have st : N.steps ≤ 2 ^ 128 := le_trans (Nat.le_add_left ..) c
  have all' : (N.all F.setting : ℝ) ≤ 258 * 2 ^ 128 := by exact_mod_cast all
  have c' : (N.calls : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c
  have st' : (N.steps : ℝ) ≤ 2 ^ 128 := by exact_mod_cast st
  have b' : (N.names : ℝ) ≤ 2 ^ 128 := by exact_mod_cast b
  have dg' : (Fintype.card F.setting.Dg : ℝ) = 2 ^ 512 := by exact_mod_cast dg
  have mac' : (Fintype.card F.setting.Mac : ℝ) = 2 ^ 256 := by exact_mod_cast mac
  have ld : F.load = 1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 8380417 ^ 11 := by
    rw [Frame.load, r₁, r₂, r₃, r₄, max_self]; norm_num [Common.q]
  have sp : F.setting.spare = 1 / 2 ^ 256 := by
    rw [Setting.spare, show (univ.filter fun ρ : Rg => Nonempty (F.setting.Further ρ)) = {.long} from eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨mem_univ _, ⟨(.squares, F.base, F.lane F.first .long)⟩⟩, fun ρ h => by obtain ⟨e⟩ := (mem_filter.1 h).2; cases ρ <;> first | rfl | exact e.elim⟩,
      sum_singleton]
    exact congrArg (1 / ·) (by exact_mod_cast r₃)
  rw [Setting.bound, dg', mac', ld, sp]
  refine le_trans (b := 3 * (258 * 2 ^ 128 : ℝ) ^ 2 / 2 ^ 512 + (2 ^ 128 + 2 ^ 128) / 2 ^ 256 +
    2 ^ 128 * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 8380417 ^ 11)) + 2 ^ 128 * (5 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 8380417 ^ 11)) +
    2 ^ 128 * (28 * (1 / 2 ^ 256))) ?_ (by norm_num)
  gcongr
set_option exponentiation.threshold 600 in
theorem key_le (s : F.Sized) {c m : ℕ} (hc : c ≤ 138 * 2 ^ 128) (hm : m ≤ 2 ^ 128) : F.keyTerm c m ≤ 0.02 / 2 ^ 120 := by
  obtain ⟨dg, mac, -⟩ := s
  have c' : (c : ℝ) ≤ 138 * 2 ^ 128 := by exact_mod_cast hc
  have m' : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  rw [keyTerm, dg, mac, bits_ofNat 263, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := 138 * 2 ^ 128 * (1 / 2 ^ 263) + 2 ^ 128 / 2 ^ 256 + 3 * (138 * 2 ^ 128 : ℝ) ^ 2 / 2 ^ 512) ?_ (by norm_num)
  gcongr
set_option exponentiation.threshold 600 in
theorem floor_le (s : F.Sized) {Q h m : ℕ} (hh : h ≤ 2 ^ 128) (hm : m ≤ 2 ^ 128) : p.floor Q h (17 * m) m ≤ 0.01 / 2 ^ 120 + Q * bits 165 := by
  have h' : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have m' : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  have e : 2 * Q * bits 166 = Q * bits 165 := by rw [show (166 : ℝ) = 165 + (1 : ℕ) by norm_num, bits_add]; ring
  simp only [Profile.floor, Profile.luck, e, s.2.2.1]
  refine add_le_add ?_ le_rfl
  rw [bits_ofNat 217, bits_ofNat 299, bits_ofNat 490]
  push_cast
  refine le_trans (b := 1 / 2 ^ 217 + 1 / 2 ^ 299 + (2 ^ 128 + 2 ^ 18 * (17 * 2 ^ 128 + 1)) * (17 * 2 ^ 128 + 1) * (1 / 2 ^ 490) +
    (2 ^ 128 : ℝ) * (1 / 2 ^ 256)) ?_ (by norm_num)
  gcongr
  norm_num
theorem noise_le (n : p.N ≤ 256) {Q : ℕ} (hQ : Q ≤ 2 ^ 65) : Real.exp (Q * p.N * bits 88.4) ≤ 1.000031 := by
  have Q' : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have b : bits 88.4 ≤ 1 / 2 ^ 88 := by
    rw [show (88.4 : ℝ) = 0.4 + (88 : ℕ) by norm_num, bits_add]
    gcongr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have b0 := bits_pos 88.4
  have x : Q * p.N * bits 88.4 ≤ 0.0000306 := by
    calc _ ≤ 2 ^ 65 * ((256 : ℕ) : ℝ) * (1 / 2 ^ 88) := by gcongr
      _ ≤ _ := by norm_num
  refine (Real.exp_le_exp.2 x).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
theorem factor_le (dealer : Bool) : factor dealer ≤ 1.000062 := by
  unfold factor; split
  · norm_num
  · rw [bits_ofNat 14]; norm_num
theorem milli : (1.0001 : ℝ) ≤ 2 ^ (0.001 : ℝ) := by
  rw [Real.rpow_def_of_pos two_pos]
  have := Real.log_two_gt_d9
  have := Real.add_one_le_exp (Real.log 2 * 0.001)
  linarith
end Figures
open Figures

set_option exponentiation.threshold 600 in
theorem deployed_of (joined : Joined) : Deployed := by
  intro p F X d C C' Q dealer P N h h' n m a J s fit dev cap hN hP c₁ c₂ c₃ c₄ c₅ c₆ c₇
  refine ⟨(joined p F X d C C' Q dealer P N h h' n m J fit dev cap hN hP).1, ?_⟩
  have j := (joined p F X d C C' Q dealer P N h h' n m J fit dev cap hN hP).2
  set m' := F.moves n m
  set y := endTerm C Q (reduced X C C' Q dealer P) h (17 * m')
  have y0 : 0 ≤ y := Signer.Join.endTerm_nonneg ..
  have hm : m ≤ 2 ^ 128 := le_trans (by simp only [m', moves]; omega) c₇
  have k : (if dealer then 0 else F.keyTerm ((N.hashes + 2 * N.steps) * (F.top + 4) + n + m) m) ≤ 0.02 / 2 ^ 120 := by
    split
    · positivity
    · refine key_le s ?_ hm
      have t : F.top + 4 ≤ 68 := by have := s.2.2.2.2.2.2.2; omega
      have u : N.hashes + 2 * N.steps ≤ 2 * 2 ^ 128 := by simp only [Setting.Counts.calls] at c₁; omega
      have := Nat.mul_le_mul u t
      omega
  have w : 2 * (h' + m' : ℝ) * p.luck ≤ 0.016 / 2 ^ 120 := by
    have a₁ : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c₅
    have a₂ : (m' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c₇
    rw [Profile.luck, s.2.2.1]; push_cast
    calc _ ≤ 2 * (2 ^ 128 + 2 ^ 128 : ℝ) * (1 / 2 ^ 256) := by gcongr; norm_num
      _ ≤ _ := by norm_num
  have e : smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ) ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a)) :=
    mul_le_mul (Signer.Join.factor_le cap) (Signer.Join.power_le y0) (by positivity) (by positivity)
  have z : 0 ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a)) := by have := bits_pos a; positivity
  have last : 1.0001 * (2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a))) ≤ 2 ^ (0.191 + a / 256) * max y (bits a) := by
    refine (mul_le_mul_of_nonneg_right milli z).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have q0 : 0 ≤ Q * bits 165 := by have := bits_pos 165; positivity
  have inner : Real.exp (Q * p.N * bits 88.4) * (p.floor Q h (17 * m') m' + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ)) ≤
      1.000031 * (0.01 / 2 ^ 120 + Q * bits 165 + 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a))) :=
    (mul_le_mul_of_nonneg_left (add_le_add (floor_le s c₄ c₇) e) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (noise_le J.profile.sizes.1 cap) (by positivity))
  have outer := (mul_le_mul_of_nonneg_left (add_le_add w inner) (Joining.factor_pos dealer).le).trans
    (mul_le_mul_of_nonneg_right (factor_le dealer) (by positivity))
  have g := engine_le J.profile.sizes.1 s c₁ c₂ c₃
  rw [bits_ofNat 120, mul_assoc (1.0001 : ℝ)]
  generalize 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max y (bits a)) = Z at *
  generalize Q * bits 165 = W at *
  have u : (0 : ℝ) < 1 / 2 ^ 120 := by positivity
  rw [div_eq_mul_one_div] at k g
  rw [div_eq_mul_one_div 0.016, div_eq_mul_one_div 0.01] at outer
  clear w inner e
  generalize (1 : ℝ) / 2 ^ 120 = U at *
  linarith

end LargeTables.Run
