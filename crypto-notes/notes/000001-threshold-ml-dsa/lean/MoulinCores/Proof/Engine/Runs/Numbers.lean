import MoulinCores.Statement.Engine.Numbers
import MoulinCores.Proof.Engine.Runs.Joined
import MoulinCores.Proof.Join.Figures

/-! # The joined bound in numbers -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame
set_option exponentiation.threshold 600

namespace Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {l : ℕ}
theorem perCall_le (s : (F.setting C C').Sized l) (hl : l = 256 ∨ l = 260) (a : 2 ^ 256 ≤ residues F.short.check.Λ)
    (b : 2 ^ 256 ≤ residues F.long.check.Λ) : X.profile.perCall ≤ 42 / 2 ^ 256 := by
  have one (c) (hc : c ∈ X.profile.rowed) : 1 / (residues ((F.setting C C').ring c).Λ : ℝ) ≤ 1 / 2 ^ 256 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ := by
      simp only [Rules.profile, mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact (Nat.pow_le_pow_right two_pos (by omega)).trans s.two.ge
      · exact a
      · exact b
    exact_mod_cast this
  have := sum_le_card_nsmul _ _ _ one
  have c : (#X.profile.rowed : ℝ) ≤ 3 := by exact_mod_cast card_le_three
  rw [nsmul_eq_mul] at this
  unfold Setting.Profile.perCall
  have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 1 / 2 ^ 256 by positivity)
  linarith

theorem bound_le (link : PerLink) (s : (F.setting C C').Sized l) (hl : l = 256 ∨ l = 260)
    (a : 2 ^ 256 ≤ residues F.short.check.Λ) (b : 2 ^ 256 ≤ residues F.long.check.Λ) {h'' m : ℕ} (cap : Capped X h'' m) :
    bound X.profile ⟨h'', m, m, m, 2 ^ 62⟩ (Common.q ^ 11) 1 ≤ 3 / 2 ^ 124 := by
  set M : Setting.Counts := ⟨h'', m, m, m, 2 ^ 62⟩
  have c : M.calls (F.setting C C') ≤ 2 ^ 128 := cap.1
  have all : M.all X.profile ≤ 2 ^ 162 :=
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left cap.2.2 1) c) cap.2.1).trans (by norm_num)
  have c' : (M.calls (F.setting C C') : ℝ) ≤ 2 ^ 128 := by exact_mod_cast c
  have t' : (m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast cap.2.1
  have a' : (M.all X.profile : ℝ) ≤ 2 ^ 162 := by exact_mod_cast all
  have pc := perCall_le X s hl a b
  have pl : (F.setting C C').perLink ≤ 1 / 2 ^ 190 := by
    rcases hl with rfl | rfl
    exacts [(link _).1 s, ((link _).2 s).trans (by norm_num)]
  have p0 : 0 ≤ X.profile.perCall := by unfold Setting.Profile.perCall; positivity
  have u : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) + 1 / ((Common.q ^ 11 : ℕ) : ℝ) ≤ 1 / 2 ^ 252 := by norm_num
  unfold bound
  rw [s.digest, s.mac, Nat.cast_pow 2 512, Nat.cast_ofNat]
  refine le_trans (b := 3 * (2 ^ 162 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 120 * (1 / 2 ^ 252) + 2 ^ 128 * (42 / 2 ^ 256) + 2 ^ 62 * (1 / 2 ^ 190)) ?_ (by norm_num)
  refine add_le_add (add_le_add (add_le_add (by gcongr) (mul_le_mul t' u (by positivity) (by positivity)))
    (mul_le_mul c' pc p0 (by positivity))) ?_
  show ((1 : ℕ) : ℝ) * ((2 ^ 62 : ℕ) : ℝ) * _ ≤ _
  push_cast
  linarith
end Swap

theorem numbersOnEngine (good : ProgramsGood) (engine : SeedEngine.Realizes) (link : PerLink) (overRuns : OverRuns) (calls : JoinedCalls)
    (wire : Wire.NumbersOnMessages) : NumbersOnEngine := fun p F C C' X N P l h h' h'' m a J s hl a₁ a₂ ok cap cap' hP hb => by
  intro m' all few
  have a₀ := Swap.toRuns_starts N X good engine J hP hb
  have b := overRuns p F C C' X N (through X P) _ J
  have c := wire p F.rings C C'.1 N _ _ _ _ _ a J.profile ok J.setting.within C'.2 cap cap' (calls p F C C' X N _ P h h' h'' m hP)
  have d := Swap.bound_le X link s hl a₁ a₂ all
  have e : ((h' : ℝ) + (F.perMove * m : ℕ)) * bits 252 ≤ 1 / 2 ^ 124 := by
    have : (h' : ℝ) + (F.perMove * m : ℕ) ≤ 2 ^ 128 := by exact_mod_cast few
    rw [Join.bits_ofNat 252]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have : (3 : ℝ) / 2 ^ 124 + 1 / 2 ^ 124 = bits 122 := by rw [Join.bits_ofNat 122]; norm_num
  simp only [m']
  generalize (3 : ℝ) / 2 ^ 124 = x, (1 : ℝ) / 2 ^ 124 = y, bound _ _ _ _ = z, endTerm _ _ _ _ _ = t at *
  linarith

end MoulinCores.Run
