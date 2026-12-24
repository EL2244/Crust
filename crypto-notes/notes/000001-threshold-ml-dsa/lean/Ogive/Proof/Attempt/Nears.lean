import Ogive.Proof.Plan.AttemptForms
import RimeCapped.Proof.Basics
import AllLive.Proof.Facts.Table
import AllLive.Proof.Facts.Rate
import Common.Tools.Renyi
/-! # Three signers: the sampled laws lie near the exact ones -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (Good)
open AllLive (Filter)
open AllLive.Proof (choose_filter filterRate)
variable {D : Draws} {ρ : Row} {δp δn : ℝ}

theorem Draws.Near.kept (N : D.Near ρ δp δn) (A : Mat) : (Option.isSome <$> (D.nonce A <$> D.coins)) true ≠ 0 := by
  obtain ⟨x, hx, h⟩ := (N.short A).1
  exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩, h⟩
theorem Draws.Near.drawn (N : D.Near ρ δp δn) {A y} (hy : y ∈ (D.nonceLaw A).support) : ∃ x, D.nonce A x = some y :=
  let ⟨x, _, e⟩ := (PMF.mem_support_map_iff ..).1 ((RimeCapped.mem_sure (N.kept A)).1 hy); ⟨x, e⟩
theorem Core.Picked.filter {c} (h : Core.Picked ρ .three c) : ∃ o, c = sampleInBall o ∧ Filter c := by
  obtain ⟨t, C, o, j, hj, e⟩ := h
  refine ⟨o j, e, ?_⟩
  rw [e]; exact choose_filter (c := fun j => sampleInBall (o j)) hj
theorem exists_filter : ∃ o, Filter (sampleInBall o) := by
  by_contra h
  have := AllLive.Proof.Tab.stream filterRate
  rw [(mean_ind_eq_zero _ _).2 fun o _ e => h ⟨o, e⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  norm_num at this
theorem passes_zero (h : 1183 ^ 2 < ρ.V) : ρ.Passes 0 := by
  have : (1183 : ℤ) ^ 2 < ρ.V := by exact_mod_cast h
  have e (l) (d) : Rime.times (part (0 : Vec 5 ℤ) l) (Rime.conj (part (0 : Vec 5 ℤ) l)) d = 0 := by simp [Rime.times, part]
  have e' (l) (d) : Rime.times (part (0 : Vec 6 ℤ) l) (Rime.conj (part (0 : Vec 6 ℤ) l)) d = 0 := by simp [Rime.times, part]
  simp only [Row.Passes, Prod.fst_zero, Prod.snd_zero, e, e', sum_const_zero, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  exact ⟨mul_nonneg (by positivity) (by linarith), sq_nonneg _⟩
theorem Three.Near.count_nonneg {Γ : Setting} {κ δ} (F : Three.Fit Γ.ρ κ) (N : Three.Near Γ δ) : 0 ≤ δ.count := by
  obtain ⟨o, ho⟩ := exists_filter
  obtain ⟨x, -, h⟩ := (N.1.short 0).1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  exact (N.2.1.count.2 0 x y o 0 hy ho (passes_zero F.wide)).1

theorem Three.nears : Three.Nears := by
  intro Γ κ δ F N
  have c0 := N.count_nonneg F
  refine ⟨⟨N.1.piece.1, rfl, N.1.piece.2⟩, fun k => (card_le_univ _).trans (Fintype.card_fin 3).le, N.1.nonce, by positivity,
    fun A r s k x c y hA ck pk hy => ⟨by positivity, ?_⟩⟩
  have a1 : (1 : ℝ) < 2 ^ 14 := by norm_num
  obtain ⟨o, rfl, ho⟩ := pk.filter
  dsimp only [Three.sampled, Three.exact, Three.laws]
  split_ifs
  · refine (renyi_bind_left a1 _ _ _).trans ((renyi_each_pow a1 3 (r := .ofReal (exp ((2 ^ 14 - 1) * δ.count))) fun g => ?_).trans_eq ?_)
    · split_ifs with h
      · obtain ⟨z, hz⟩ := N.1.drawn (hy g (mem_filter.2 ⟨mem_univ _, h⟩))
        exact (N.2.1.count.2 A z _ o _ hz ho (ck k.1 k.2 g)).2
      · rw [renyi_self a1]; exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
    · rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; congr 2; push_cast; ring
  · rw [renyi_self a1]; exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
end Ogive
