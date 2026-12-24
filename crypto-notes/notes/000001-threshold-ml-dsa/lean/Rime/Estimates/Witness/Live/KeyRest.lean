import Rime.Estimates.Model.Signing
import Rime.Estimates.Witness.Live.Check
import Rime.Estimates.Witness.Live.World
open Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Lemmas.Sampler
attribute [local irreducible] keyCheck gaussianSample
variable (ρ : Row)
def Noisy (a : ℕ) : Prop := (Peak ρ.u1 (ladder ρ.u1 1) a ∧ Peak ρ.u2 (ladder ρ.u2 1) a) ∧
  ∀ o ∈ ρ.own, Peak o.1 (ladder o.1 1) a ∧ Peak o.2.1 (ladder o.2.1 1) a
def Levels : Prop := Level (lad₁ ρ) (lad₂ ρ) (ladder ρ.u1 1) (ladder ρ.u2 1) ∧
  ∀ o ∈ ρ.own, Level (lad₁ ρ) (lad₂ ρ) (ladder o.1 1) (ladder o.2.1 1)
instance : Decidable (Levels ρ) := by unfold Levels; infer_instance
def rest₁ (a : ℕ) : ℤ := -(sum₁ ρ a / 2 ^ 16)
def rest₂ (a : ℕ) : ℤ := -(sum₂ ρ a / 2 ^ 16)
def Noised : Prop := Hinted ρ ∧ Levels ρ ∧ Noisy ρ 1 ∧ Checks ρ.nb ρ.nom ρ.tilt ρ.off (rest₁ ρ 1) (rest₂ ρ 1)
def Bare : Prop := ρ.own = none ∧ ρ.u1 = 0 ∧ ρ.u2 = 0
instance : Decidable (Bare ρ) := by unfold Bare; infer_instance
def Good : Prop := Drawn ρ.dist ∧ Zeroes (nonceWidth ρ).1 (nonceWidth ρ).2 ∧
  (1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 99 ∧ ρ.off + ρ.tilt + 1176 ≤ 0) ∧ (Noised ρ ∨ Bare ρ)
def Harsh : Prop := Noisy ρ (big ρ) ∧ ¬ Checks ρ.nb ρ.nom ρ.tilt ρ.off (rest₁ ρ (big ρ)) (rest₂ ρ (big ρ))
variable {ρ}
theorem samp_noise (f : Levels ρ) {a b} (ha : Noisy ρ a) (hb : Noisy ρ b) {i j : Fin ρ.n} {v}
    (h : ρ.noise i j = some v) : gaussianSample (v.1, 1) (v.2, 1) (peakStr (lad₁ ρ) (lad₂ ρ) a b) =
      some (mono₃ (peak v.1 a) (peak v.2 a) (peak v.2 b)) := by
  unfold Row.noise at h
  split at h
  · obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact samp_peak (f.2 o e) (ha.2 o e).1 (ha.2 o e).2 (hb.2 o e).2
  · split at h
    · cases h
    · cases h; exact samp_peak f.1 ha.1.1 ha.1.2 hb.1.2
theorem sum_weight (i : Fin ρ.n) (S : Finset (Fin ρ.n)) (hi : i ∈ S) (c : #S = ρ.t) :
    ∑ j ∈ univ.erase i, ρ.weight i j S = total ρ := by
  refine Nat.add_left_cancel (n := ρ.weight i i S) ?_
  rw [add_sum_erase univ (fun j => ρ.weight i j S) (mem_univ i), ← sum_add_sum_compl S, ← add_sum_erase S _ hi, total,
    sum_congr rfl (g := fun _ => ρ.inside) fun j hj => by
      rw [Row.weight, if_neg (ne_of_mem_erase hj), if_pos (mem_of_mem_erase hj)],
    sum_congr (s₁ := Sᶜ) rfl (g := fun _ => ρ.outside) fun j hj => by
      rw [Row.weight, if_neg fun e : j = i => mem_compl.1 hj (e ▸ hi), if_neg (mem_compl.1 hj)]]
  simp [card_erase_of_mem hi, card_compl, c, add_assoc]
variable {W : World ρ.n} (hh : Hinted ρ) (f : Levels ρ) {a : ℕ} (ha : Noisy ρ a) (a₀ : a ≠ 0)
include f ha a₀
theorem hint_peak (i j : Fin ρ.n) : estimate (W := W) i (fun _ => 0) (fun _ => peakStr (lad₁ ρ) (lad₂ ρ) a a) j =
    some ((ρ.noise i j).elim 0 fun v => mono (peak v.1 a) (peak v.2 a)) := by
  unfold estimate
  cases e : ρ.noise i j with
  | none => rfl
  | some v =>
    simp [noiseOf, samp_noise f ha ha e, mono₃_same]
include hh
theorem rest_peak (i : Fin ρ.n) (S : SignerSet (Masked.setting ρ W)) (hi : i ∈ S.1) :
    Masked.rest (W := W) i (fun _ => 0) (fun _ => peakStr (lad₁ ρ) (lad₂ ρ) a a) S = mono (rest₁ ρ a) (rest₂ ρ a) := by
  have e : ∑ j, ρ.weight i j S.1 • ((ρ.noise i j).elim 0 fun v => mono (peak v.1 a) (peak v.2 a)) =
      mono (sum₁ ρ a) (sum₂ ρ a) := by
    rw [← add_sum_erase univ _ (mem_univ i), sum_congr rfl (g := fun j => ρ.weight i j S.1 • mono (peak ρ.u1 a) (peak ρ.u2 a))
      fun j hj => by
        have n := ne_of_mem_erase hj; have := hh i j
        rw [Row.noise, if_neg n] at this ⊢
        split_ifs at this ⊢
        · cases this
        · rfl, ← sum_smul, sum_weight i S.1 hi S.2]
    cases o : ρ.own <;> refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases c : k.val % 256 = 0 <;>
      simp [mono, sum₁, sum₂, Row.noise, Row.weight, o, c]
  simp only [Masked.rest, shareOf_zero, hint_peak f ha a₀, Option.getD_some, Row.guess, e]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases c : k.val % 256 = 0 <;> simp [mono, rest₁, rest₂, c]
theorem ready_peak (i : Fin ρ.n) (h₁ : 1 ≤ ρ.t) (h₂ : ρ.t ≤ ρ.n) :
    Masked.ready (W := W) i (fun _ => 0) (fun _ => peakStr (lad₁ ρ) (lad₂ ρ) a a) = true ↔
      Checks ρ.nb ρ.nom ρ.tilt ρ.off (rest₁ ρ a) (rest₂ ρ a) := by
  obtain ⟨S, s, -, c⟩ := exists_subsuperset_card_eq (subset_univ {i}) (n := ρ.t) (by simpa using h₁) (by simpa using h₂)
  rw [Masked.ready, decide_eq_true_eq, ← keyCheck_mono]
  refine ⟨fun h => rest_peak (W := W) hh f ha a₀ i ⟨S, c⟩ (s (mem_singleton_self i)) ▸ h.2 _ (s (mem_singleton_self i)),
    fun h => ⟨fun j => by rw [hint_peak f ha a₀]; rfl, fun S hi => by rw [rest_peak hh f ha a₀ i S hi]; exact h⟩⟩
omit hh f ha a₀
theorem noiseStr_zero : noiseStr ρ 0 = peakStr (lad₁ ρ) (lad₂ ρ) 1 1 := by simp [noiseStr, index]
theorem Bare.hint (h : Bare ρ) (i E X j) : estimate (W := W) i E X j = some 0 := by
  have : ρ.noise i j = none := by simp [Row.noise, h.1, h.2.1, h.2.2]
  rw [estimate, this]; rfl
theorem Good.ready (h : Good ρ) (i : Fin ρ.n) : Masked.ready (W := W) i (fun _ => 0) (fun _ => noiseStr ρ 0) = true := by
  obtain n | b := h.2.2.2
  · rw [noiseStr_zero]
    exact (ready_peak n.1 n.2.1 n.2.2.1 one_ne_zero i h.2.2.1.1 h.2.2.1.2.1).2 n.2.2.2
  · refine decide_eq_true ⟨fun j => by rw [b.hint]; rfl, fun S _ => ?_⟩
    have : Masked.rest (W := W) i (fun _ => 0) (fun _ => noiseStr ρ 0) S = 0 := by
      simp only [Masked.rest, shareOf_zero, b.hint, Option.getD_some, Row.guess, smul_zero, sum_const_zero]
      exact Prod.ext (funext fun k => by simp) (funext fun k => by simp)
    rw [this]; exact check_zero _ _ _ _ h.2.2.1.2.2.2
theorem Good.fit (h : Good ρ) (C hs coin) : (rowToy ρ C hs (rowF ρ coin)).Fit :=
  ⟨fun K lab => (by rw [use_piece]; exact draw_pieceStr h.1), fun _ _ _ => use_id .., h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1,
    fun _ _ => rfl, check_zero _ _ _ _ h.2.2.1.2.2.2⟩
end Rime.Estimates.Live
