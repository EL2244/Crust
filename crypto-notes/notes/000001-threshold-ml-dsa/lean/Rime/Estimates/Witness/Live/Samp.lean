import Rime.Estimates.Model.Functions
import Rime.Witness.Live.SampBase
open Common Rime.Live
namespace Rime.Estimates.Live
open Finset Rime.Lemmas.Sampler Rime.Live
def Zeroes (v₁ v₂ : ℕ × ℕ) : Prop := Live.Even v₁ (ladder v₁.1 v₁.2) ∧ Live.Even v₂ (ladder v₂.1 v₂.2) ∧ Flat (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2) ∧
  v₁.1 ≠ 0
instance (v₁ v₂ : ℕ × ℕ) : Decidable (Zeroes v₁ v₂) := by unfold Zeroes; infer_instance
theorem Zeroes.samp {v₁ v₂ : ℕ × ℕ} (h : Zeroes v₁ v₂) : ∃ X, gaussianSample v₁ v₂ X = some 0 := ⟨_, samp_of _ _ _ _ h.1 h.2.1 h.2.2.1⟩

def mono₃ (c₁ c₂ c₃ : ℤ) : Pair :=
  (fun k => if k.val % 256 = 0 then c₁ else 0, fun k => if k.val % 256 = 0 then (if k.val < 1280 then c₂ else c₃) else 0)
def mono (c₁ c₂ : ℤ) : Pair := (fun k => if k.val % 256 = 0 then c₁ else 0, fun k => if k.val % 256 = 0 then c₂ else 0)
theorem mono₃_same (c₁ c₂ : ℤ) : mono₃ c₁ c₂ c₂ = mono c₁ c₂ := by simp [mono₃, mono]
def peakIdx (a b g : ℕ) : ℕ := if g % 4 = 0 then (if g < 40 then a else b) else 0
def peakBits (m₁ m₂ : List ℕ) (a b p : ℕ) : Bool :=
  if p < 352 then (peakIdx a b (p % 44)).testBit (p / 44) else zeroBits m₁ m₂ p
def peakStr (m₁ m₂ : List ℕ) (a b : ℕ) : Strings := fun j =>
  if j.val < 5 then ofBits (peakBits m₁ m₂ a b) j else ofBits (zeroBits m₁ m₂) j
def Keeps (B : Blk) (a : ℕ) : Prop := magOf B a 1 0 = a ∧ (B.thr.getD a 0).fdiv (2 ^ 60) ≠ 1
instance (B : Blk) (a : ℕ) : Decidable (Keeps B a) := by unfold Keeps; infer_instance
def Peak (v : ℕ) (m : List ℕ) (a : ℕ) : Prop := a < 256 ∧ (blk v 1).m = m ∧ Keeps (blk v 1) 0 ∧ Keeps (blk v 1) a
instance (v : ℕ) (m : List ℕ) (a : ℕ) : Decidable (Peak v m a) := by unfold Peak; infer_instance
def Level (m₁ m₂ l₁ l₂ : List ℕ) : Prop := ∀ g < 44, hiOf (zeroBits m₁ m₂) g = 1 ∧
  ladSum (if g < 20 then l₁ else l₂) (ladBit (zeroBits m₁ m₂) l₁.sum g) = half (if g < 20 then l₁ else l₂)
instance (m₁ m₂ l₁ l₂ : List ℕ) : Decidable (Level m₁ m₂ l₁ l₂) := by unfold Level; infer_instance
theorem Peak.zero {v m a} (h : Peak v m a) : Peak v m 0 := ⟨by decide, h.2.1, h.2.2.1, h.2.2.1⟩

theorem bits_idx : ∀ a < 256, ((List.range 8).map fun t => if a.testBit t then 2 ^ t else 0).sum = a := by decide +kernel
theorem zero_mid (m₁ m₂ : List ℕ) (p : ℕ) (h : 440 ≤ p) (h' : p < 2289) : zeroBits m₁ m₂ p = false := by
  unfold zeroBits; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h']
theorem peak_high (m₁ m₂ a b p) (h : 352 ≤ p) : peakBits m₁ m₂ a b p = zeroBits m₁ m₂ p := if_neg (by omega)
theorem value_peak {m₁ m₂ l₁ l₂ : List ℕ} (f : Level m₁ m₂ l₁ l₂) (B₁ B₂ : Blk) (e₁ : B₁.m = l₁) (e₂ : B₂.m = l₂) (a b g : ℕ) (hg : g < 44)
    (ha : peakIdx a b g < 256) (k : Keeps (if g < 20 then B₁ else B₂) (peakIdx a b g)) :
    value (peakBits m₁ m₂ a b) B₁ B₂ g = (2 ^ (if g < 20 then l₁ else l₂).length * (peakIdx a b g : ℤ), false) := by
  obtain ⟨hi, lad⟩ := f g hg
  have i : idxOf (peakBits m₁ m₂ a b) g = peakIdx a b g := by
    refine Eq.trans ?_ (bits_idx _ ha)
    unfold idxOf bitsNat
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have := List.mem_range.1 ht
    have e : peakBits m₁ m₂ a b (44 * t + g) = (peakIdx a b g).testBit t := by
      rw [peakBits, if_pos (show 44 * t + g < 352 by omega), show (44 * t + g) % 44 = g by omega, show (44 * t + g) / 44 = t by omega]
    simp only [e]
  have h : hiOf (peakBits m₁ m₂ a b) g = 1 := by
    refine Eq.trans ?_ hi
    unfold hiOf bitsNat
    exact congrArg List.sum (List.map_congr_left fun t _ => by
      simp only [peak_high m₁ m₂ a b (396 + 44 * t + g) (by omega)])
  have l : loOf (peakBits m₁ m₂ a b) g = 0 := by
    unfold loOf
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 ht
    rw [peak_high _ _ _ _ _ (by omega), peak_high _ _ _ _ _ (by omega), peak_high _ _ _ _ _ (by omega),
      zero_mid _ _ _ (by omega) (by omega), zero_mid _ _ _ (by omega) (by omega), zero_mid _ _ _ (by omega) (by omega)]
    rfl
  have s : peakBits m₁ m₂ a b (352 + g) = false := by
    rw [peak_high _ _ _ _ _ (by omega), zeroBits, if_neg (by omega), if_pos (by omega)]
  have c : ladBit (peakBits m₁ m₂ a b) l₁.sum g = ladBit (zeroBits m₁ m₂) l₁.sum g := by
    funext r; unfold ladBit; rw [peak_high _ _ _ _ _ (by omega), peak_high _ _ _ _ _ (by omega)]
  have m : (if g < 20 then B₁ else B₂).m = if g < 20 then l₁ else l₂ := by by_cases q : g < 20 <;> simp only [q, if_true, if_false, e₁, e₂]
  have k₁ := k.1; have k₂ := k.2
  rw [← c, ← m] at lad
  rw [← m]
  unfold value
  generalize peakBits m₁ m₂ a b = X at *
  generalize peakIdx a b g = n at *
  simp only
  generalize (if g < 20 then B₁ else B₂) = B at *
  rw [i, h, l, s, e₁, lad, k₁]
  exact Prod.ext (by simp) (decide_eq_false fun e => k₂ (by exact_mod_cast e.symm))
theorem peakBits_zero (m₁ m₂ : List ℕ) : peakBits m₁ m₂ 0 0 = zeroBits m₁ m₂ := by
  funext p; unfold peakBits; split
  · rw [zeroBits, if_neg (by omega), if_pos (by omega)]; simp [peakIdx]
  · rfl
theorem bit_peakStr (m₁ m₂ : List ℕ) (a b i : ℕ) (hi : i < 64) :
    (peakStr m₁ m₂ a b).bit i = if i = 0 then peakBits m₁ m₂ a b else peakBits m₁ m₂ 0 0 := by
  have z : ∀ p, 5440 ≤ p → zeroBits m₁ m₂ p = false := fun p hp => by unfold zeroBits; exact if_pos hp
  rw [peakBits_zero]
  split
  · rw [← bit_ofBits (peakBits m₁ m₂ a b) (fun p hp => by rw [peak_high _ _ _ _ _ (by omega), z p hp]) i hi]
    funext p; unfold Strings.bit peakStr; split
    · rw [if_pos (by simp only; omega)]
    · rfl
  · rw [← bit_ofBits _ z i hi]
    funext p; unfold Strings.bit peakStr; split
    · rw [if_neg (by simp only; omega)]
    · rfl
attribute [local irreducible] blk value peakBits peakStr
theorem samp_peak {v₁ v₂ : ℕ} {m₁ m₂ l₁ l₂ : List ℕ} {a b : ℕ} (f : Level m₁ m₂ l₁ l₂) (h₁ : Peak v₁ l₁ a) (h₂ : Peak v₂ l₂ a)
    (h₃ : Peak v₂ l₂ b) : gaussianSample (v₁, 1) (v₂, 1) (peakStr m₁ m₂ a b) =
      some (mono₃ (2 ^ l₁.length * a) (2 ^ l₂.length * a) (2 ^ l₂.length * b)) := by
  have one : ∀ a b, Peak v₁ l₁ a → Peak v₂ l₂ a → Peak v₂ l₂ b → ∀ g < 44, value (peakBits m₁ m₂ a b) (blk v₁ 1) (blk v₂ 1) g =
      (2 ^ (if g < 20 then l₁ else l₂).length * (peakIdx a b g : ℤ), false) := fun a b h₁ h₂ h₃ g hg => by
    refine value_peak f _ _ h₁.2.1 h₂.2.1 a b g hg ?_ ?_ <;> unfold peakIdx <;> split_ifs <;>
      first | exact h₁.1 | exact h₃.1 | exact h₁.2.2.1 | exact h₁.2.2.2 | exact h₂.2.2.1 | exact h₂.2.2.2 | exact h₃.2.2.2 | omega
  have val : ∀ i < 64, ∀ g < 44, value ((peakStr m₁ m₂ a b).bit i) (blk v₁ 1) (blk v₂ 1) g =
      (2 ^ (if g < 20 then l₁ else l₂).length * ((if i = 0 then peakIdx a b g else 0 : ℕ) : ℤ), false) := fun i hi g hg => by
    rw [bit_peakStr _ _ _ _ _ hi]
    split
    · exact one a b h₁ h₂ h₃ g hg
    · rw [one 0 0 h₁.zero h₂.zero h₂.zero g hg]; simp [peakIdx]
  unfold gaussianSample
  simp only
  generalize blk v₁ 1 = B₁ at val ⊢; generalize blk v₂ 1 = B₂ at val ⊢
  generalize (peakStr m₁ m₂ a b).bit = X at val ⊢
  have tie : (sampleVec X B₁ B₂).2 = false := List.any_eq_false.2 fun i hi => by
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [val i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; simp]
    decide
  have get : ∀ k < 2816, (sampleVec X B₁ B₂).1.getD k 0 = if k % 256 = 0 then (if k < 1280 then 2 ^ l₁.length * (a : ℤ) else
      if k < 2560 then 2 ^ l₂.length * (a : ℤ) else 2 ^ l₂.length * (b : ℤ)) else 0 := fun k hk => by
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      val _ (by omega) _ (by omega)]
    unfold peakIdx
    split_ifs <;> first | rfl | omega
  generalize sampleVec X B₁ B₂ = r at tie get ⊢
  simp only [tie, Bool.false_eq_true, if_false]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2 <;> simp only [mono₃] <;>
    rw [get _ (by omega)] <;> split_ifs <;> first | rfl | omega
end Rime.Estimates.Live
