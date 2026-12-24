import Rime.Witness.Live.SampBase
/-! # Strings on which the sampler gives a vector with two nonzero places -/
namespace Rime.Correctness
open Finset Common Rime.Lemmas.Sampler
open Rime.Live (ofBits bit_ofBits zeroBits)

/-- The value a at place j of the first part, the value b at place j' of the second part, and 0 elsewhere. -/
def spikes (j j' : ℕ) (a b : ℤ) : Pair := (fun i => if i.val = j then a else 0, fun i => if i.val = j' then b else 0)
/-- The bits that give 0, with the index 1 in lane g and the index 2^t in lane 20. -/
def raised (m₁ m₂ : List ℕ) (g t p : ℕ) : Bool := p = g || p = 44 * t + 20 || zeroBits m₁ m₂ p
/-- String n has the raised bits, and the others give 0. -/
def strings (m₁ m₂ : List ℕ) (g t n : ℕ) : Strings := fun j y =>
  if j.val / 5 = n then ofBits (raised m₁ m₂ g t) j y else ofBits (zeroBits m₁ m₂) j y
def Lanes (b : ℕ → Bool) (m₁ m₂ : List ℕ) (idx : ℕ → ℕ) : Prop := ∀ h < 44, idxOf b h = idx h ∧ hiOf b h = 1 ∧ loOf b h = 0 ∧
  b (352 + h) = false ∧ ladSum (if h < 20 then m₁ else m₂) (ladBit b m₁.sum h) = half (if h < 20 then m₁ else m₂)
instance (b m₁ m₂ idx) : Decidable (Lanes b m₁ m₂ idx) := by unfold Lanes; infer_instance
def takes (B : Blk) (i : ℕ) : Bool := [0, i].all fun j => magOf B j 1 0 = j ∧ Int.fdiv (B.thr.getD j 0) (2 ^ 60) ≠ 1
/-- What the kernel checks for one pair of variances. -/
def Ready (v₁ v₂ : ℕ × ℕ) (g t : ℕ) : Prop := takes (blk v₁.1 v₁.2) 1 ∧ takes (blk v₂.1 v₂.2) (2 ^ t) ∧
  Lanes (zeroBits (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2)) (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2) (fun _ => 0) ∧
  Lanes (raised (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2) g t) (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2)
    fun h => if h = g then 1 else if h = 20 then 2 ^ t else 0
instance (v₁ v₂ g t) : Decidable (Ready v₁ v₂ g t) := by unfold Ready; infer_instance
theorem value_of {b : ℕ → Bool} {B₁ B₂ : Blk} {idx} (l : Lanes b B₁.m B₂.m idx) {h} (hh : h < 44) {i}
    (t : takes (if h < 20 then B₁ else B₂) i) (e : idx h = 0 ∨ idx h = i) :
    value b B₁ B₂ h = (2 ^ (if h < 20 then B₁ else B₂).m.length * (idx h : ℤ), false) := by
  obtain ⟨a, c, d, s, u⟩ := l h hh
  rw [← apply_ite Blk.m] at u
  simp only [takes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at t
  have t' : magOf (if h < 20 then B₁ else B₂) (idx h) 1 0 = idx h ∧
      Int.fdiv ((if h < 20 then B₁ else B₂).thr.getD (idx h) 0) (2 ^ 60) ≠ 1 := by
    rcases e with e | e <;> rw [e]
    exacts [t.1, t.2]
  unfold value
  simp only [a, c, d, s, u, t'.1]
  exact Prod.ext (by simp) (decide_eq_false fun q => t'.2 q.symm)
attribute [local irreducible] blk value zeroBits ofBits ladder
theorem strings_bit (m₁ m₂ g t n) (hg : g < 20) (ht : t < 8) (i : ℕ) (hi : i < 64) :
    (strings m₁ m₂ g t n).bit i = if i = n then raised m₁ m₂ g t else zeroBits m₁ m₂ := by
  have z (p) (hp : 5440 ≤ p) : zeroBits m₁ m₂ p = false := by unfold zeroBits; exact if_pos hp
  split
  · rw [← bit_ofBits (raised m₁ m₂ g t) (fun p hp => by simp [raised, z p hp]; omega) i hi]
    funext p; simp only [Strings.bit, strings]; split
    · rw [if_pos (by omega)]
    · rfl
  · rw [← bit_ofBits _ z i hi]
    funext p; simp only [Strings.bit, strings]; split
    · rw [if_neg (by omega)]
    · rfl
theorem sample_spikes {v₁ v₂ : ℕ × ℕ} {s t n : ℕ} (hn : n < 64) (hs : s < 5) (ht : t < 8) (h : Ready v₁ v₂ (4 * s) t) :
    gaussianSample v₁ v₂ (strings (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2) (4 * s) t n) =
      some (spikes (256 * s + n) n (2 ^ (ladder v₁.1 v₁.2).length) (2 ^ (ladder v₂.1 v₂.2).length * 2 ^ t)) := by
  obtain ⟨t₁, t₂, l₀, l₁⟩ := h
  have m (a b) : (blk a b).m = ladder a b := by unfold blk; rfl
  have val (i) (hi : i < 64) (h) (hh : h < 44) : value ((strings (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2) (4 * s) t n).bit i) (blk v₁.1 v₁.2)
      (blk v₂.1 v₂.2) h = (if i = n ∧ h = 4 * s then 2 ^ (ladder v₁.1 v₁.2).length else if i = n ∧ h = 20 then
        2 ^ (ladder v₂.1 v₂.2).length * 2 ^ t else 0, false) := by
    have tk : takes (if h < 20 then blk v₁.1 v₁.2 else blk v₂.1 v₂.2) (if h < 20 then 1 else 2 ^ t) := by split <;> assumption
    rw [strings_bit _ _ _ _ _ (by omega) ht i hi]
    by_cases e : i = n
    · rw [if_pos e, value_of (by rw [m, m]; exact l₁) hh tk (by split_ifs <;> omega)]
      simp only [e, true_and]
      split_ifs <;> first | omega | simp [m]
    · rw [if_neg e, value_of (by rw [m, m]; exact l₀) hh tk (.inl rfl)]
      simp [e]
  unfold gaussianSample
  generalize blk v₁.1 v₁.2 = B₁ at val ⊢; generalize blk v₂.1 v₂.2 = B₂ at val ⊢
  generalize (strings (ladder v₁.1 v₁.2) (ladder v₂.1 v₂.2) (4 * s) t n).bit = X at val ⊢
  have tie : (sampleVec X B₁ B₂).2 = false := List.any_eq_false.2 fun i hi => by
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [val i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; simp]
    decide
  have get (k) (hk : k < 2816) : (sampleVec X B₁ B₂).1.getD k 0 = if k = 256 * s + n then 2 ^ (ladder v₁.1 v₁.2).length else
      if k = 1280 + n then 2 ^ (ladder v₂.1 v₂.2).length * 2 ^ t else 0 := by
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      val _ (by omega) _ (by omega)]
    exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
  generalize sampleVec X B₁ B₂ = r at tie get ⊢
  simp only [tie, Bool.false_eq_true, if_false]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2
  · exact (get _ (by omega)).trans (if_congr Iff.rfl rfl (if_neg (by omega)))
  · exact (get _ (by omega)).trans ((if_neg (by omega)).trans (if_congr (by omega) rfl rfl))
end Rime.Correctness
