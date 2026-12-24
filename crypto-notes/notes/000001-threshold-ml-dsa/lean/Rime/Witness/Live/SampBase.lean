import Rime.Model.Functions
namespace Rime.Live
open Finset Rime.Lemmas.Sampler
set_option maxRecDepth 100000
def ofBits (b : ℕ → Bool) : Strings := fun j y =>
  .ofNat 256 (Nat.ofBits fun t : Fin 8 => b (8 * (136 * (j.val % 5) + y.val) + t))
theorem bit_ofBits (b : ℕ → Bool) (hb : ∀ p, 5440 ≤ p → b p = false) (i : ℕ) (hi : i < 64) : (ofBits b).bit i = b := by
  funext p
  unfold Strings.bit
  split_ifs with h
  · have h8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have := Nat.ofBits_lt_two_pow fun t : Fin 8 => b (8 * (136 * ((5 * i + p / 8 / 136) % 5) + p / 8 % 136) + t)
    simp only [ofBits, Fin.ofNat]
    rw [Nat.mod_eq_of_lt this, Nat.testBit_ofBits_lt _ _ h8]
    congr 1; simp only; omega
  · exact (hb p (by omega)).symm
def ones (m : List ℕ) : List Bool := (List.range m.length).flatMap fun l =>
  let o := m.getD l 0 / 2 + m.getD (l + 1) 0 % 2
  List.replicate o true ++ List.replicate (m.getD l 0 - o) false
def zeroBits (m₁ m₂ : List ℕ) (p : ℕ) : Bool :=
  if 5440 ≤ p then false else if p < 396 then false else if p < 440 then true else if p < 2289 then false
  else if p < 2289 + 20 * m₁.sum then (ones m₁).getD ((p - 2289) / 20) false
  else (ones m₂).getD ((p - 2289 - 20 * m₁.sum) / 24) false
def Flat (m₁ m₂ : List ℕ) : Prop := ∀ g < 44, idxOf (zeroBits m₁ m₂) g = 0 ∧ hiOf (zeroBits m₁ m₂) g = 1 ∧
  ladSum (if g < 20 then m₁ else m₂) (ladBit (zeroBits m₁ m₂) m₁.sum g) = half (if g < 20 then m₁ else m₂)
instance (m₁ m₂ : List ℕ) : Decidable (Flat m₁ m₂) := by unfold Flat; infer_instance
def Even (v : ℕ × ℕ) (m : List ℕ) : Prop := (blk v.1 v.2).m = m ∧ (blk v.1 v.2).thr.getD 0 0 = 0 ∧ (blk v.1 v.2).al.getD 0 0 = 0
instance (v : ℕ × ℕ) (m : List ℕ) : Decidable (Even v m) := by unfold Even; infer_instance
theorem value_zero (b : ℕ → Bool) (B₁ B₂ : Blk) (g : ℕ) (a : idxOf b g = 0) (e : hiOf b g = 1)
    (t : (if g < 20 then B₁ else B₂).thr.getD 0 0 = 0) (l : (if g < 20 then B₁ else B₂).al.getD 0 0 = 0)
    (c : ladSum (if g < 20 then B₁ else B₂).m (ladBit b B₁.m.sum g) = half (if g < 20 then B₁ else B₂).m) :
    value b B₁ B₂ g = (0, false) := by
  unfold value magOf
  simp only [a, e, t, l, c, ite_self]
  refine Prod.ext (by simp) (show decide (((1 : ℕ) : ℤ) = Int.fdiv 0 (2 ^ 60)) = false by decide)
theorem vec_zero (X : ℕ → ℕ → Bool) (B₁ B₂ : Blk) (h : ∀ i < 64, ∀ g < 44, value (X i) B₁ B₂ g = (0, false)) :
    (sampleVec X B₁ B₂).2 = false ∧ ∀ k < 2816, (sampleVec X B₁ B₂).1.getD k 0 = 0 := by
  constructor
  · refine List.any_eq_false.2 fun i hi => ?_
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [h i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; decide]
    decide
  · intro k hk
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      h _ (by omega) _ (by omega)]
attribute [local irreducible] sampleVec blk value zeroBits ofBits ladSum half
theorem samp_when (v₁ v₂ : ℕ × ℕ) (X : Strings)
    (h : ∀ i < 64, ∀ g < 44, value (X.bit i) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) g = (0, false)) : gaussianSample v₁ v₂ X = some 0 := by
  obtain ⟨tie, get⟩ := vec_zero X.bit _ _ h
  unfold gaussianSample
  simp only [tie, Bool.false_eq_true, if_false]
  exact congrArg some (Prod.ext (funext fun k => get _ (by have := k.2; omega)) (funext fun k => get _ (by have := k.2; omega)))
theorem samp_of (v₁ v₂ : ℕ × ℕ) (m₁ m₂ : List ℕ) (h₁ : Even v₁ m₁) (h₂ : Even v₂ m₂) (h : Flat m₁ m₂) :
    gaussianSample v₁ v₂ (ofBits (zeroBits m₁ m₂)) = some 0 := samp_when _ _ _ fun i hi g hg => by
  rw [bit_ofBits (zeroBits m₁ m₂) (fun p hp => by unfold zeroBits; exact if_pos hp) i hi]
  obtain ⟨a, b, c⟩ := h g hg
  obtain ⟨e₁, t₁, a₁⟩ := h₁; obtain ⟨e₂, t₂, a₂⟩ := h₂
  by_cases k : g < 20
  · refine value_zero _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_pos k]
    exacts [t₁, a₁, by rw [if_pos k] at c; rw [e₁]; exact c]
  · refine value_zero _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_neg k]
    exacts [t₂, a₂, by rw [if_neg k] at c; rw [e₁, e₂]; exact c]
end Rime.Live
