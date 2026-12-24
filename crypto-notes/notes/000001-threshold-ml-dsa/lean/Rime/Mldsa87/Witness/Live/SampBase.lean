import Rime.Mldsa87.Model.Functions
import Rime.Witness.Live.SampBase
open Rime.Live
namespace Rime.Mldsa87.Live
open Finset Shared.Games Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler (Blk blk magOf ladSum half)
open Rime.Live (ones Even)
set_option maxRecDepth 100000
def _root_.Rime.Mldsa87.PieceDist.v₁ : PieceDist → ℕ | .gauss a _ => a | .uniform => 0
def _root_.Rime.Mldsa87.PieceDist.v₂ : PieceDist → ℕ | .gauss _ b => b | .uniform => 0
theorem draw_gauss {d : PieceDist} (h : 0 < d.v₁) : d.draw = gaussianSample (d.v₁, 256) (d.v₂, 256) := by
  cases d
  · rfl
  · cases h
def ofBits (b : ℕ → Bool) : Strings := fun j y =>
  .ofNat 256 (Nat.ofBits fun t : Fin 8 => b (8 * (136 * (j.val % 7) + y.val) + t))
theorem bit_ofBits (b : ℕ → Bool) (hb : ∀ p, 7616 ≤ p → b p = false) (i : ℕ) (hi : i < 64) : (ofBits b).bit i = b := by
  funext p
  unfold Strings.bit
  split_ifs with h
  · have h8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have := Nat.ofBits_lt_two_pow fun t : Fin 8 => b (8 * (136 * ((7 * i + p / 8 / 136) % 7) + p / 8 % 136) + t)
    simp only [ofBits, Fin.ofNat]
    rw [Nat.mod_eq_of_lt this, Nat.testBit_ofBits_lt _ _ h8]
    congr 1; simp only; omega
  · exact (hb p (by omega)).symm
def zeroBits (m₁ m₂ : List ℕ) (p : ℕ) : Bool :=
  if 7616 ≤ p then false else if p < 540 then false else if p < 600 then true else if p < 3057 then false
  else if p < 3057 + 28 * m₁.sum then (ones m₁).getD ((p - 3057) / 28) false
  else (ones m₂).getD ((p - 3057 - 28 * m₁.sum) / 32) false
def Flat (m₁ m₂ : List ℕ) : Prop := ∀ g < 60, idxOf (zeroBits m₁ m₂) g = 0 ∧ hiOf (zeroBits m₁ m₂) g = 1 ∧
  ladSum (if g < 28 then m₁ else m₂) (ladBit (zeroBits m₁ m₂) m₁.sum g) = half (if g < 28 then m₁ else m₂)
instance (m₁ m₂ : List ℕ) : Decidable (Flat m₁ m₂) := by unfold Flat; infer_instance
theorem value_zero (b : ℕ → Bool) (B₁ B₂ : Blk) (g : ℕ) (a : idxOf b g = 0) (e : hiOf b g = 1)
    (t : (if g < 28 then B₁ else B₂).thr.getD 0 0 = 0) (l : (if g < 28 then B₁ else B₂).al.getD 0 0 = 0)
    (c : ladSum (if g < 28 then B₁ else B₂).m (ladBit b B₁.m.sum g) = half (if g < 28 then B₁ else B₂).m) :
    value b B₁ B₂ g = (0, false) := by
  unfold value magOf
  simp only [a, e, t, l, c, ite_self]
  refine Prod.ext (by simp) (show decide (((1 : ℕ) : ℤ) = Int.fdiv 0 (2 ^ 60)) = false by decide)
theorem vec_zero (X : ℕ → ℕ → Bool) (B₁ B₂ : Blk) (h : ∀ i < 64, ∀ g < 60, value (X i) B₁ B₂ g = (0, false)) :
    (sampleVec X B₁ B₂).2 = false ∧ ∀ k < 3840, (sampleVec X B₁ B₂).1.getD k 0 = 0 := by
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
    (h : ∀ i < 64, ∀ g < 60, value (X.bit i) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) g = (0, false)) : gaussianSample v₁ v₂ X = some 0 := by
  obtain ⟨tie, get⟩ := vec_zero X.bit _ _ h
  unfold gaussianSample
  simp only [tie, Bool.false_eq_true, if_false]
  exact congrArg some (Prod.ext (funext fun k => get _ (by have := k.2; omega)) (funext fun k => get _ (by have := k.2; omega)))
theorem samp_of (v₁ v₂ : ℕ × ℕ) (m₁ m₂ : List ℕ) (h₁ : Live.Even v₁ m₁) (h₂ : Live.Even v₂ m₂) (h : Flat m₁ m₂) :
    gaussianSample v₁ v₂ (ofBits (zeroBits m₁ m₂)) = some 0 := samp_when _ _ _ fun i hi g hg => by
  rw [bit_ofBits (zeroBits m₁ m₂) (fun p hp => by unfold zeroBits; exact if_pos hp) i hi]
  obtain ⟨a, b, c⟩ := h g hg
  obtain ⟨e₁, t₁, a₁⟩ := h₁; obtain ⟨e₂, t₂, a₂⟩ := h₂
  by_cases k : g < 28
  · refine value_zero _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_pos k]
    exacts [t₁, a₁, by rw [if_pos k] at c; rw [e₁]; exact c]
  · refine value_zero _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_neg k]
    exacts [t₂, a₂, by rw [if_neg k] at c; rw [e₁, e₂]; exact c]
end Rime.Mldsa87.Live
