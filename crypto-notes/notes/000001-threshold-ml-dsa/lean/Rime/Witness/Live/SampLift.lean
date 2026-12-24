import Rime.Witness.Live.SampBase
open Common
namespace Rime.Live
open Finset Rime.Lemmas.Sampler
set_option maxRecDepth 100000
def lift : Pair := (fun _ => 49152, 0)
def wide : List ℕ := [4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10]
def narrow : List ℕ := [4, 4, 5, 5, 5, 6, 7, 7, 9, 10]
def liftBits (p : ℕ) : Bool := (88 ≤ p && p < 176 && p % 44 < 20) || zeroBits wide narrow p
theorem lift_bits : ∀ g < 44, idxOf liftBits g = (if g < 20 then 12 else 0) ∧ hiOf liftBits g = 1 ∧ loOf liftBits g = 0 ∧
    liftBits (352 + g) = false ∧
    ladSum (if g < 20 then wide else narrow) (ladBit liftBits wide.sum g) = half (if g < 20 then wide else narrow) := by
  decide +kernel
theorem lift_wide : (blk (2 ^ 32 - 16) 1).m = wide ∧ ((blk (2 ^ 32 - 16) 1).thr.getD 12 0).fdiv (2 ^ 60) = 140113553 ∧
    2 ^ 60 < (blk (2 ^ 32 - 16) 1).thr.getD 12 0 := by decide +kernel
theorem lift_narrow : Even (2 ^ 28, 1) narrow := by decide +kernel
theorem value_lift (b : ℕ → Bool) (B₁ B₂ : Blk) (g : ℕ) (k : g < 20) (a : idxOf b g = 12) (e : hiOf b g = 1) (l : loOf b g = 0)
    (s : b (352 + g) = false) (m : B₁.m.length = 12) (t : (B₁.thr.getD 12 0).fdiv (2 ^ 60) = 140113553)
    (t' : 2 ^ 60 < B₁.thr.getD 12 0) (c : ladSum B₁.m (ladBit b B₁.m.sum g) = half B₁.m) : value b B₁ B₂ g = (49152, false) := by
  unfold value magOf
  have t'' : ((1 * 2 ^ 60 + 0 : ℕ) : ℤ) < B₁.thr.getD 12 0 := by push_cast; omega
  simp only [if_pos k, a, e, l, s, m, t, c, if_pos t'']
  exact Prod.ext (by norm_num) (show decide (((1 : ℕ) : ℤ) = 140113553) = false by decide)
attribute [local irreducible] blk value zeroBits ofBits ladSum half
theorem samp_lift : ∃ X, gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) X = some lift := by
  have val : ∀ i < 64, ∀ g < 44, value ((ofBits liftBits).bit i) (blk (2 ^ 32 - 16) 1) (blk (2 ^ 28) 1) g =
      (if g < 20 then 49152 else 0, false) := by
    intro i hi g hg
    rw [bit_ofBits liftBits (fun p hp => by
      unfold liftBits zeroBits; rw [if_pos hp, Bool.or_false]; simp only [Bool.and_eq_false_imp, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_false_iff_not]; omega) i hi]
    obtain ⟨a, b, l, s, c⟩ := lift_bits g hg
    obtain ⟨e₁, t, t'⟩ := lift_wide; obtain ⟨e₂, t₂, a₂⟩ := lift_narrow
    by_cases k : g < 20
    · rw [if_pos k] at a c ⊢
      exact value_lift _ _ _ _ k a b l s (by rw [e₁]; rfl) t t' (by rw [e₁]; exact c)
    · rw [if_neg k] at a c ⊢
      refine value_zero _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_neg k]
      exacts [t₂, a₂, by rw [e₁, e₂]; exact c]
  refine ⟨ofBits liftBits, ?_⟩
  unfold gaussianSample
  generalize blk (2 ^ 32 - 16) 1 = B₁ at val ⊢; generalize blk (2 ^ 28) 1 = B₂ at val ⊢
  generalize (ofBits liftBits).bit = X at val ⊢
  have tie : (sampleVec X B₁ B₂).2 = false := List.any_eq_false.2 fun i hi => by
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [val i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; simp]
    decide
  have get : ∀ k < 2816, (sampleVec X B₁ B₂).1.getD k 0 = if k < 1280 then 49152 else 0 := fun k hk => by
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      val _ (by omega) _ (by omega)]
    exact if_congr (by omega) rfl rfl
  generalize sampleVec X B₁ B₂ = r at tie get ⊢
  simp only [tie, Bool.false_eq_true, if_false]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2
  · exact (get _ (by omega)).trans (if_pos (by omega))
  · exact (get _ (by omega)).trans (if_neg (by omega))
end Rime.Live
