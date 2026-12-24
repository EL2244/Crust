import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Defs
import Rime.Mldsa87.Proof.Figures.SampVec
import Ml87.Glaze.Rime.Proof.Figures.SampLaw
-- A copy of `Rime.Mldsa87.Proof.Figures.SampLaw`, cut to what is used here, with no constant changed.
open Common Rime.Lemmas.Sampler
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Function Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler (Blk blk bitsNat ladSum ladSum_congr strs extB PV)
open Rime.Constants (card_bits unif_map_bij unif_restrict map_le_count)
open scoped ENNReal

theorem value_congr {X X' : ℕ → Bool} {b1 b2 : Blk} (h : ∀ p < Mldsa87.Samp.strBits b1 b2, X p = X' p) {g : ℕ} (hg : g < 60) :
    Mldsa87.Samp.value X b1 b2 g = Mldsa87.Samp.value X' b1 b2 g := by
  unfold Mldsa87.Samp.strBits at h
  have hb : ∀ (pos : ℕ → ℕ) (k : ℕ), (∀ t < k, pos t < 3057) → bitsNat X pos k = bitsNat X' pos k := fun pos k hp => by
    unfold bitsNat
    exact congrArg List.sum (List.map_congr_left fun t ht => by rw [h _ (by have := hp t (List.mem_range.1 ht); omega)])
  have h1 : Mldsa87.Samp.idxOf X g = Mldsa87.Samp.idxOf X' g := hb _ _ fun t ht => by omega
  have h2 : Mldsa87.Samp.hiOf X g = Mldsa87.Samp.hiOf X' g := hb _ _ fun t ht => by omega
  have h3 : Mldsa87.Samp.loOf X g = Mldsa87.Samp.loOf X' g := by
    unfold Mldsa87.Samp.loOf
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have := List.mem_range.1 ht
    rw [h (2700 + t) (by omega), h (2760 + g + t) (by omega), h (2879 + 2 * g + t) (by omega)]
  have h4 : ladSum (if g < 28 then b1 else b2).m (Mldsa87.Samp.ladBit X b1.m.sum g) =
      ladSum (if g < 28 then b1 else b2).m (Mldsa87.Samp.ladBit X' b1.m.sum g) := by
    refine ladSum_congr _ fun r hr => ?_
    unfold Mldsa87.Samp.ladBit
    split_ifs at hr ⊢ <;> exact h _ (by omega)
  simp only [Mldsa87.Samp.value, h1, h2, h3, h4, h (480 + g) (by omega)]

theorem sampleVec_congr {X X' : ℕ → ℕ → Bool} {b1 b2 : Blk} (h : ∀ i < 64, ∀ p < Mldsa87.Samp.strBits b1 b2, X i p = X' i p) :
    Mldsa87.Samp.sampleVec X b1 b2 = Mldsa87.Samp.sampleVec X' b1 b2 := by
  have ht : ∀ i < 64, Mldsa87.Samp.ties (X i) b1 b2 = Mldsa87.Samp.ties (X' i) b1 b2 := fun i hi => by
    unfold Mldsa87.Samp.ties
    rw [List.filter_congr fun g hg => by rw [value_congr (h i hi) (List.mem_range.1 hg)]]
  have m : ∀ n ≤ 3840, ((List.range n).map fun k => (Mldsa87.Samp.value (X (k % 256 % 64)) b1 b2 (4 * (k / 256) + k % 256 / 64)).1) =
      (List.range n).map fun k => (Mldsa87.Samp.value (X' (k % 256 % 64)) b1 b2 (4 * (k / 256) + k % 256 / 64)).1 := fun n hn =>
    List.map_congr_left fun k hk => by
      have := List.mem_range.1 hk
      rw [value_congr (h _ (by omega)) (by omega)]
  have v : ∀ n ≤ 64, ((List.range n).any fun i => decide (4 ≤ Mldsa87.Samp.ties (X i) b1 b2)) =
      (List.range n).any fun i => decide (4 ≤ Mldsa87.Samp.ties (X' i) b1 b2) := fun n hn => by
    simp only [List.any_eq]
    exact decide_eq_decide.2 (exists_congr fun i => and_congr_right fun hi => by
      rw [ht i (by have := List.mem_range.1 hi; omega)])
  unfold Mldsa87.Samp.sampleVec
  rw [m 3840 le_rfl, v 64 le_rfl]

def allBits (X : Strings) (z : Fin 64 × Fin 7616) : Bool := X.bit z.1 z.2
theorem allBits_bijective : Bijective allBits := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun X X' h => ?_, ?_⟩
  · funext j k
    refine Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)
    by_cases ht : t < 8
    · have := congrFun h (⟨j / 7, by omega⟩, ⟨8 * (136 * (j % 7) + k) + t, by omega⟩)
      simp only [allBits, Strings.bit] at this
      rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩] at this
      have e1 : (⟨7 * (j / 7) + (8 * (136 * (j % 7) + k) + t) / 8 / 136, by omega⟩ : Fin 448) = j := Fin.ext (by simp only; omega)
      have e2 : (⟨(8 * (136 * (j % 7) + k) + t) / 8 % 136, by omega⟩ : Fin 136) = k := Fin.ext (by simp only; omega)
      rwa [e1, e2, show (8 * (136 * (j.val % 7) + k.val) + t) % 8 = t by omega] at this
    · have l : ∀ x : Fin 256, x.val < 2 ^ t := fun x => x.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) two_pos (by omega))
      rw [Nat.testBit_lt_two_pow (l _), Nat.testBit_lt_two_pow (l _)]
  · exact card_bits 448 136 64 7616 rfl

def firstBits (M : ℕ) (X : Strings) : Fin 64 → Fin M → Bool := fun i p => X.bit i p
theorem unif_firstBits {M : ℕ} (hM : M ≤ 7616) : (unif Strings).map (firstBits M) = unif _ := by
  let e (z : Fin 64 × Fin M) : Fin 64 × Fin 7616 := (z.1, z.2.castLE hM)
  have he : Injective e := fun a b h => Prod.ext (congrArg (·.1) h) (Fin.castLE_injective hM (congrArg (·.2) h))
  have : firstBits M = (Equiv.curry _ _ _) ∘ (· ∘ e) ∘ allBits := rfl
  rw [this, ← PMF.map_comp, ← PMF.map_comp, unif_map_bij allBits_bijective, unif_restrict he, unif_map_equiv]

theorem sampleVec_bits {b1 b2 : Blk} (X : Strings) :
    Mldsa87.Samp.sampleVec X.bit b1 b2 = Mldsa87.Samp.sampleVec (strs (firstBits (Mldsa87.Samp.strBits b1 b2) X)) b1 b2 :=
  sampleVec_congr fun i hi p hp => by simp only [strs, extB, dif_pos hi, dif_pos hp, firstBits]

def flatPair (x : Pair) : List ℤ := List.ofFn x.1 ++ List.ofFn x.2
theorem flatPair_length (x : Pair) : (flatPair x).length = 3840 := by
  simp only [flatPair, List.length_append, List.length_ofFn]
theorem samp_eq {v₁ v₂ : ℕ × ℕ} {X : Strings} {x : Pair} (h : gaussianSample v₁ v₂ X = some x) :
    Mldsa87.Samp.sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = (flatPair x, false) := by
  unfold gaussianSample at h
  set r := Mldsa87.Samp.sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)
  have hl : r.1.length = 3840 := by simp [r, Mldsa87.Samp.sampleVec]
  dsimp only at h
  split_ifs at h with hv
  obtain rfl := Option.some_injective _ h
  refine Prod.ext (List.ext_getElem (hl.trans (flatPair_length _).symm) fun k hk _ => ?_) (eq_false_of_ne_true hv)
  simp only [flatPair, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  split_ifs with h1
  · exact (List.getD_eq_getElem _ _ hk).symm
  · rw [show 1792 + (k - 7 * 256) = k by omega]; exact (List.getD_eq_getElem _ _ hk).symm

theorem prod_flatPair (b1 b2 : Blk) (x : Pair) :
    ∏ k ∈ range 3840, PV (if k / 256 < 7 then b1 else b2) ((flatPair x).getD k 0) =
      (∏ i, PV b1 (x.1 i)) * ∏ i, PV b2 (x.2 i) := by
  rw [show 3840 = 1792 + 2048 from rfl, prod_range_add, prod_range, prod_range]
  refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
  · rw [if_pos (by omega), flatPair, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
  · rw [if_neg (by omega), flatPair, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn, List.length_ofFn]; omega), List.getElem_ofFn]
    exact congrArg _ (congrArg _ (Fin.ext (by simp only [List.length_ofFn]; omega)))

variable {v₁ v₂ : ℕ × ℕ} (hM : Mldsa87.Samp.strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 7616)
def sampBits (v₁ v₂ : ℕ × ℕ) (ω : Fin 64 → Fin (Mldsa87.Samp.strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)) → Bool) : Option Pair :=
  let r := Mldsa87.Samp.sampleVec (strs ω) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)
  if r.2 then none else some (fun k => r.1.getD k 0, fun k => r.1.getD (1792 + k) 0)
include hM
theorem samp_law : (unif Strings).map (gaussianSample v₁ v₂) = (unif _).map (sampBits v₁ v₂) := by
  rw [← unif_firstBits hM, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun X => ?_)
  unfold gaussianSample sampBits
  rw [comp_apply, ← sampleVec_bits]
theorem none_le : (unif Strings).map (gaussianSample v₁ v₂) none ≤ .ofReal (2 ^ (-119 : ℤ)) := by
  rw [samp_law hM]
  refine (map_le_count _ _ (fun ω => (Mldsa87.Samp.sampleVec (strs ω) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).2 = true) fun ω h => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · by_contra hv; simp [sampBits, hv] at h
  · rw [Hop.card_strings]; push_cast
    refine (Mldsa87.Samp.vec_le _ _).2.trans (Mldsa87.Samp.void_lt.le.trans (le_of_eq ?_))
    norm_num
theorem some_le (x : Pair) : (unif Strings).map (gaussianSample v₁ v₂) (some x) ≤
    .ofReal ((∏ i, PV (blk v₁.1 v₁.2) (x.1 i)) * ∏ i, PV (blk v₂.1 v₂.2) (x.2 i)) := by
  have : (unif Strings).map (gaussianSample v₁ v₂) (some x) ≤ (unif Strings).map
      ((fun ω => Mldsa87.Samp.sampleVec (strs ω) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)) ∘ firstBits (Mldsa87.Samp.strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2))) (flatPair x, false) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun X => ?_
    split_ifs with h1 h2
    · rfl
    · exact absurd ((samp_eq h1.symm).symm.trans (sampleVec_bits X)) h2
    all_goals exact zero_le
  rw [← PMF.map_comp, unif_firstBits hM] at this
  refine this.trans ((map_le_count _ _ _ fun ω h => h).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [Hop.card_strings, ← prod_flatPair]; push_cast
  exact (Mldsa87.Samp.vec_le _ _).1 _
end Rime.Mldsa87.Constants
