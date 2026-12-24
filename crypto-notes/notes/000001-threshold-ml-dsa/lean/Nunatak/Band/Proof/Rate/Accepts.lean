import Nunatak.Band.Proof.Rate.Arcs
/-! # A fit passes the test

Let the base and the two sent values sum to `(ψ, ψ')`, and let the dither `u'_C` lie in `[0, 15]`. If `ψ` and `ψ'` fit the
sets of `Arcs`, then the test accepts: each coefficient that joins the band has its value in its band set, each fine arc
is inside since the value lies in its window, and each coefficient that may take a hint has its value in its hint set. A
coarse arc off the band that may take a hint must take it, which puts the value within `16 δ` of an end. -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Finset Function Common
open Nunatak (inner)
open Nunatak.Protocol (Signer pieceOf ModPair)
open scoped BigOperators

theorem fine_insideZ (a b x : Fq) (hx : x ∈ inner 1758) : InsideZ (arcOf 6 a b x) := by
  simp only [inner, mem_filter, mem_univ, true_and] at hx
  obtain ⟨e1, e2, pa, pa', la, pb, pb', lb, hxq⟩ := arcOf_spec 6 a b x
  unfold InsideZ
  have t : (2 : ℤ) ^ 6 = 64 := by norm_num
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  have hq' : q = 8380417 := rfl
  constructor <;> omega

theorem fine_insideR (a b x : Fq) (hx : x ∈ inner 3390) : InsideR (arcOf 6 a b x) := by
  simp only [inner, mem_filter, mem_univ, true_and] at hx
  obtain ⟨e1, e2, pa, pa', la, pb, pb', lb, hxq⟩ := arcOf_spec 6 a b x
  unfold InsideR
  have t : (2 : ℤ) ^ 6 = 64 := by norm_num
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  have hq' : q = 8380417 := rfl
  constructor <;> omega

/-- An arc that may take a hint ends within `16 δ` of an end: its upper end is at least `q - 16 δ`, or its lower end at most
`45 - 16 δ`. -/
theorem may_ends (p : Shared) (k : Fin (6 * 256)) (a : ℤ × ℤ) (hu : 0 ≤ p.uC k ∧ p.uC k ≤ 15) (h : MayHint p k a) :
    (q : ℤ) - 16 * p.delta k ≤ a.2 ∨ a.1 ≤ 45 - 16 * p.delta k := by
  have hb : bottom p k ≤ -261888 := by unfold bottom; split_ifs <;> norm_num
  have hw : (p.w1 k).val < 16 := ZMod.val_lt (p.w1 k)
  unfold MayHint rHigh rLow at h
  have hG : ((G : ℕ) : ℤ) = 523776 := rfl
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  generalize bottom p k = bot at *
  omega

/-- An arc that must take a hint lies near an end: its lower end is at least `q - 16 δ`, or its upper end at most
`30 - 16 δ`. -/
theorem must_ends (p : Shared) (k : Fin (6 * 256)) (a : ℤ × ℤ) (hu : 0 ≤ p.uC k ∧ p.uC k ≤ 15) (h : MustHint p k a) :
    (q : ℤ) - 16 * p.delta k ≤ a.1 ∨ a.2 ≤ 30 - 16 * p.delta k := by
  have hb : bottom p k ≤ -261888 := by unfold bottom; split_ifs <;> norm_num
  have hw : (p.w1 k).val < 16 := ZMod.val_lt (p.w1 k)
  unfold MustHint rHigh rLow at h
  have hG : ((G : ℕ) : ℤ) = 523776 := rfl
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  generalize bottom p k = bot at *
  omega

/-- The band sets of `ψ`, at the sent values `v`. -/
def zSets (v : Signer → ModPair) : Fin (5 * 256) → Finset Fq := fun i => zSet ((v 0).1 i) ((v 1).1 i)
/-- The band sets of `ψ'`, at the sent values `v` and `δ`. -/
def rSets (δ : Vec 6 ℤ) (v : Signer → ModPair) : Fin (6 * 256) → Finset Fq := fun k => rSet (δ k) ((v 0).2 k) ((v 1).2 k)
/-- The hint sets of `ψ'` at `δ`. -/
def hSets (δ : Vec 6 ℤ) : Fin (6 * 256) → Finset Fq := fun k => hSet (δ k)

/-- **A fit passes the test.** -/
theorem accepts_of_fits (p : Shared) (v : Signer → ModPair) (ψ : Vec 5 Fq) (ψ' : Vec 6 Fq)
    (hs : p.base + v 0 + v 1 = (ψ, ψ')) (hu : ∀ k, 0 ≤ p.uC k ∧ p.uC k ≤ 15)
    (hf : Fits (zSets v) (rSets p.delta v) (hSets p.delta) ψ ψ') : Accepts p (topsOf v) (finesOf p v) := by
  obtain ⟨hz, hr, hb, hh⟩ := hf
  have b1 : ∀ i, p.base.1 i = ψ i - (v 0).1 i - (v 1).1 i := by
    intro i
    have e := congrArg (fun m : ModPair => m.1 i) hs
    simp only [Prod.fst_add, Pi.add_apply] at e
    rw [← e]; ring
  have b2 : ∀ k, p.base.2 k = ψ' k - (v 0).2 k - (v 1).2 k := by
    intro k
    have e := congrArg (fun m : ModPair => m.2 k) hs
    simp only [Prod.snd_add, Pi.add_apply] at e
    rw [← e]; ring
  have cz : ∀ i, coarseZ p (topsOf v) i = arcOf 18 ((v 0).1 i) ((v 1).1 i) (ψ i) := by
    intro i; unfold coarseZ arcOf; simp only [topsOf, topZ_val]; rw [b1]
  have cr : ∀ k, coarseR p (topsOf v) k = arcOf 17 ((v 0).2 k) ((v 1).2 k) (ψ' k) := by
    intro k; unfold coarseR arcOf; simp only [topsOf, topR_val]; rw [b2]
  have fz : ∀ i ∈ (bandAt p v).1, fineZ p (topsOf v) (finesOf p v) i = arcOf 6 ((v 0).1 i) ((v 1).1 i) (ψ i) := by
    intro i hi; unfold fineZ arcOf; simp only [topsOf, finesOf, fineZ_val _ _ hi]; rw [b1]
  have fr : ∀ k ∈ (bandAt p v).2, fineR p (topsOf v) (finesOf p v) k = arcOf 6 ((v 0).2 k) ((v 1).2 k) (ψ' k) := by
    intro k hk; unfold fineR arcOf; simp only [topsOf, finesOf, fineR_val _ _ hk]; rw [b2]
  unfold Accepts
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : #(bandAt p v).1 ≤ #{i | ψ i ∈ zSets v i} := by
      refine card_le_card fun i hi => ?_
      simp only [bandAt, bandOf, mem_filter, mem_univ, true_and] at hi ⊢
      simp only [zSets, zSet, mem_filter, mem_univ, true_and]
      rw [← cz]; exact hi
    have h2 : #(bandAt p v).2 ≤ #{k | ψ' k ∈ rSets p.delta v k} := by
      refine card_le_card fun k hk => ?_
      simp only [bandAt, bandOf, mem_filter, mem_univ, true_and] at hk ⊢
      simp only [rSets, rSet, mem_filter, mem_univ, true_and]
      rw [← cr]
      rcases hk with hk | ⟨hm, -⟩
      · exact Or.inl hk
      · exact Or.inr (may_ends p k _ (hu k) hm)
    unfold members
    exact le_trans (add_le_add h1 h2) hb
  · intro i hi
    rw [fz i hi]
    exact fine_insideZ _ _ _ (hz i)
  · intro k hk
    rw [fr k hk]
    exact fine_insideR _ _ _ (hr k)
  · refine le_trans (card_le_card fun k hk => ?_) hh
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    simp only [hSets, hSet, mem_filter, mem_univ, true_and]
    have hx := hr k
    simp only [inner, mem_filter, mem_univ, true_and] at hx
    have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
    have hq' : q = 8380417 := rfl
    split_ifs at hk with hkb
    · rw [fr k hkb] at hk
      have e := may_ends p k _ (hu k) hk
      obtain ⟨e1, e2, pa, pa', la, pb, pb', lb, hxq⟩ := arcOf_spec 6 ((v 0).2 k) ((v 1).2 k) (ψ' k)
      have t : (2 : ℤ) ^ 6 = 64 := by norm_num
      omega
    · have hkb' : InsideR (coarseR p (topsOf v) k) ∧
          ¬ (MayHint p k (coarseR p (topsOf v) k) ∧ ¬ MustHint p k (coarseR p (topsOf v) k)) := by
        simp only [bandOf, mem_filter, mem_univ, true_and, not_or] at hkb
        exact ⟨not_not.1 hkb.1, hkb.2⟩
      have must : MustHint p k (coarseR p (topsOf v) k) := by
        by_contra hm; exact hkb'.2 ⟨hk, hm⟩
      have e := must_ends p k _ (hu k) must
      have hin := hkb'.1
      rw [cr] at e hin
      unfold InsideR at hin
      obtain ⟨e1, e2, pa, pa', la, pb, pb', lb, hxq⟩ := arcOf_spec 17 ((v 0).2 k) ((v 1).2 k) (ψ' k)
      have t : (2 : ℤ) ^ 17 = 131072 := by norm_num
      omega

end Nunatak.Band.RateProof
