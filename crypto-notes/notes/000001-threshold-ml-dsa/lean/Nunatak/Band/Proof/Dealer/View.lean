import Nunatak.Band.Proof.Arc
/-! # What the dealer's view reads of each coefficient

The dealer lacks piece `C`. Its view of an attempt is `w₁`, the offsets, the band and the verdict. Each
coefficient of `ψ` enters it by two bits, whether it joins the band and whether its fine arc is inside, and each
coefficient of `ψ'` by three, the third being whether it counts among those that may take a hint. The third bit is set
to false where the band holds the coefficient and its fine arc is not inside: the test then fails whatever the count. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- The arc of a coefficient from the cells of width `2^w` of the two sent values. -/
def arcOf (w : ℕ) (base vA vB : Fq) : ℤ × ℤ := arc base (cellAt w (vA.val / 2 ^ w)) (cellAt w (vB.val / 2 ^ w))

/-- Some value of the arc could take a hint, for the high bits `w₁`, the shift `δ` and the dither `u'_C` of the
coefficient. -/
def mayAt (w1 : ZMod 16) (δ uC : ℤ) (a : ℤ × ℤ) : Prop :=
  261888 < (a.2 + (w1.val : ℤ) - 8 * (G : ℤ) - uC) / 16 + δ ∨
    -((30 + uC + 8 * (G : ℤ) - (w1.val : ℤ) - a.1) / 16) + δ ≤ (if w1 = 0 then -261889 else -261888)
/-- Each value of the arc takes a hint. -/
def mustAt (w1 : ZMod 16) (δ uC : ℤ) (a : ℤ × ℤ) : Prop :=
  261888 < -((30 + uC + 8 * (G : ℤ) - (w1.val : ℤ) - a.1) / 16) + δ ∨
    (a.2 + (w1.val : ℤ) - 8 * (G : ℤ) - uC) / 16 + δ ≤ (if w1 = 0 then -261889 else -261888)

/-- What the view reads of a coefficient of `ψ`: whether it joins the band, and whether its fine arc is inside. -/
def zMark (base vA vB : Fq) : Bool × Bool :=
  (decide ¬ InsideZ (arcOf 18 base vA vB), decide (InsideZ (arcOf 6 base vA vB)))
/-- Whether a coefficient of `ψ'` joins the band. -/
def inBandR (w1 : ZMod 16) (δ uC : ℤ) (base vA vB : Fq) : Prop :=
  ¬ InsideR (arcOf 17 base vA vB) ∨ (mayAt w1 δ uC (arcOf 17 base vA vB) ∧ ¬ mustAt w1 δ uC (arcOf 17 base vA vB))
/-- What the view reads of a coefficient of `ψ'`: whether it joins the band, whether its fine arc is inside, and whether
it counts among those that may take a hint. -/
def rMark (w1 : ZMod 16) (δ uC : ℤ) (base vA vB : Fq) : Bool × Bool × Bool :=
  (decide (inBandR w1 δ uC base vA vB), decide (InsideR (arcOf 6 base vA vB)),
    decide (if inBandR w1 δ uC base vA vB then InsideR (arcOf 6 base vA vB) ∧ mayAt w1 δ uC (arcOf 6 base vA vB)
      else mayAt w1 δ uC (arcOf 17 base vA vB)))

/-- The dealer's view from the marks of all coefficients. -/
def seenOf (w1 : Vec 6 (ZMod 16)) (ζ : Offsets) (zm : Vec 5 (Bool × Bool)) (rm : Vec 6 (Bool × Bool × Bool)) : Seen :=
  let π : Places := (univ.filter fun i => (zm i).1 = true, univ.filter fun k => (rm k).1 = true)
  ⟨w1, ζ, none, π, none, decide (members π ≤ 190 ∧ (∀ i ∈ π.1, (zm i).2 = true) ∧ (∀ k ∈ π.2, (rm k).2.1 = true) ∧
    #{k | (rm k).2.2 = true} ≤ 55)⟩

theorem mayHint_iff (p : Shared) (k : Fin (6 * 256)) (a : ℤ × ℤ) :
    MayHint p k a ↔ mayAt (p.w1 k) (p.delta k) (p.uC k) a := Iff.rfl
theorem mustHint_iff (p : Shared) (k : Fin (6 * 256)) (a : ℤ × ℤ) :
    MustHint p k a ↔ mustAt (p.w1 k) (p.delta k) (p.uC k) a := Iff.rfl

theorem coarseZ_eq (p : Shared) (v : Signer → ModPair) (i : Fin (5 * 256)) :
    coarseZ p (topsOf v) i = arcOf 18 (p.base.1 i) ((v 0).1 i) ((v 1).1 i) := by
  simp only [coarseZ, arcOf, topsOf, topZ_val]
theorem coarseR_eq (p : Shared) (v : Signer → ModPair) (k : Fin (6 * 256)) :
    coarseR p (topsOf v) k = arcOf 17 (p.base.2 k) ((v 0).2 k) ((v 1).2 k) := by
  simp only [coarseR, arcOf, topsOf, topR_val]
theorem fineZ_eq (p : Shared) (v : Signer → ModPair) {i : Fin (5 * 256)} (h : i ∈ (bandAt p v).1) :
    fineZ p (topsOf v) (finesOf p v) i = arcOf 6 (p.base.1 i) ((v 0).1 i) ((v 1).1 i) := by
  simp only [fineZ, arcOf, topsOf, finesOf, fineZ_val _ _ h]
theorem fineR_eq (p : Shared) (v : Signer → ModPair) {k : Fin (6 * 256)} (h : k ∈ (bandAt p v).2) :
    fineR p (topsOf v) (finesOf p v) k = arcOf 6 (p.base.2 k) ((v 0).2 k) ((v 1).2 k) := by
  simp only [fineR, arcOf, topsOf, finesOf, fineR_val _ _ h]

theorem seen_mk_eq {w w' : Vec 6 (ZMod 16)} {ζ ζ' : Offsets} {a a' : Option Top} {b b' : Places}
    {f f' : Option Fine} {p p' : Bool} (h1 : w = w') (h2 : ζ = ζ') (h3 : a = a') (h4 : b = b') (h5 : f = f')
    (h6 : p = p') : Seen.mk w ζ a b f p = Seen.mk w' ζ' a' b' f' p' := by
  subst h1 h2 h3 h4 h5 h6
  rfl

section
variable (p : Shared) (v : Signer → ModPair)

/-- The marks of the coefficients for a test on `p` and the sent values `v`. -/
def zMarks : Vec 5 (Bool × Bool) := fun i => zMark (p.base.1 i) ((v 0).1 i) ((v 1).1 i)
def rMarks : Vec 6 (Bool × Bool × Bool) := fun k =>
  rMark (p.w1 k) (p.delta k) (p.uC k) (p.base.2 k) ((v 0).2 k) ((v 1).2 k)

theorem band_z (i : Fin (5 * 256)) : i ∈ (bandAt p v).1 ↔ (zMarks p v i).1 = true := by
  simp only [bandAt, bandOf, mem_filter, mem_univ, true_and, zMarks, zMark, decide_eq_true_eq, coarseZ_eq]

theorem band_r (k : Fin (6 * 256)) : k ∈ (bandAt p v).2 ↔ (rMarks p v k).1 = true := by
  simp only [rMarks, rMark, decide_eq_true_eq]
  simp only [bandAt, bandOf, mem_filter, mem_univ, true_and, coarseR_eq, inBandR, mayHint_iff, mustHint_iff]

theorem bandAt_eq : bandAt p v = (univ.filter fun i => (zMarks p v i).1 = true,
    univ.filter fun k => (rMarks p v k).1 = true) := by
  refine Prod.ext ?_ ?_
  · ext i; simp only [band_z, mem_filter, mem_univ, true_and]
  · ext k; simp only [band_r, mem_filter, mem_univ, true_and]

theorem accepts_iff : Accepts p (topsOf v) (finesOf p v) ↔
    (members (bandAt p v) ≤ 190 ∧ (∀ i ∈ (bandAt p v).1, (zMarks p v i).2 = true) ∧
      (∀ k ∈ (bandAt p v).2, (rMarks p v k).2.1 = true) ∧ #{k | (rMarks p v k).2.2 = true} ≤ 55) := by
  unfold Accepts
  refine and_congr_right fun _ => ?_
  have hz : (∀ i ∈ (bandAt p v).1, InsideZ (fineZ p (topsOf v) (finesOf p v) i)) ↔
      ∀ i ∈ (bandAt p v).1, (zMarks p v i).2 = true := by
    refine forall₂_congr fun i hi => ?_
    rw [fineZ_eq p v hi]
    simp only [zMarks, zMark, decide_eq_true_eq]
  have hr : (∀ k ∈ (bandAt p v).2, InsideR (fineR p (topsOf v) (finesOf p v) k)) ↔
      ∀ k ∈ (bandAt p v).2, (rMarks p v k).2.1 = true := by
    refine forall₂_congr fun k hk => ?_
    rw [fineR_eq p v hk]
    simp only [rMarks, rMark, decide_eq_true_eq]
  rw [← hz, ← hr]
  refine and_congr_right fun _ => and_congr_right fun hall => ?_
  have e : (univ.filter fun k => MayHint p k (if k ∈ (bandAt p v).2 then fineR p (topsOf v) (finesOf p v) k
      else coarseR p (topsOf v) k)) = univ.filter fun k => (rMarks p v k).2.2 = true := by
    refine Finset.filter_congr fun k _ => ?_
    have mem : k ∈ (bandAt p v).2 ↔ inBandR (p.w1 k) (p.delta k) (p.uC k) (p.base.2 k) ((v 0).2 k) ((v 1).2 k) := by
      rw [band_r]
      simp only [rMarks, rMark, decide_eq_true_eq]
    simp only [rMarks, rMark, decide_eq_true_eq]
    by_cases hk : k ∈ (bandAt p v).2
    · have hin := hall k hk
      rw [fineR_eq p v hk] at hin
      rw [if_pos hk, fineR_eq p v hk, if_pos (mem.1 hk), mayHint_iff]
      exact ⟨fun h => ⟨hin, h⟩, fun h => h.2⟩
    · rw [if_neg hk, coarseR_eq, if_neg (mt mem.2 hk), mayHint_iff]
  exact Iff.of_eq (congrArg (fun S => #S ≤ 55) e)

end

/-- **The dealer's view is its function of the marks.** -/
theorem seen_eq (t : Vec 6 Fq) (c : Fin 256 → ℤ) (r : Piece → ModPair) (ζ : Offsets) (w1 : Vec 6 (ZMod 16))
    (uC : Vec 6 ℤ) : (shownOf t c 2 r ζ w1 uC).1 = seenOf w1 ζ (zMarks (sharedOf t c r ζ w1 uC) (sentOf r ζ))
      (rMarks (sharedOf t c r ζ w1 uC) (sentOf r ζ)) := by
  rw [shownOf_eq]
  have hsend : sender 2 = none := rfl
  refine seen_mk_eq rfl rfl (by rw [hsend]; rfl) (bandAt_eq _ _) (by rw [hsend]; split_ifs <;> rfl) ?_
  refine decide_eq_decide.2 ((accepts_iff _ _).trans ?_)
  rw [bandAt_eq]

end Nunatak.Band.Dealer
