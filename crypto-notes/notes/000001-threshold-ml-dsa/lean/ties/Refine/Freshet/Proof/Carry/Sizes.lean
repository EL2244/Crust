import Refine.Freshet.Proof.Carry.Agree
import Refine.Freshet.Proof.Carry.Values
/-! # Sizes of a session, openings as bytes, and scores under marked weights -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList first)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
namespace Oracle
variable {O : Oracles} {g : Group} {T : Y.Table} {κ : Fin Y.U} {sid : Bytes} {sh : Shape}

/-! ## Sizes -/
/-- The shape sh has the sizes of the setting. -/
structure Sizes (Y : Setting) (g : Group) (sh : Shape) : Prop where
  (views : sh.views = Y.G.V) (span : sh.span = Y.row.L) (keys : sh.keys = Y.K) (keyLots : sh.keyLots = Y.shape.keyLots)
  (spareKeys : sh.spareKeys = Y.spareKeys) (spareNonces : sh.spareNonces = Y.spareNonces) (spares : sh.spares = Y.shape.spares)
  (kept : sh.kept g = Y.G.ny) (lots : sh.lots g = Y.lots) (openingsAt : sh.openingsAt g = 17 * Y.lots)
  (masterAt : sh.masterAt g = 17 * Y.lots + 17 * Y.shape.keyLots) (locksAt : sh.locksAt g = 17 * Y.lots + 17 * Y.shape.keyLots + 17)
  (low : sh.low g = Y.shape.low g) (high : sh.high g = Y.shape.high g) (fresh : sh.fresh g = Y.shape.fresh g)
  (fixed : Y.shape.low g = Y.shape.low (Y.group ⟨[], [], []⟩ (0, 0)) ∧ Y.shape.high g = Y.shape.high (Y.group ⟨[], [], []⟩ (0, 0)))
theorem sizes_like (ok : Y.Ok) (hg : g.s = Y.s) (note : Bytes) (first attempt : ℕ) :
    Sizes Y g { Y.shape with note := note, first := first, attempt := attempt } := by
  have lots := Rows.lots_eq hg
  have keys : Y.shape.keys = Y.K := by
    have := ok.keys.2
    show (Y.K * Y.row.L + Y.row.L - 1) / Y.row.L = Y.K
    rw [Nat.add_sub_assoc this, mul_comm, Nat.mul_add_div this, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  refine ⟨rfl, rfl, keys, rfl, rfl, rfl, rfl, ?_, lots, congrArg (17 * ·) lots, congrArg (17 * · + 17 * Y.shape.keyLots) lots,
    congrArg (17 * · + 17 * Y.shape.keyLots + 17) lots, rfl, rfl, rfl,
    (Rows.low_eq hg).trans (Rows.low_eq rfl).symm, (Rows.high_eq hg).trans (Rows.high_eq rfl).symm⟩
  show Y.shape.kept g = Y.shape.kept _
  unfold Shape.kept; rw [hg]; rfl
theorem shape_like (ok : Y.Ok) (κ : Fin Y.U) : ∃ note first attempt,
    shapeOf (Y.sh κ) = { Y.shape with note := note, first := first, attempt := attempt } :=
  ⟨(shapeOf (Y.sh κ)).note, (shapeOf (Y.sh κ)).first, (shapeOf (Y.sh κ)).attempt, by rw [← (ok.shapes κ).2.1]⟩
theorem sizes_shape (ok : Y.Ok) (hg : g.s = Y.s) : Sizes Y g Y.shape := sizes_like ok hg [] 0 0
theorem sizes (ok : Y.Ok) (hg : g.s = Y.s) (κ : Fin Y.U) : Sizes Y g (shapeOf (Y.sh κ)) := by
  obtain ⟨_, _, _, e⟩ := shape_like ok κ
  rw [e]; exact sizes_like ok hg ..
theorem shape_fits (ok : Y.Ok) (hg : g.s = Y.s) (κ : Fin Y.U) : (shapeOf (Y.sh κ)).Fits g := by
  have := (ok.shapes κ).1
  unfold Shape.Fits at this ⊢
  rw [hg]; exact this
theorem sort_shape (ok : Y.Ok) (κ : Fin Y.U) : Prepare.sort O g (shapeOf (Y.sh κ)) = Prepare.sort O g Y.shape ∧
    sortAll O g (shapeOf (Y.sh κ)) = sortAll O g Y.shape := by
  obtain ⟨_, _, _, e⟩ := shape_like ok κ
  rw [e]; exact ⟨rfl, rfl⟩
theorem width_eq : Y.G.views.Gp * 256 = Y.s.width := Rows.width_eq
theorem freshOf_length (ok : Y.Ok) (hg : g.s = Y.s) (i : Party Y) : (freshOf T κ i).length = Y.shape.fresh g := by
  simp only [freshOf, List.length_append, Rows.flat_length, rowVals_length, List.length_ofFn, Shape.fresh, Rows.lots_eq hg, hg]
  show 17 * Y.lots + 17 + 36 * Y.G.V + 16 + 10 * Y.s.slots = 17 * (Y.lots + 1) + 36 * Y.G.V + 16 + 10 * Y.s.slots
  omega
theorem pointsOf_length (ok : Y.Ok) (hg : g.s = Y.s) (i l : Party Y) : (pointsOf T κ i l).length = Y.shape.low g + Y.shape.high g := by
  rw [pointsOf, List.length_append, lowOf_length ok hg, highOf_length ok hg]
theorem streamsOf_length (ok : Y.Ok) (hg : g.s = Y.s) (l : Party Y) (R : Fresh Y) (m : Party Y) :
    (streamsOf g T κ l R m).length = Y.shape.low g + Y.shape.high g := by
  unfold streamsOf
  split
  · exact pointsOf_length ok hg l m
  · rw [List.length_ofFn, (sizes_shape ok hg).fixed.1, (sizes_shape ok hg).fixed.2]

/-! ## Openings as bytes -/
omit [Lock] in
theorem opIn_seedBytes (op : Op) : opIn (seedBytes (.ofFn op)) = op := funext fun k => by
  rw [opIn, Refine.RangeKeys.seedBytes_cut _ _ (by simp), number_le, Refine.RangeKeys.Bridge.ofFn_get,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide)), ZMod.natCast_zmod_val]
omit [Lock] in
theorem seedBytes_opIn {x : Bytes} (hl : x.length = 51) (h : SeedsFit x) : seedBytes (.ofFn (opIn x)) = x := by
  have := Refine.RangeKeys.Bridge.opBytes_opsOf (n := 1) h 0 (by rw [hl]; rfl)
  rw [show cut x (51 * (0 : Fin 1).val) 51 = x from List.take_of_length_le hl.le] at this
  refine Eq.trans (congrArg (fun o : Op => seedBytes (.ofFn o)) (funext fun k => ?_)) this
  show _ = ((number (cut x (51 * 0 + 3 * k.val) 3) : ℕ) : Fq)
  rw [Nat.mul_zero, Nat.zero_add]; rfl
omit [Lock] in
theorem seedBytes_fit (op : Op) : (seedBytes (.ofFn op)).length = 51 ∧ SeedsFit (seedBytes (.ofFn op)) := by
  have l : (seedBytes (.ofFn op)).length = 51 := by simp [seedBytes]
  refine ⟨l, fun j hj => ?_⟩
  rw [Refine.RangeKeys.seedBytes_cut _ _ (by rw [l] at hj; simpa using hj), number_le]
  exact (Nat.mod_le ..).trans_lt (ZMod.val_lt _)

/-! ## Scores -/
/-- The tests under marked weights give the scores of the model. -/
theorem scores_read (ok : Y.Ok) (hg : g.s = Y.s) (hs : Sizes Y g sh) {i : ℕ} {front u : Bytes} {w : Dealing.Weights Y.G}
    (h : Reads O "freshet/weights" (sid ++ le 1 i ++ front) (u, weightVals w)) :
    let low := 16 * weightCount (Y.shape.low g - 16) 128; let y := testWeights O g sh sid i front
    y = ((weightVals w).take low, (weightVals w).drop low) ∧ ∀ (h : Dealing.Holding Y.G) (m : Masks Y),
      maskedScores (lowOf h m) 128 16 y.1 = .ofFn (h.scores w m).1 ∧ maskedScores (highOf h m) g.s.width 10 y.2 = .ofFn (h.scores w m).2 := by
  intro low y
  have e : y = ((weightVals w).take low, (weightVals w).drop low) := by
    simp only [y, testWeights, hs.low, hs.high]
    rw [h.vals 0 (scores_eq ok hg ⟨0, 0, 0, 0, 0, []⟩ 0 w).1]
  exact ⟨e, fun h m => by rw [e]; exact (scores_eq ok hg h m w).2⟩

end Oracle
end Refine.Freshet.Whole
