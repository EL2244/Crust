import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Sharing
import Refine.Freshet.Proof.Bridge.Layout
import Refine.Freshet.Proof.Carry.Values.Scores
import Refine.Freshet.Proof.Carry.Forms
/-! # Values of the model as rows, and the oracles of a call -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {g : Group} {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U}
theorem coords_ofVals (ok : Y.Ok) (v : Vals) (p : ℕ) (c : Fin 9) : Y.coords (ofVals v p) c = v[p + c.val]! := Rows.coords_ofVals ok v p c
theorem ofVals_rowVals (ok : Y.Ok) (r : Fin Y.G.V → Fin 4 → F) (v k) : ofVals (rowVals r) (36 * v.val + 9 * k.val) = r v k := Rows.ofVals_rowVals ok r v k
theorem rowVals_length (r : Fin Y.G.V → Fin 4 → F) : (rowVals r).length = 36 * Y.G.V := Rows.rowVals_length r
theorem lowOf_length (ok : Y.Ok) (hg : g.s = Y.s) (h m) : (lowOf (Y := Y) h m).length = Y.shape.low g := (Rows.lowOf_len h m).trans (Rows.low_eq hg).symm
theorem highOf_length (ok : Y.Ok) (hg : g.s = Y.s) (h m) : (highOf (Y := Y) h m).length = Y.shape.high g := (Rows.highOf_len h m).trans (Rows.high_eq hg).symm
/-- Rows of the right lengths are the rows of the holding that they give. -/
theorem rows_holdingFrom (ok : Y.Ok) (hg : g.s = Y.s) {low high : Vals} (hl : low.length = Y.shape.low g) (hh : high.length = Y.shape.high g) (x : Bytes) :
    lowOf (holdingFrom Y low high x).1 (holdingFrom Y low high x).2 = low ∧ highOf (holdingFrom Y low high x).1 (holdingFrom Y low high x).2 = high :=
  Rows.rows_holdingFrom ok hg hl hh x
/-- The scores of the code are the scores of the model. -/
theorem scores_eq (ok : Y.Ok) (hg : g.s = Y.s) (h : Dealing.Holding Y.G) (m : Masks Y) (w : Dealing.Weights Y.G) :
    let low := 16 * weightCount (Y.shape.low g - 16) 128
    (weightVals w).length = low + 10 * weightCount (Y.shape.high g - 10) g.s.width ∧
    maskedScores (lowOf h m) 128 16 ((weightVals w).take low) = List.ofFn (h.scores w m).1 ∧
    maskedScores (highOf h m) g.s.width 10 ((weightVals w).drop low) = List.ofFn (h.scores w m).2 := Rows.scores_eq ok hg h m w
/-- Scores read from a header lie on polynomials of both degrees. -/
theorem scoresIn_onPolys (ok : Y.Ok) (hg : g.s = Y.s) (i : Party Y) (front : Bytes) : (scoresIn (Y := Y) g (i + 1) front).OnPolys :=
  Rows.scoresIn_onPolys ok hg i front
/-- The polynomial through a value at zero and the corrupt points. -/
theorem through_poly (ok : Y.Ok) (v : Op) (coef : Fin Y.G.f → Op) (l : Party Y) :
    through v (fun c => Dealing.poly (G := Y.G) v coef c) l = Dealing.poly (G := Y.G) v coef l := Rows.through_poly ok v coef l
/-- A mark answers its input, and an input with no mark gets the answer of O. -/
theorem marked_g {O : Oracles} {k : Mark} {s : String} {x : Bytes} (hs : ∀ s', label s' = label s → (k s' x).isSome → s' = s) :
    (marked O k).g (label s) x = ((k s x).elim (O.g (label s) x) fun e => (e.1[·]!)) ∧
    (marked O k).gq (label s) x = ((k s x).elim (O.gq (label s) x) fun e => (fix 64 e.1, fun i => e.2[i.val]!)) ∧
    ∀ n, (marked O k).values (label s) x n = (k s x).elim (O.values (label s) x n) fun e => (e.2[·]!) := Oracle.marked_reads hs
/-- The byte forms are one to one. -/
theorem form_injective (ok : Y.Ok) {sid own : Bytes} {pd : Dig} {z z' : Point Y.G} {y} (h : form κ sid own pd z = some y)
    (h' : form κ sid own pd z' = some y) : z = z' := Oracle.form_inj ok h h'

end Refine.Freshet.Whole
