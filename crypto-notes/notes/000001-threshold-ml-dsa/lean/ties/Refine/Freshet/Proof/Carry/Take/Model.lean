import Refine.Freshet.Proof.Carry.Joint
import Refine.Freshet.Proof.Carry.Model.Fit
import Freshet.Dealing.Proof.Tests
/-! # The model's party takes a dealing -/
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
namespace Take
variable (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)

/-- The process after it found the dealer i good. -/
def gets (p : Dealing.Process Y.G) (i : Party Y) (y : Got Y) (h : Dealing.Holding Y.G) : Dealing.Process Y.G :=
  { p with got := update p.got i (some (y.1, y.2, h, true)) }
theorem act_take (ok : Y.Ok) {m : Dealing.State Y.G} {κ l i} (hi : i ∉ Y.C) (hd : m.dealt κ i) (hg : (m.proc κ l).got i = none) :
    Common.fixed T (Dealing.act m κ l a (.take i)) =
      PMF.pure (some (), m.put κ l (gets (m.proc κ l) i (DealOut.got (outOf T a.2 κ i)) (heldOf T κ i l))) := by
  have lot (b) : Common.fixed T (Dealing.lot κ i (coinsOf T κ i) b) = PMF.pure (Y.drawn b (drawOf T κ i b).1, (drawOf T κ i b).2) := rfl
  have pass := Dealing.honestPasses Y.G (fit ok).1 (T (.weights κ i (outOf T a.2 κ i).hd)) (coinsOf T κ i) (heldOf T κ i)
    ⟨fun b => (Y.drawn b (drawOf T κ i b).1, (drawOf T κ i b).2), fun _ => rfl⟩ l
  rw [Dealing.act, if_pos ⟨hi, hd, hg⟩, Fix.then (x := coinsOf T κ i) rfl,
    Fix.then (Fix.each_pure (v := fun b => ((outOf T a.2 κ i).cm b, (outOf T a.2 κ i).bodies b)) fun b => rfl),
    Fix.then (Fix.each_pure (v := (outOf T a.2 κ i).listed) fun b => ?_),
    Fix.then (Fix.each_pure (v := heldOf T κ i) fun j => ?_),
    Fix.then (Fix.each_pure (v := (outOf T a.2 κ i).roots) fun j => rfl), Fix.then (x := (outOf T a.2 κ i).hd) rfl,
    Fix.then (x := T (.weights κ i (outOf T a.2 κ i).hd)) rfl, decide_eq_true pass]
  · rfl
  · rw [Dealing.holding, Fix.then (Fix.each_pure lot)]; rfl
  · simp only [Dealing.listed, outOf]; split <;> rfl
theorem below_submit (κ) {i : Party Y} (hi : i ∈ Y.C) (sub m) : below T a k (move (.submit κ i sub)) m =
    PMF.pure (true, { m with sub := update m.sub κ (update (m.sub κ) i (some sub)) }) := by
  rw [below_move, Dealing.host, if_pos hi]; rfl
theorem act_give {m : Dealing.State Y.G} {κ l i sub} (hi : i ∈ Y.C) (hs : m.sub κ i = some sub) (hg : (m.proc κ l).got i = none)
    {hd : Dig} (e : T (.header κ i sub.cm sub.bodies (sub.listed, sub.extra) sub.roots) = hd)
    (rt : T (.root κ i l (T (.salt κ i l)) (sub.held l) (sub.masks l)) = sub.roots l)
    (pass : Dealing.Passes (T (.weights κ i hd)) sub.scores (sub.held l) (sub.masks l) l) :
    Common.fixed T (Dealing.act m κ l a (.give i)) =
      PMF.pure (some (), m.put κ l (gets (m.proc κ l) i ((hd, sub.scores), sub.cm) (sub.held l))) := by
  rw [Dealing.act]
  simp only [hs]
  rw [if_pos ⟨hi, hg⟩, Fix.then (x := hd) (by exact congrArg PMF.pure e), Fix.then (x := T (.weights κ i hd)) rfl,
    Fix.then (x := sub.roots l) (by exact congrArg PMF.pure rt), decide_eq_true ⟨rfl, pass⟩]
  rfl
/-- The reduction submits a dealing that passes, and has it given. -/
theorem below_give {m : Dealing.State Y.G} {κ} {l i : Party Y} {sub} (hl : l ∉ Y.C) (hi : i ∈ Y.C) (hg : (m.proc κ l).got i = none)
    (rt : T (.root κ i l (T (.salt κ i l)) (sub.held l) (sub.masks l)) = sub.roots l)
    (pass : Dealing.Passes (T (.weights κ i (T (.header κ i sub.cm sub.bodies (sub.listed, sub.extra) sub.roots)))) sub.scores
      (sub.held l) (sub.masks l) l) {α : Type} {v : α} :
    below T a k (do let _ ← move (.submit κ i sub); let _ ← ask κ l (.give i); pure v) m =
      PMF.pure (v, ({ m with sub := update m.sub κ (update (m.sub κ) i (some sub)) } : Dealing.State Y.G).put κ l (gets (m.proc κ l) i
        ((T (.header κ i sub.cm sub.bodies (sub.listed, sub.extra) sub.roots), sub.scores), sub.cm) (sub.held l))) := by
  rw [below_bind, below_submit _ _ _ _ hi, PMF.pure_bind, below_bind, below_ask _ _ _ _ hl,
    act_give T a (sub := sub) hi (by simp only [update_self]) (by exact hg) rfl rt pass, PMF.pure_bind, below_pure]

end Take
end Refine.Freshet.Whole
