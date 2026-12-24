import RobustTables.Proof.Whole.Plan
import RobustTables.Proof.Batches.Program.Shape

/-! # A description gives the points of the run that it follows -/
noncomputable section
namespace RobustTables.Whole.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Joint}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Describing
theorem wire_bare {G : SeedEngine.Setting} {P : G.Program} {k : Kind G.H G.σ} {w : G.Wire k} (none' : ∀ s, G.Car s → False) (hp : P.Placed False w) (o : Option G.H)
    (h : G.Hand) (e : G.Replies) : P.wire w o h e = k.pts.at (k.slot w.slot) o (fun U => w.piece U (h.t U) (fun s c => (none' s c).elim) e) + w.const e := by
  have a (U : Finset G.H) : P.within U h.vals = fun s c => (none' s c).elim := funext₂ fun s c => (none' s c).elim
  have b : ∑ s, ∑ c, ((w.carried s c e).map fun m => m.map (h.car s c)).getD 0 = 0 := sum_eq_zero fun s _ => sum_eq_zero fun c _ => (none' s c).elim
  have c : ∑ s, ∑ l, ((w.lasting s l e).map fun m => m.map (h.las s l)).getD 0 = 0 := sum_eq_zero fun s _ => sum_eq_zero fun l _ => by
    cases z : w.lasting s l e with
    | none => rfl
    | some m => exact (hp.2 s l e (by rw [z]; rfl)).1.elim
  rw [Program.wire, b, c, add_zero, add_zero]
  simp only [a]
/-- A wire with no lasting part reads the streams and the replies alone. -/
theorem wire_plain {P : (F.setting C C').Program} {k : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (hp : P.Placed False w) (o : Option p.Party)
    (h : (F.setting C C').Hand) (e : (F.setting C C').Replies) :
    P.wire w o h e = k.pts.at (k.slot w.slot) o (fun U => w.piece U (h.t U) (fun _ c => c.elim) e) + w.const e :=
  (wire_bare (G := F.setting C C') (fun _ c => Empty.elim c) hp o h e).trans (by congr; funext U; congr; funext _ c; exact c.elim)
variable {X : Rules F C C'} {d : Told F} {v : (F.setting C C').Live}
/-- The strings give the replies of the view. -/
theorem values_eq (h : Follows X d v) : d.values X = v.req.prog.replies v.view.seen := by
  funext x
  have read := h.read
  rw [h.prog] at read
  simp only [Told.values, Program.replies, Program.reply, h.prog]
  generalize (d.order.program (X.layout d.order)).when (.prog x) = r
  rcases r with _ | r
  · refine Eq.trans ?_ (rfl : (0 : (F.setting C C').Msg) (.prog x) = _)
    cases (d.replies[0 - 1]?).bind (X.read (d.order.program (X.layout d.order)) 0) with
    | none => rfl
    | some m => exact if_neg fun z => z.2.1 rfl
  rw [Nat.add_sub_cancel]
  by_cases c : r < d.replies.length
  · have := read r c
    rw [List.getElem?_eq_getElem c, Option.bind_some]
    cases z : X.read (d.order.program (X.layout d.order)) (r + 1) d.replies[r] with
    | none => rw [z] at this; cases this
    | some m => rw [z] at this; exact congrFun (Option.some.inj this) (.prog x)
  · have len : v.view.seen.length ≤ r := by
      rw [View.seen, List.length_map]; exact (show v.view.steps.length = _ from h.len).le.trans (not_lt.1 c)
    rw [List.getElem?_eq_none (not_lt.1 c), Seen.step, if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel, List.getElem?_eq_none len]
    rfl
/-- Two results with the same points and values give the same items. -/
theorem owned_congr {o o' : (F.setting C C').Result} (h : ∀ s y, (o.held s y).map (fun u => (u.point, u.value)) = (o'.held s y).map fun u => (u.point, u.value))
    (i y) : owned o i y = owned o' i y := by
  have a (s y) : (o.held s y).map (·.point) = (o'.held s y).map (·.point) := by
    have := congrArg (Option.map Prod.fst) (h s y)
    simpa only [Option.map_map, comp_def] using this
  have b (s y) : (o.held s y).bind (·.value) = (o'.held s y).bind (·.value) := by
    have := congrArg (Option.bind · Prod.snd) (h s y)
    simpa only [Option.bind_map, comp_def] using this
  cases y <;> simp only [owned, a, b]
theorem owned_eq (h : Follows X d v) (t : (F.setting C C').Table) (j i y) : owned (d.result X (t.src d.rid) j) i y = owned (v.result t j) i y := by
  refine owned_congr (fun s y => ?_) i y
  simp only [Told.result, Live.result, values_eq h, h.prog]
  cases z : (d.order.program (X.layout d.order)).out s y with
  | none => rfl
  | some u =>
    have p := (Wiring.placed_out s y u z).1
    simp only [Option.map_some, wire_plain p, Live.world, Program.mine, h.rid]
end Describing

theorem faithful : Faithful := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ t j h i y => Describing.owned_eq h t j i y
end RobustTables.Whole.Hop

namespace RobustTables.Whole
theorem described : Described := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t j a b c e _ i y => Hop.Describing.owned_eq ⟨a, b, c, e⟩ t j i y

end RobustTables.Whole
