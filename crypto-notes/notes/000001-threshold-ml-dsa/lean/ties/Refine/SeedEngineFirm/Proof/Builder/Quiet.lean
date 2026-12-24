import Refine.SeedEngineFirm.Proof.Builder.Growing
import Refine.SeedEngine.Proof.Full.Rules.Built
/-! # What most calls leave alone -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec snoc need told addNode addShown addStep addLine Makes snoc_val)
open Full (Firm Fine drawnIn drawn apart maskedIn masked opened addRow addNodes lateAt)
variable {c d e : Program} {n : ℕ}

/-- The firm part, the marks of growth, the rounds, ties and numbers, and the named check ring. -/
def key (c : Program) := (c.plan.firm, c.growth.nodes, c.growth.covered, c.plan.rounds, c.plan.weighed, c.plan.ties, c.plan.numbers, c.wide)
def Quiet (c d : Program) : Prop := key d = key c
namespace Quiet
theorem refl (c : Program) : Quiet c c := rfl
variable (h : Quiet c d)
include h
theorem same (x : key e = key d := by rfl) : Quiet c e := x.trans h
theorem need (p : Prop) : Quiet c (need d p) := h.same
theorem addNode (x : Node) : Quiet c (addNode x d).2 := h.same
theorem addShown (r k t b) : Quiet c (addShown r k t b d).2 := h.same
theorem addRow (L : Line) : Quiet c (addRow L d) := h.same
theorem addStep (s : Step) : Quiet c (addStep s d).2 := h.same
theorem told (s : Step) : Quiet c (told s d).2 := h.same
theorem drawnIn (u y r k a b) : Quiet c (drawnIn u y r k a b d).2 := h.same
theorem apart (u r k s o) : Quiet c (apart u r k s o d).2 := h.same
theorem maskedIn (s y k a) : Quiet c (maskedIn s y k a d).2 :=
  addStep (d := (addNodes _ (Build.addShown _ _ _ _ (Full.drawnIn _ _ _ _ _ _ d).2).2).2) h.same _
theorem opened (f U t i) : Quiet c (opened f U t i d).2 := ((h.need _).told _).addRow _
theorem keepIn (f U t a) : Quiet c (Full.keepIn f U t a d).2 := ((h.need _).maskedIn ..).addRow _
theorem keepDot (x U t) : Quiet c (Full.keepDot x U t d).2 := ((h.need _).maskedIn ..).addRow _
theorem packed (on : Bool) : Quiet c { d with packs := on } := h.same
theorem lateAt (x t on) : Quiet c (lateAt x t on d).2 := by
  have a (x U t) (y : Program) (hy : Quiet c y) (s : Usize) (b : Bool) (L : Line) :
      Quiet c (Full.addRow L { (Full.keepDot x U t y).2 with slot := s, packs := b }) := by
    have := hy.keepDot x U t
    generalize (Full.keepDot x U t y).2 = z at *
    exact this.same
  exact a _ _ _ _ (need (d := { d with slot := _, packs := _, growth.ahead := _ }) h.same _) _ _ _
omit h in
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, Quiet c d → Quiet c (f x d).2) : ∀ (l : List α) d, Quiet c d →
    Quiet c (l.mapM (m := Makes) f d).2
  | [], _, h => h
  | x :: l, d, h => by rw [Full.mapM_cons']; exact mapM f hf l _ (hf x d h)
end Quiet
/-- The calls that change ties, numbers, the check ring, names or rules, or that differ in firm programs. -/
def Loud : Full.Call → Prop
  | .first (.tie _) | .first (.numbers ..) | .tieParts _ | .first (.checkRing _) | .named .. | .tag _ | .check _ | .grow | .late .. => True
  | _ => False
theorem quiet_call (x : Full.Call) (hx : Fine c x) (h : ¬ Loud x) : Quiet c (x.next c) := by
  have a := Quiet.refl c
  cases x
  case first x =>
    cases x <;> simp only [Full.Call.next, Build.Call.next]
    case tie | numbers | checkRing => exact absurd trivial h
    case sourceUp | sourceDown | sourceSmall | keepUnder => exact hx.elim
    case paired =>
      unfold Full.paired
      dsimp only
      split
      exacts [a.apart .., (a.apart ..).apart ..]
    case input => exact (a.need _).maskedIn ..
    case keep => exact a.keepIn ..
    case «open» => exact a.opened ..
    case sourceInAll => exact Quiet.mapM _ (fun _ _ e => e.apart ..) _ _ a
    all_goals exact a.same
  case tieParts | named | tag | check | grow | late => exact absurd trivial h
  case keepIn => exact a.keepIn ..
  case keepDot => exact a.keepDot ..
  all_goals exact a.same
/-- What a call that is no tally and no grow leaves of these parts. -/
structure Calm (c d : Program) : Prop where
  firm : bareTallies d.plan = bareTallies c.plan ∧ firmBits d.plan = firmBits c.plan
  growth : d.growth.nodes = c.growth.nodes ∧ ∀ i : ℕ, d.growth.covered.val[i]! = c.growth.covered.val[i]!
  rounds : d.plan.rounds = c.plan.rounds ∧ d.plan.weighed = c.plan.weighed
  lists : c.plan.ties.val <+: d.plan.ties.val ∧ c.plan.numbers.val <+: d.plan.numbers.val
theorem Quiet.firm (h : Quiet c d) : d.plan.firm = c.plan.firm := congrArg (·.1) h
theorem Quiet.wide (h : Quiet c d) : d.wide = c.wide := congrArg (·.2.2.2.2.2.2.2) h
theorem Quiet.calm (h : Quiet c d) : Calm c d := by
  simp only [Quiet, key, Prod.mk.injEq] at h
  obtain ⟨a, b, e, f, g, i, j, -⟩ := h
  exact ⟨by unfold bareTallies Batch.tallies firmBits; rw [a]; exact ⟨rfl, rfl⟩, ⟨b, by rw [e]; exact fun _ => rfl⟩, ⟨f, g⟩, by rw [i, j]; simp⟩
theorem Calm.trans (a : Calm c d) (b : Calm d e) : Calm c e :=
  ⟨⟨b.firm.1.trans a.firm.1, b.firm.2.trans a.firm.2⟩, ⟨b.growth.1.trans a.growth.1, fun i => (b.growth.2 i).trans (a.growth.2 i)⟩,
    ⟨b.rounds.1.trans a.rounds.1, b.rounds.2.trans a.rounds.2⟩, a.lists.1.trans b.lists.1, a.lists.2.trans b.lists.2⟩
theorem calm_settle (h : Firm c n) : Calm c (Full.settle c) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, fun i => ?_⟩, ⟨rfl, rfl⟩, List.prefix_rfl, List.prefix_rfl⟩
  have := h.lines_le; have := h.small; have := h.grown.1
  show (vec (c.growth.covered.val ++ _)).val[i]! = _
  rw [Build.vec_val (by simp; omega)]
  by_cases o : i < c.growth.covered.val.length
  · exact Full.get_left _ o
  · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (not_lt.1 o), List.getElem?_eq_none (not_lt.1 o),
      List.getElem?_replicate]
    split <;> rfl
theorem Calm.wires (a : Calm c d) : (tallies d.plan).map (·.wires) = (tallies c.plan).map (·.wires) := by
  simpa [bareTallies, Function.comp_def, tallies_same] using congrArg (List.map (·.wires)) a.firm.1

end Refine.SeedEngineFirm.Builder
