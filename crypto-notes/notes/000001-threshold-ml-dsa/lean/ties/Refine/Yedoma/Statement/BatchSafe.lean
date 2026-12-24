import Refine.Yedoma.Statement.Batch
import Refine.Yedoma.Statement.Laid
/-! # No reply makes a preparer or the coordinator panic in a batch -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine (keys.Keys name.Request)
open Refine.SeedEngine (Either)
open Common (q)
open profile (Kind)
variable [X : Engine] (E : Sight)

/-- The residues of a part of kind k. -/
def Held.Fits (p : Profile) (k : Kind) (h : Held) : Prop :=
  let n := (shape k).places
  Residues q n h.y ∧ h.summands.length = p.leaders ∧ (∀ l ∈ h.summands, Residues q n l) ∧ Residues q (if 0 < p.leaders then n else 0) h.own
/-- What a preparer holds beside its run, where worked r says that the work after round r is done. -/
structure Mind.Holds (b : Mind) (worked : ℕ → Prop) : Prop where
  lists : b.held.length = 3 ∧ b.held[0]!.length = b.o.kept.length ∧ b.held[1]!.length = b.o.fresh.length
  carried : List.Forall₂ (fun h x => h.Fits b.p x.2) b.held[2]! b.o.carried
  new : worked b.layout.rounds[0]! → (∀ h ∈ b.held[0]!, h.Fits b.p .Kept) ∧ ∀ h ∈ b.held[1]!, h.Fits b.p .Fresh
  gates : worked 1 ∨ b.o.gates = 0 → Residues q (b.o.gates * 1536) b.gates
/-- **The invariant of a batch** on the order o: the layout stands against the net of the run, and the work
of all rounds so far is done. -/
def Batch.Good (p : Profile) (o : Order) (b : Batch) : Prop := ∃ x U carried, E.Runs b.run x ∧ b.mind.layout.Stands x.net U carried ∧
  b.mind.p = p ∧ b.mind.o = o ∧ b.mind.me = x.me ∧ U.val < 2 ^ p.n ∧ o.online &&& U = o.online ∧ (x.stage = .joined → x.done = 0) ∧
  b.mind.Holds fun r => x.stage ≠ .joined ∧ r ≤ x.done
/-- The outputs have the counts of the order and the shapes of the profile. -/
def Outputs.Fit (p : Profile) (o : Order) (x : Outputs) : Prop :=
  (x.kept.length = o.kept.length ∧ x.fresh.length = o.fresh.length ∧ x.attempts.length = o.attempts.length ∧ x.gates.length = o.gates) ∧
  (∀ y, some y ∈ x.kept → y.Fits p ∧ y.kind = .Kept) ∧ (∀ y, some y ∈ x.fresh → y.Fits p ∧ y.kind = .Fresh) ∧
  (∀ y, some y ∈ x.attempts → y.Fits p) ∧ ∀ y ∈ x.gates, y.Fits p

/-- **Under the laws, a preparer's steps return on all replies**, and keep the invariant unless they refuse. -/
def BatchReturns : Prop := ∀ [Engine] E, Laws E → ∀ (G : Group) k, Either k →
  (∀ salt (r : name.Request) (o : Order) carried, o.Formed → r.body.val.length < 2 ^ 32 → r.preparers.val < 2 ^ G.profile.n →
    o.online &&& r.preparers = o.online → (∀ x ∈ carried, Part.Fits G.profile x) →
    ∃ a ∈ Batch.start G k salt r o carried, ∀ x ∈ a.toOption, x.1.Good E G.profile o) ∧
  ∀ o b, Batch.Good E G.profile o b → b.waits ≠ none ∧ ∀ reply,
    (∃ a ∈ Batch.step G k reply b, a.1.toOption ≠ none → a.2.Good E G.profile o) ∧
    ∃ a ∈ b.finish reply, ∀ x ∈ a.toOption, x.Fit G.profile o

/-- The layout stands against the net of the relay. -/
def Watch.Good (o : Order) (w : Watch) : Prop := ∃ n R k U carried, E.Relays w.relay n R k ∧ n.last ≤ R ∧ w.layout.Stands n U carried ∧
  w.layout.order = o
/-- **So do the coordinator's steps.** -/
def WatchReturns : Prop := ∀ [Engine] E, Laws E →
  (∀ G t r (o : Order) (carried : List (Origin × New)), o.Formed → (∀ x ∈ carried, x.2.turn < lanes) →
    ∃ a ∈ Watch.new G t r o carried, ∀ w ∈ a.toOption, w.Good E o) ∧
  ∀ o w, Watch.Good E o w → (∀ m, ∃ a ∈ Watch.round m w, a.1.toOption ≠ none → a.2.Good E o) ∧
    ∃ a ∈ w.seen, ∀ x ∈ a, x.kept.length = o.kept.length ∧ x.fresh.length = o.fresh.length ∧ x.attempts.length = o.attempts.length

end Refine.Yedoma
