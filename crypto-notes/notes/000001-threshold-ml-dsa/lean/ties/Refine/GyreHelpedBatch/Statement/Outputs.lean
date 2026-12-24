import Refine.GyreHelpedBatch.Statement.Circuit
import Refine.GyreHelpedBatch.Statement.Engine
/-! # The outputs of the circuit: once, void on false results, and on to a sender

`Once` and `Voids` hold in each state of the program `Attempts`. The clauses of `Voids` speak of calls that return. `Hands` joins the circuit
to a helper and goes on to the sender of the hand-off, with the steps of the caller written out: it gives the helper the view of its own
row and takes the outputs of all groups into one sender. `Statement/Prepare` shows that the public calls take these steps, up to 70 groups. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

abbrev attempts := circuit.Attempts.Insts.Gyre_helpedShowsProgram
/-- Outputs that hold no point and no opened value. -/
def NoPoints (r : circuit.Ready) : Prop := [r.xi.val, r.x.val, r.e.val, r.m.val] = [[], [], [], []] ∧ r.d.val = []
/-- **Once.** Before the last of the 13 rounds, and after a hand-out, `ready` gives no point and changes nothing. A hand-out sets the
flag and changes nothing else. After the last round `ask` and `take` change nothing, so the flag stays. -/
def Once : Prop := ∀ a : circuit.Attempts, a.done ⦃ b => b = true ↔ 13 ≤ a.round.val ⦄ ∧
  (a.handed = true ∨ a.round.val < 13 → a.ready ⦃ r a' => NoPoints r ∧ a' = a ⦄) ∧
  (∀ r a', a.handed = false → 13 ≤ a.round.val → a.ready = ok (r, a') → a' = { a with handed := true } ∧ r.void = a.void) ∧
  (13 ≤ a.round.val → (∀ f, attempts.ask a f ⦃ v a' f' => v.val = [] ∧ a' = a ∧ f' = f ⦄) ∧ ∀ outs, attempts.take a outs = ok a)

/-- The flag and the count of lanes stay, and each void lane stays void. -/
def Stays (a a' : circuit.Attempts) : Prop :=
  a'.handed = a.handed ∧ a'.lanes = a.lanes ∧ ∀ s : ℕ, a.void.val[s]? = some true → a'.void.val[s]? = some true
/-- The result does not fit its show at lane `s`: it is of the other kind, or it opens no value below `q` there. -/
def Misfits (d : circuit.Dest) (s : ℕ) : shows.Out → Prop
  | .Kept _ => circuit.Attempts.opened_index d ≠ ok none
  | .Opened w _ => circuit.Attempts.opened_index d = ok none ∨ ∀ v ∈ w.val[s]?, q ≤ v.val
/-- **False results void their lanes.** A wrong count of results voids all lanes, a result that does not fit voids its lane, and no
later call undoes this. -/
def Voids : Prop := ∀ a : circuit.Attempts, (∀ f v a' f', attempts.ask a f = ok (v, a', f') → Stays a a') ∧
  ∀ (outs : Slice shows.Out) a', attempts.take a outs = ok a' → Stays a a' ∧ (a.round.val < 13 → ∀ s < a.lanes.val,
    (outs.val.length ≠ a.dests.val.length ∨ ∃ i : ℕ, ∃ d ∈ a.dests.val[i]?, ∃ o ∈ outs.val[i]?, Misfits d s o) →
      a'.void.val[s]? = some true)

/-! ## From a batch to a sender -/

abbrev Groups := shows.Many circuit.Attempts
abbrev groupsOf : shows.Program Groups := shows.Many.Insts.Gyre_helpedShowsProgram attempts
def asVec {α : Type} (l : List α) : Result (alloc.vec.Vec α) := if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic
/-- The caller makes a helper for `B` groups. -/
def makeHelper [Streams] (geo : pack.Geometry) (p : key.Public) (k : key.HelperKey) (B : ℕ) (task seed : Array U8 32#usize) :
    Result (engine.Helper Groups) := do
  let view ← geo.to_points.index_usize k.me >>= shows.View.of
  let a ← circuit.Attempts.for_key view p
  let m ← asVec (List.replicate B a) >>= shows.Many.of attempts
  engine.Helper.new groupsOf geo k.me k.peers p.kid task seed m
/-- The caller takes the outputs of all groups and makes a sender of them. -/
def makeSender [Streams] (p : key.Public) (k : key.HelperKey) (x : engine.Helper Groups) :
    Result (Option hand_off.Sender × engine.Helper Groups) := do
  let (lent, back) ← x.program_mut groupsOf
  match lent with
  | none => ok (none, back none)
  | some m => do
    let l ← m.parts.val.mapM circuit.Attempts.ready
    let parts ← asVec (l.map (·.2))
    let groups ← asVec (l.map (·.1))
    let kid ← engine.Helper.impl.kid groupsOf x
    let rid ← engine.Helper.impl.rid groupsOf x
    let shape ← engine.Helper.impl.shape groupsOf x
    let s ← hand_off.Sender.new p k kid rid shape groups
    ok (s, back (some { m with parts := parts }))
/-- **A signing batch, up to its sender.** A helper on `B` groups follows the model's plan on the model's circuit. Its caller gets a sender
exactly when the plan has passed. That sender holds the plan's result with no group marked, and with a group or more a second try gives none. -/
def Hands : Prop := Wide → ∀ (X : Streams) O, Draws X O → ∀ (P : Setting) p, IsPublic p P → ∀ geo, IsGeometry geo ⟨P.m, P.h, P.k⟩ →
  ∀ k (y : HelperKey P), IsHelperKey k y → ∀ (B : ℕ) (task seed : Array U8 32#usize), B < 2 ^ 32 →
  let w : Part ⟨P.m, P.h, P.k⟩ (Fin B → Circuit.Out P.k Fq) :=
    ⟨y.me, y.peer, P.kid, bytes task.val, bytes seed.val, sizes P.k B, Circuit.groups (At P.k (helperPt y.me)) B P.a.2⟩
  ∃ R : engine.Helper Groups → Helper ⟨P.m, P.h, P.k⟩ → Prop, makeHelper geo p k B task seed ⦃ x => R x (.new _) ⦄ ∧ ∀ x z, R x z →
    (∀ b : Slice U8, Small b.val →
      x.round groupsOf geo b ⦃ r x' => Gives Sent r (z.round O w (bytes b.val)).1 ∧ R x' (z.round O w (bytes b.val)).2 ⦄) ∧
    makeSender p k x ⦃ s x' => match s with
      | some s => z.stage = .passed ∧ (∃ o, z.node O w = .pass o ∧ IsSender s ⟨y, z.rid, ofFn fun b => (readyOf (o b), false), P.kid⟩) ∧
          makeSender p k x' ⦃ s' _ => B ≠ 0 → s' = none ⦄
      | none => z.stage ≠ .passed ⦄
/-- **The values that a sender reads**, written out for a reader to compare with the game's hand-off (`Statement/Play` proves the link), the
counts, which are those of the game's plan, and the cap of a batch, which admits 61 groups, or 70 at one lane. -/
def AsInGame : Prop := (∀ {κ N : ℕ} (o : Circuit.Out κ Fq) (K : Fin N → Fin 284 → F11), (readyOf o).outputs K =
    (o.xi, o.x, GyreHelped.Layer.packE o.e, GyreHelped.Layer.packMask (fun i => (o.m i).value), fun i =>
      GyreHelped.Layer.dot lock (K i) (lock.pack (GyreHelped.Layer.packE o.e, o.xi, o.x)))) ∧
  (∀ κ B, (sizes κ B).randoms = B * Circuit.size κ ∧ (sizes κ B).covers = B * Circuit.shows κ ∧
    ((sizes κ B).randoms + (sizes κ B).covers ≤ 2 ^ 24 ↔ B ≤ if κ = 1 then 70 else 61)) ∧
  ∀ (p : Setup) L expandA (ω : Table p L) (x : Proc p p.κ) V j ns, x.party = .inl j → x.nonces = some ns →
    let τ := fun k => (x.held ω (.inl (x.task, ns)) V k).1
    x.signPlan expandA ω V = batch p.toGeometry (At p.κ (helperPt j)) (sizes p.κ x.task).randoms (sizes p.κ x.task).covers (τ 0) (τ 1)
      (Circuit.groups (At p.κ (helperPt j)) x.task.val (expandA x.pk.1) (τ 0))
end Refine.GyreHelpedBatch
