import Refine.ChainLocked.Spec.Votes
/-! # The votes that a node holds until they give a certificate -/
noncomputable section
namespace Refine.ChainLocked.Spec
open Common Rust Classical
open _root_.Consensus (Suite Proposal)
open Refine.Chain (SignedBy)
open Refine.Freshet.Spec Refine.Maps
open Refine.Freshet (Lock)
variable [Lock] (S : Suite) (O : Oracles) (C : Scope)

/-- For one kind of vote: the plain signatures, the certificate, and the message for the engine until it has shown it. -/
structure Kind where (plain : List (Option Bytes)) (done : Option Cert) (unseen : Option Bytes)
/-- The votes on one message. The kind false is that of notarize votes, and true that of finalize votes. -/
structure Gather where
  (message : Bytes) (rows : Rows) (signed : List (Option Bytes)) (shares : Shares) (kind : Bool → Kind)
/-- The gathers by view, and the strikes against each member. -/
structure State where (gathers : List (ℕ × List Gather)) (strikes : List ℕ)
/-- What the voter reads, the messages handed to the engine, the mark of a fault, and the time. -/
structure Env where (notes : Notes) (out : List Bytes) (fault : Bool) (now : ℕ)

namespace Gather
def new (M : Bytes) : Gather :=
  ⟨M, .new O C.s C.tab M, .replicate C.s.n none, .new O C.s C.tab M, fun _ => ⟨.replicate C.s.n none, none, none⟩⟩
variable (g : Gather)
def set (k : Bool) (x : Kind) : Gather := { g with kind := Function.update g.kind k x }
/-- Takes the vote of member i, and tells whether it is malformed. A second row or share of a member is passed over. -/
def add (k : Bool) (i : ℕ) : Held → Bool × Gather
  | .plain σ => (false, g.set k { g.kind k with plain := (g.kind k).plain.set i (some σ) })
  | .row σ x => match g.rows.add C.s (i + 1) x with
    | .ok rows => (false, { g with rows, signed := g.signed.set i (some σ) })
    | .error e => (decide (e = .Malformed), g)
  | .share x => match g.shares.add C.s (i + 1) x with
    | .ok shares => (false, { g with shares })
    | .error e => (decide (e = .Malformed), g)
/-- The signatures of these parties alone. -/
def chosen (who : List ℕ) : List (Option Bytes) := g.signed.zipIdx.map fun x => if x.2 + 1 ∈ who then x.1 else none
/-- What the head opens, if the first f + 1 of these parties signed for it. -/
def fixed (head : Bytes) (who : List ℕ) : Option Opened :=
  ((readClaim O C.s g.message head).toOption.filter fun c => ∀ i ∈ who.take (C.s.f + 1),
    ∃ σ ∈ g.signed[i - 1]!, SignedBy S C.K C.d (c.body O i) (i - 1) σ).map (·.accept)
end Gather

/-- The parties from 1 on, those with fewer strikes first. -/
def order (strikes : List ℕ) : List ℕ := (List.range' 1 strikes.length).mergeSort fun i j => strikes[i - 1]! ≤ strikes[j - 1]!
def strike (strikes who : List ℕ) : List ℕ := who.foldl (fun l i => l.set (i - 1) (min (l[i - 1]! + 1) (2 ^ 32 - 1))) strikes

/-- A gather at work, with the strikes and the rest of the node. -/
structure Work where (g : Gather) (strikes : List ℕ) (env : Env)
namespace Work
variable (w : Work) (view : ℕ) (order : List ℕ)
/-- A notarization of form 1, once T rows open. False rows are struck, and the head is noted for the voter. If f + 1 held
signatures do not fix the head, the node marks a fault. -/
def salted : Option Cert × Work :=
  match w.g.rows.open O C.s order with
  | (none, rows) => (none, { w with g := { w.g with rows } })
  | (some (head, who), rows) =>
    let w := { w with g := { w.g with rows }, strikes := strike w.strikes (rows.tally.falseRows O C.s) }
    match quorumList (w.g.chosen who), w.g.fixed S O C head who with
    | none, _ => (none, w)
    | some _, none => (none, { w with env := { w.env with fault := true } })
    | some l, some o => (some (.salted l (head.drop 64)),
        { w with env := { w.env with notes := w.env.notes.open view ⟨w.g.message, head, o⟩ } })
/-- A finalization of form 2, on the table and the noted notarization of this message. Missed shares and false rows are struck. -/
def signed : Option Cert × Work :=
  match C.session.table, w.env.notes.openedOn view w.g.message with
  | some T, some (_, o) =>
    match w.g.shares.assemble O T o C.coins order with
    | (none, shares) => (none, { w with g := { w.g with shares } })
    | (some (fin, missed), shares) => (some (.signed fin),
        { w with g := { w.g with shares }, strikes := strike (strike w.strikes missed) (shares.tally.falseRows O C.s) })
  | _, _ => (none, w)
/-- The certificate of kind k, unless there is one: a list if a quorum of plain votes is in, else the form with locks. It goes
to the engine behind the tag and the encoded proposal. -/
def make (head : Bytes) (k : Bool) : Work :=
  if (w.g.kind k).done.isSome then w else
  let r := match quorumList (w.g.kind k).plain with
    | some l => (some (Cert.list l), w)
    | none => if k then w.signed O C view order else w.salted S O C view order
  let unseen := r.1.map fun c => (if k then 2 else 0) :: (head ++ c.bytes)
  ⟨r.2.g.set k { r.2.g.kind k with done := r.1, unseen }, r.2.strikes, { r.2.env with out := r.2.env.out ++ unseen.toList }⟩
end Work

namespace State
def new (n : ℕ) : State := ⟨[], .replicate n 0⟩
variable (x : State) (e : Env) (view : ℕ)
def held : List Gather := (look x.gathers view).getD []
def find (M : Bytes) : Option Gather := (x.held view).find? (·.message = M)
/-- The gather takes the place of the one on its message. -/
def write (g : Gather) : State :=
  { x with gathers := put x.gathers view ((x.held view).map fun y => if y.message = g.message then g else y) }
/-- The state with a gather on the message. Beside 32 views a new view takes the place of the oldest, if that is older. Beside
three proposals of a view a new one takes the place of the third. -/
def admit (M : Bytes) : Option (State × Gather) :=
  let full := 32 ≤ x.gathers.length ∧ look x.gathers view = none
  if full ∧ ∀ y ∈ x.gathers.head?, view ≤ y.1 then none else
  let g := (x.find view M).getD (.new O C M)
  some ({ x with gathers := put (if full then x.gathers.tail else x.gathers) view
                   (if (x.find view M).isSome then x.held view else (x.held view).take 2 ++ [g]) }, g)
/-- What lies below a final view is dropped. -/
def settle : State × Env :=
  ({ x with gathers := x.gathers.filter (view ≤ ·.1) }, { e with notes := e.notes.settle view e.now })
/-- Forms the notarization, then the finalization, in one order of trials. -/
def form (M head : Bytes) : State × Env :=
  match (x.find view M).filter fun _ => C.forms with
  | none => (x, e)
  | some g =>
    let w := (Work.make S O C ⟨g, x.strikes, e⟩ view (order x.strikes) head false).make S O C view (order x.strikes) head true
    let y := { x.write view w.g with strikes := w.strikes }
    if (w.g.kind true).done.isSome then y.settle w.env view else (y, w.env)
/-- Holds votes of kind k on p, names the members whose vote is malformed, and forms what it can. -/
def hold (p : Proposal) (head : Bytes) (k : Bool) (votes : List (ℕ × Held)) : List ℕ × State × Env :=
  match x.admit O C p.view (message C.d p) with
  | none => ([], x, e)
  | some (y, g) =>
    let r := votes.foldl (fun (a : List ℕ × Gather) v =>
      let b := a.2.add C k v.1 v.2; (if b.1 then a.1 ++ [v.1] else a.1, b.2)) ([], g)
    (r.1, (y.write p.view r.2).form S O C e p.view (message C.d p) head)
/-- Takes note of a certificate that passed. The first certificate of a kind stays. -/
def passed (p : Proposal) (head : Bytes) (k : Bool) (c : Cert) (opened : Option (Bytes × Opened)) : State × Env :=
  if C.forms = false then (x, e) else
  let M := message C.d p
  let e := { e with notes := opened.elim e.notes fun o => e.notes.open p.view ⟨M, o.1, o.2⟩ }
  let y := (x.admit O C p.view M).elim x fun y =>
    y.1.write p.view (y.2.set k { y.2.kind k with done := (y.2.kind k).done.or (some c), unseen := none })
  if k then y.settle e p.view else y.form S O C e p.view M head
/-- Whether the node holds this certificate. The engine has then shown it. -/
def knows (M : Bytes) (k : Bool) (c : Cert) : Bool × State :=
  match (x.find view M).filter fun g => (g.kind k).done = some c with
  | none => (false, x)
  | some g => (true, x.write view (g.set k { g.kind k with unseen := none }))
/-- All that the engine has not shown goes to it again. -/
def again : Env :=
  { e with out := e.out ++ x.gathers.flatMap fun y => y.2.flatMap fun g => (g.kind false).unseen.toList ++ (g.kind true).unseen.toList }
end State

end Refine.ChainLocked.Spec
