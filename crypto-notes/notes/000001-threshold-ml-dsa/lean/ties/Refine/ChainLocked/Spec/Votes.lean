import Refine.ChainLocked.Spec.Record
import Refine.Freshet.Statement.Stored
/-! # The node's own votes, the tests of votes and certificates, and the count for a retirement -/
noncomputable section
namespace Refine.ChainLocked.Spec
open Common Rust Classical
open _root_.Consensus (Suite Committee Proposal Digest quorum)
open Refine.Chain (Listed SignedBy encodeList)
open Refine.Freshet.Spec Refine.Maps
open Refine.Freshet (Lock)
open Refine.RangeKeys.Spec (cut)

/-- The setting and the recorded card, with the table and the holding if the node has them. -/
structure Session where (s : Setting) (card : Carded) (table : Option Table) (holding : Option Holding)
/-- A table that does not fit the card is dropped, and so is a stored holding that does not load on the table for the member
whose index, counted from 0, stands before it. -/
def Session.new (O : Oracles) (s : Setting) (k : Carded) (table : Option Table) (stored : Option (ℕ × Bytes)) : Session :=
  let T := table.filter (·.tab = k.tab)
  ⟨s, k, T, do let τ ← T; let x ← stored; (Refine.Freshet.loadStored O τ (x.1 + 1) x.2).toOption⟩

/-! ## What the voter reads -/

/-- A message, the head of its notarization and what the head opens. -/
structure Known where (message head : Bytes) (opened : Opened)
/-- The time at which a view was first noted, whether the node voted to skip it, and whether it holds its finalization. -/
structure Ended where (time : ℕ) (skipped done : Bool)
structure Notes where (opened : ℕ → Option Known) (ended : List (ℕ × Ended))
namespace Notes
variable (x : Notes)
def openedOn (view : ℕ) (M : Bytes) : Option (Bytes × Opened) :=
  ((x.opened view).filter (·.message = M)).map fun k => (k.head, k.opened)
/-- The first notarization of a view stays. -/
def «open» (view : ℕ) (k : Known) : Notes := { x with opened := Function.update x.opened view (some ((x.opened view).getD k)) }
def entry (view now : ℕ) : Ended := (look x.ended view).getD ⟨now, false, false⟩
/-- The view is final. -/
def settle (view now : ℕ) : Notes :=
  ⟨fun v => if v < view then none else x.opened v, put x.ended view { x.entry view now with done := true }⟩
/-- The node votes in a view. A view is aged if it lies two or more below and was noted a set time ago. Among the n views up to
an aged one, the aged views from 3 on with no finalization have failed. The node calls to retire if, for some aged end, it voted
to skip more than f of them, or they number f + min(f + 1, max(4, ⌈f/2⌉)). It keeps the views of each row that may still
end: at the newest aged view or later, or at a lower view that is not aged yet. -/
def votesIn (n f view : ℕ) (skips : Bool) (now patience : ℕ) : Bool × Notes :=
  let Aged (y : ℕ × Ended) : Prop := y.1 + 2 ≤ view ∧ y.2.time + patience ≤ now
  let ended := put x.ended view { x.entry view now with skipped := (x.entry view now).skipped || skips }
  let failed (e : ℕ) := ended.filter fun y => 3 ≤ y.1 ∧ e < y.1 + n ∧ y.1 ≤ e ∧ y.2.done = false ∧ Aged y
  let newest := ((ended.filter Aged).map (·.1)).foldr max 0
  let waiting := ((ended.filter (¬ Aged ·)).map (·.1)).foldr min (2 ^ 64 - 1)
  (decide (∃ y ∈ ended, Aged y ∧ (f < (failed y.1).countP (·.2.skipped) ∨
      f + min (f + 1) (max 4 ((f + 1) / 2)) ≤ (failed y.1).length)),
    { x with ended := ended.filter fun y => min newest waiting < y.1 + n })
end Notes

/-! ## Row and share -/
variable [Lock] (S : Suite) (O : Oracles)

/-- What the holding gives for a vote: none is an error, on which scheme.rs sets the mark of a fault, and some none calls for a plain vote. -/
abbrev Made := Option (Option Bytes) × Holding
def plainly (h : Holding) : Except Abort Holding → Made
  | .ok y => (some none, y)
  | .error _ => (none, h)
def tried (h : Holding) : Except Abort (Bytes × Holding) → Option Bytes × Holding
  | .ok (v, y) => (some v, y)
  | .error _ => (none, h)
/-- Rule 1: a row if the holding is the member's own, the block is locked and the view has a nonce. The code computes it twice, which the claim does not show. -/
def row (h : Holding) (T : Table) (index : ℕ) (locked : Bool) (view : ℕ) (M : Bytes) : Made :=
  if h.me = index + 1 ∧ locked = true ∧ (T.place view).toBool then
    let r := tried h (h.notarize O T M); (r.1.map some, r.2)
  else plainly h (h.pass T view)
/-- Rule 2: a share on a known notarization, computed on what the node noted and again on the head read anew. A difference is
an error, and two refusals call for a plain vote. -/
def share (s : Setting) (h : Holding) (T : Table) (index view : ℕ) (M : Bytes) (known : Option (Bytes × Opened)) : Made :=
  match known.filter fun _ => h.me = index + 1 with
  | none => plainly h (h.passFinal T view)
  | some (head, o) =>
    match readClaim O s M head with
    | .error _ => (none, h)
    | .ok c =>
      let one := tried h (h.finalize O T M o)
      let two := tried one.2 (one.2.finalize O T M c.accept)
      if one.1 ≠ two.1 then (none, two.2) else if one.1 = none then plainly two.2 (two.2.passFinal T view) else (some one.1, two.2)

/-! ## Tests -/

/-- A vote that passed the tests that one vote allows. -/
inductive Held | plain (σ : Bytes) | row (σ x : Bytes) | share (x : Bytes)
/-- The committee and domain of the term, the epoch, the session, the node's coins, and whether it forms certificates. -/
structure Scope where (K : Committee) (d : Digest) (epoch : ℕ) (session : Session) (coins : Bytes) (forms : Bool)
def unsigned (v : Bytes) : Option Bytes := if form v = 0 then content v 3309 else none
def plain (K : Committee) (d : Digest) (i : ℕ) (body v : Bytes) : Option Held :=
  ((unsigned v).filter (SignedBy S K d body i)).map .plain
/-- The list of the lowest quorum among the signatures, which stand at the places of their members. -/
def quorumList (l : List (Option Bytes)) : Option Bytes :=
  let c := l.zipIdx.filterMap fun x => x.1.map (x.2, ·)
  if quorum l.length ≤ c.length then some (encodeList l.length (c.take (quorum l.length))) else none
namespace Scope
variable (C : Scope)
abbrev s : Setting := C.session.s
abbrev tab : Bytes := C.session.card.tab
def Covers (epoch view : ℕ) : Prop := epoch = C.epoch ∧ (C.session.card.terms.place view).toBool
/-- Rule 3: form, length and signature of a vote of member i in a covered view. -/
def test (finalize : Bool) (M : Bytes) (i : ℕ) (body v : Bytes) : Option Held :=
  if form v = 1 ∧ finalize = false then
    ((content v (3309 + C.s.firstLen)).filter fun x =>
      SignedBy S C.K C.d (statement C.tab (cut x 3309 32) M) i (x.take 3309)).map fun x => .row (x.take 3309) (x.drop 3309)
  else if form v = 2 ∧ finalize = true ∧ i < C.s.n then (content v C.s.secondLen).map .share
  else plain S C.K C.d i body v
/-- The vote that the node casts, where sign gives its signature on a body if it may sign. -/
def cast (sign : Bytes → Option Bytes) (finalize : Bool) (M body : Bytes) : Option Bytes → Option (Bytes × Held)
  | none => (sign body).map fun σ => (vote 0 σ, .plain σ)
  | some x => if finalize then some (vote 2 x, .share x)
    else (sign (statement C.tab (x.take 32) M)).map fun σ => (vote 1 (σ ++ x), .row σ x)
/-- The head under the recorded table and what it opens, if a quorum signed the checks that the polynomial gives. -/
def opened (M l poly : Bytes) : Option (Bytes × Opened) :=
  ((readClaim O C.s M (C.tab ++ poly)).toOption.filter fun c => ∃ who, Listed C.s.n C.s.t l who ∧
    ∀ x ∈ who, SignedBy S C.K C.d (c.body O (x.1 + 1)) x.1 x.2).map fun c => (C.tab ++ poly, c.accept)
/-- Rule 4: a list on any subject, form 1 as a notarization, and form 2 as a finalization. -/
def Accepts (finalize : Bool) (M body : Bytes) : Cert → Prop
  | .list l => Signs S C.K C.d body (quorum C.K.length) l
  | .salted l poly => finalize = false ∧ (C.opened S O M l poly).isSome
  | .signed fin => finalize = true ∧ C.session.card.Takes Stock M fin
def opens (finalize : Bool) (M : Bytes) : Cert → Option (Bytes × Opened)
  | .salted l poly => if finalize then none else C.opened S O M l poly
  | _ => none
end Scope

end Refine.ChainLocked.Spec
