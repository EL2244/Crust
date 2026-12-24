import Gyre.Records.Statement.Typed
/-! # The extractor for typed inputs

It plays an adversary of `Gyre.Records.Statement.Typed` inside the game of `Gyre.Records.Statement.Real`. It gives each digest a meaning when
the digest is made, from the meanings of the digests in its input, and passes each other call of the oracle on with
meanings in place of digests and parties in place of numbers. It holds identity keys of its own and signs the digests itself.
Each purpose has a meaning. One whose old name and record do not fit together gets an odd label of its own, so no task can use it. -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]

abbrev Below (p : Setup) (π : Primitives) := Records.Batch p π.bare
inductive Meaning (p : Setup) (π : Primitives)
  | parcel (w : Option (Parcel π)) | batch (b : Below p π) (o : Finset (Party p × Party p)) | script (b : Below p π) (V : Script p π.bare)
  | label (a : Label p π.bare) | body (v : List Fq) | matrix (v : List Fq) | key (rho : Rho) (t : Vec 6 Fq) | task (j : Records.Job p π.bare)
  | dealing (b : Below p π) (i : Party p) (w : Wires p π.bare) | claim (b : Below p π) (y : Claim p π.bare)
  | group (b : Below p π) (V : Script p π.bare) (G : Finset (Party p)) | nonce (n : ℕ) (i : Party p) (task : Digest) (ek : π.kem.EK)
  | purpose (u : Purpose p π.bare) | record (u : Purpose p π.bare) (R : Records.Record p π.bare) | gift (w : Gift π)
  | stray (u : Purpose p π.bare) (links : List π.kem.EK)
/-- The inputs that were hashed, the meanings, and the corrupt headers at their first sight. -/
structure Core (p : Setup) (π : Primitives) where
  (seen : List (In p π)) (means : List (Digest × Meaning p π)) (entries : List ((Digest × Party p × List Digest) × Wires p π.bare))
/-- The member with a number. -/
def member (c : Committee p) (k : ℕ) : Option (Party p) := (List.finRange p.N).find? fun j => j ∈ c.members ∧ num c j = k
def both (c c' : Committee p) (i l : ℕ) : Option (Party p × Party p) := do pure (← member c i, ← member c' l)
def setOf (c : Committee p) (L : List ℕ) : Finset (Party p) := {j ∈ c.members | num c j ∈ L}
/-- A number for a label with its identity keys, one to one if keys are countable. -/
def mark (label : Bytes) (ids : List π.sig.PK) : ℕ := epsilon (fun f : Bytes × List π.sig.PK → ℕ => f.Injective) (label, ids)
variable (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Whether a transcript has locked, and the number of its present opening. Both read public data alone. -/
def shape (b : Below p π) (V : Script p π.bare) : Bool × ℕ :=
  let c := program Γ H E (Reshare.size (b.1.task, b.2) V.D) (0 : Vec 5 Fq) 0 b.1.task.kind
  ((c.run V.rest).2, opens c V.rest)
namespace Core
variable (c : Core p π)
def get (d : Digest) : Option (Meaning p π) := (c.means.find? (·.1 = d)).map (·.2)
def parcel (d : Digest) := (c.get d).bind fun | .parcel w => some w | _ => none
def listing (d : Digest) := (c.get d).bind fun | .batch b o => some (b, o) | _ => none
def batch (d : Digest) : Option (Below p π) := (c.listing d).map (·.1)
def script (d : Digest) := (c.get d).bind fun | .script b V => some (b, V) | _ => none
def label (d : Digest) := (c.get d).bind fun | .label a => some a | _ => none
def body (d : Digest) := (c.get d).bind fun | .body v => some v | _ => none
def task (d : Digest) := (c.get d).bind fun | .task j => some j | _ => none
def purpose (d : Digest) := (c.get d).bind fun | .purpose u => some u | _ => none
def record (d : Digest) := (c.get d).bind fun | .record u R => some (u, R) | _ => none
/-- The purpose of a record whose committee or link keys have a wrong form. -/
def stray (d : Digest) := (c.get d).bind fun | .stray u _ => some u | _ => none
def gift (d : Digest) := (c.get d).bind fun | .gift w => some w | _ => none
def within (b : Below p π) (V : Digest) : Option (Script p π.bare) := ((c.script V).filter (·.1 = b)).map (·.2)
def claim (b : Below p π) (d : Digest) := (c.get d).bind fun | .claim b' y => if b' = b then some y else none | _ => none
/-- The parcel behind the digest for member `l` in a header of `i`, read in its batch. -/
def wire (sid : Digest) (i : Party p) (d : List Digest) (l : Party p) : Option (Wire p π.bare) := do
  let (b, o) ← c.listing sid
  let a ← (← c.parcel (← d[(roll b.1.com b.2).idxOf l]?))
  if (b.2 l).isSome ∧ a.item.length = (if l ∈ seeded b.1.com b.2 i then 0 else b.rows + 16) then
    some ⟨(l, i) ∈ o, a.ct, a.c, a.kappa, embed b.rows a.item⟩ else none
/-- The parcels behind a header. Those of an honest dealer must all be known. -/
def wires (sid : Digest) (i : Party p) (d : List Digest) : Option (Wires p π.bare) :=
  if i ∈ p.C then (c.entries.find? (·.1 = (sid, i, d))).map (·.2)
  else if ∃ b ∈ c.batch sid, d.length = (roll b.1.com b.2).length ∧ (∃ e ∈ d[(roll b.1.com b.2).idxOf i]?, c.parcel e = some none) ∧
      ∀ l ∈ roll b.1.com b.2, l ≠ i → (c.wire sid i d l).isSome then some fun l => if l = i then none else c.wire sid i d l else none
/-- A corrupt header is read at its first sight. The dealer's own place holds the entry's number, so that the map is one to one. -/
def sight (sid : Digest) (i : Party p) (d : List Digest) : Core p π :=
  if i ∈ p.C ∧ (c.wires sid i d).isNone then { c with entries := c.entries ++ [((sid, i, d), fun l =>
    if l = i then some ⟨false, (default : π.kem.CT), 0, 0, fun t => (c.entries.length / q ^ t.val : ℕ)⟩
    else if l ∈ p.C then none else c.wire sid i d l)] } else c
/-- A list. A corrupt hello becomes the number of the list, and an honest one must be that of a process. -/
def members (task : Digest) (M : Hellos p π) (o : Finset (Party p × Party p)) : Option (Members p) :=
  let named (i : Party p) (m : Digest × π.kem.EK) : Option ℕ := if i ∈ p.C then some c.seen.length else
    (c.get m.1).bind fun | .nonce n i' task' ek => if i' = i ∧ task' = task ∧ ek = m.2 then some n else none | _ => none
  if (∃ i, (M i).isSome) ∧ (o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome) ∧ ∀ i, ∀ m ∈ M i, (named i m).isSome then
    some fun i => (M i).bind (named i) else none
def heads (sid : Digest) (b : Below p π) (h : Party p → Option (Head p)) (γ : Party p → Ext Fq) (i : Party p) :
    Option (Records.Head p π.bare) := (h i).bind fun k => (c.wires sid i k.digests).map (⟨·, coefficients b.1.com b.2 i k.sums, γ i⟩)
/-- The headers and the digest of the matrix in a first view, read by the sizes of its batch. -/
def parse (sid : Digest) (L : List ℕ) (rest : Bytes) : Option (Below p π × (Party p → Option (Head p)) × Option Digest) := do
  let b ← c.batch sid
  let P (y : (Party p → Option (Head p)) × Option Digest) : Prop := (∀ i, (y.1 i).isSome ↔ i ∈ setOf b.1.com L) ∧
    (∀ i, ∀ k ∈ y.1 i, k.digests.length = (roll b.1.com b.2).length ∧ ∀ e, b.1.com.f < e.val → k.sums e = 0) ∧
    y.2.isSome = b.1.name.isSome ∧ lines b.1.com y.1 y.2 = rest
  if h : numbers b.1.com (setOf b.1.com L) = L ∧ ∃ y, P y then pure (b, h.2.choose) else none
/-- A batch with two of its members. -/
def pair (sid : Digest) (i l : ℕ) : Option (Below p π × Party p × Party p) := do let b ← c.batch sid; pure (b, ← both b.1.com b.1.com i l)
/-- The input with meanings in place of digests. -/
def route : (x : In p π) → Option {y : Records.In p π.bare // y.Out = x.Out}
  | .mask f K ct sid i l κ => (c.pair sid i l).map fun y => ⟨.mask f K ct y.1 y.2.1 y.2.2 κ, rfl⟩
  | .kappa k sid i l => (c.pair sid i l).map fun y => ⟨.kappa k y.1 y.2.1 y.2.2, rfl⟩
  | .stream k sid i l => (c.pair sid i l).map fun y => ⟨.stream k y.1 y.2.1 y.2.2, rfl⟩
  | .half k sid i l => (c.pair sid i l).map fun y => ⟨.half k y.1 y.2.1 y.2.2, rfl⟩
  | .tagKey k sid i l => (c.pair sid i l).map fun y => ⟨.tagKey k y.1 y.2.1 y.2.2, rfl⟩
  | .tag k sid i l d => (c.pair sid i l).bind fun y => (c.claim y.1 d).map fun z => ⟨.tag k y.1 y.2.1 y.2.2 z, rfl⟩
  | .pad k sid i l d n => (c.pair sid i l).bind fun y => (c.get d).bind fun
    | .group b' V G => if b' = y.1 ∧ i < l then some ⟨.pad k y.1 V G n (min y.2.1 y.2.2) (max y.2.1 y.2.2), rfl⟩ else none | _ => none
  | .give K ct sid V i j => (c.batch sid).bind fun b => match b.1 with
    | .reshare _ R _ => (both b.1.com R.com i j).bind fun y => (c.within b V).map fun W => ⟨.give K ct b W y.1 y.2, rfl⟩
    | _ => none
  | .coin d => (c.get d).bind fun | .dealing b i w => some ⟨.deal b i w, rfl⟩ | .script b V => some ⟨.coin b V, rfl⟩ | _ => none
  | _ => none
/-- Pads change sign where the numbers of a pair and the order of all parties differ. -/
def turn : (x : In p π) → x.Out → x.Out
  | .pad _ sid i l .., w => if ∃ y ∈ c.pair sid i l, y.2.2 < y.2.1 then -w else w
  | _, w => w
/-- A name with the purpose `u` and the record `R` that no batch makes. -/
def blank (u : Purpose p π.bare) (R : Records.Record p π.bare) : Label p π.bare := match u.1 with
  | none => .born R 0 (fun _ => none) ⟨∅, fun _ => none, []⟩ 0 0
  | some a => .moved a R 0 (fun _ => none) ⟨∅, fun _ => none, []⟩
def aim (label : ℕ) (origin parent : Digest) (com : Committee p) : Purpose p π.bare :=
  if origin = 0 ∧ parent = 0 then (none, 2 * label, com) else match c.record parent, c.label origin with
    | some y, some a => if y = (a.purpose, a.record) then (some a, 2 * label, com) else (some (blank y.1 y.2), 2 * c.seen.length + 1, com)
    | some y, none => (some (blank y.1 y.2), 2 * c.seen.length + 1, com)
    | none, _ => ((c.stray parent).map fun u => blank u ⟨u.2.1, u.2.2, fun _ => (default : π.kem.EK)⟩, 2 * c.seen.length + 1, com)
/-- The name in a task, if the record and the key are its own. -/
def held (name who key : Digest) : Option (Label p π.bare) := (c.label name).filter fun a =>
  c.record who = some (a.purpose, a.record) ∧ c.get key = some (.key a.bare.key.1 a.bare.key.2)
/-- The meaning of a new digest, given the challenges of the headers in a first view. -/
def meaning (γ : ℕ → Ext Fq) : In p π → Option (Meaning p π)
  | .hash (.parcel w) => some (.parcel w)
  | .hash (.body v) => some (.body v)
  | .hash (.matrix v) => some (.matrix v)
  | .hash (.key rho t) => some (.key rho t)
  | .hash (.gift w) => some (.gift w)
  | .hash (.purpose label origin parent f T ids) => some (.purpose (c.aim (mark label ids) origin parent (seats pub f T ids)))
  | .hash (.record u links) => do
    let y ← c.purpose u
    let keys (j : Party p) : π.kem.EK := if j ∈ y.2.2.members then links.getD (num y.2.2 j - 1) default else default
    if (everyone y.2.2).map keys = links ∧ y.2.2.Ok then pure (.record y ⟨y.2.1, y.2.2, keys⟩) else pure (.stray y links)
  | .hash (.task (.keygen n) who none none) => do
    let (u, R) ← c.record who
    if u.1 = none ∧ Even R.label then pure (.task (.keygen R (setting (.keygen n) R.com R.com))) else none
  | .hash (.task (.sign name w B) who (some k) none) =>
    (c.held name who k).map fun a => .task (.sign a w B (setting (.sign name w B) a.record.com a.record.com))
  | .hash (.task (.reshare name n) who (some k) (some next)) => do
    let a ← c.held name who k
    let (u, R) ← c.record next
    if u.1 = some a ∧ Even R.label then pure (.task (.reshare a R (setting (.reshare name n) a.record.com R.com))) else none
  | .hash (.list task L O) => do
    let j ← c.task task
    let M : Hellos p π := fun i => if i ∈ j.com.members then (L.find? (·.1 = num j.com i)).map (·.2) else none
    let o : Finset (Party p × Party p) := {y | y.1 ∈ j.com.members ∧ y.2 ∈ j.com.members ∧ (num j.com y.1, num j.com y.2) ∈ O}
    if hellos j.com M = L ∧ pairs j.com o = O then pure (.batch (j, ← c.members task M o) o) else none
  | .hash (.gamma sid i d) => do
    let b ← c.batch sid; let i ← member b.1.com i
    pure (.dealing b i (← c.wires sid i d))
  | .hash (.first sid L rest) => do
    let (b, h, m) ← c.parse sid L rest
    if (∀ i, ∀ k ∈ h i, (c.wires sid i k.digests).isSome ∧ values b.1.com b.2 i (coefficients b.1.com b.2 i k.sums) = k.sums) ∧
        ∀ a ∈ b.1.name, ∃ d ∈ m, c.get d = some (.matrix (mat a.bare.key.1 a.bare.key.2)) then
      pure (.script b ⟨setOf b.1.com L, c.heads sid b h (γ ∘ num b.1.com), []⟩) else none
  | .hash (.next V e) => (c.script V).map fun y => .script y.1 (y.2.push e)
  | .hash (.group V L) => (c.script V).bind fun y =>
    if numbers y.1.1.com (setOf y.1.1.com L) = L then some (.group y.1 y.2 (setOf y.1.1.com L)) else none
  | .hash (.name sid V k) => do
    let b ← c.batch sid
    let .key rho t ← c.get k | none
    let W ← c.within b V
    match b.1 with
    | .keygen R r => pure (.label (.born R r b.2 W rho t))
    | .reshare a R r => if (rho, t) = a.bare.key then pure (.label (.moved a R r b.2 W)) else none
    | _ => none
  | .hash (.statement kind sid V d) => do
    let b ← c.batch sid
    if kind = 7 ∧ V = 0 ∧ d = 0 then return .claim b .vote
    let W ← c.within b V
    let (locked, shown) := shape Γ H E b W
    if d = 0 ∧ kind = (if locked then 3 else 1) then return .claim b (.vouch W)
    if kind = (if locked then 3 + shown else 2) then pure (.claim b (.shares W (← c.body d))) else none
  | .nonce n i task ek => if ∀ y ∈ c.means, ∀ i task ek, y.2 ≠ .nonce n i task ek then some (.nonce n i task ek) else none
  | _ => none
def before : In p π → Core p π
  | .hash (.gamma sid i d) => ((c.batch sid).bind (member ·.1.com i)).elim c (c.sight sid · d)
  | _ => c
end Core
def In.digest : (x : In p π) → x.Out → Option Digest | .hash _, v | .nonce .., v => some v | _, _ => none
/-- The record after a call with the challenges `γ` and the value `v`. -/
def Core.after (c : Core p π) (x : In p π) (γ : ℕ → Ext Fq) (v : x.Out) : Core p π :=
  let c := c.before x
  match x.digest v with
  | some d => if x ∈ c.seen then c else { c with seen := x :: c.seen, means := c.means ++ ((c.meaning pub mat Γ H E γ x).map (d, ·)).toList }
  | none => c
/-- A call in small steps: before a first view is hashed, the challenges of its headers are read. -/
def expand (c : Core p π) (x : In p π) : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) x.Out := match x with
  | .hash (.first sid L rest) => do
    let heads := (c.parse sid L rest).elim [] fun y => (everyone y.1.1.com).filterMap fun i => (y.2.1 i).map fun k => (num y.1.1.com i, k.digests)
    let γ ← (heads.take p.T).mapM fun y => do
      let d : Digest ← call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.hash (.gamma sid y.1 y.2), 0)
      call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.coin d, 0)
    call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.hash (.first sid L rest), fun k => γ.getD (L.idxOf k) 0)
  | x => call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (x, 0)
/-- One call of the oracle, answered by `back`, with the record kept up. -/
def note {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out) (x : In p π) (c : Core p π) :
    Prog Q R (x.Out × Core p π) :=
  (expand c x).serve (fun y c => (fun v => (v, c.after pub mat Γ H E y.1 y.2 v)) <$> back c y.1) c
end Gyre.Records.Typed
