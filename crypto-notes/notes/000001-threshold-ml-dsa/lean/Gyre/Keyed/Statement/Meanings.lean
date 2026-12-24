import Gyre.Keyed.Statement.Typed
/-! # The extractor for typed inputs

It plays an adversary of `Gyre.Keyed.Statement.Typed` inside the game of `Gyre.Keyed.Statement.Real`. It gives each digest a meaning when
the digest is made, from the meanings of the digests in its input, and passes each other call of the oracle on with
meanings in place of digests. It holds identity keys of its own and signs the digests itself. -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT]

abbrev Below (p : Setup) (π : Primitives) := Keyed.Batch p π.bare
inductive Meaning (p : Setup) (π : Primitives)
  | parcel (w : Option (Parcel π)) | batch (b : Below p π) (o : Finset (Party p × Party p)) | script (b : Below p π) (V : Script p π.bare)
  | label (a : Label p π.bare) | body (v : List Fq) | matrix (v : List Fq) | key (rho : Rho) (t : Vec 6 Fq) | task (j : Keyed.Job p π.bare)
  | dealing (b : Below p π) (i : Party p) (w : Wires p π.bare) | claim (b : Below p π) (y : Claim p π.bare)
  | group (b : Below p π) (V : Script p π.bare) (G : Finset (Party p)) | nonce (n : ℕ) (i : Party p) (task : Digest) (ek : π.kem.EK)
/-- The inputs that were hashed, the meanings, and the corrupt headers at their first sight. -/
structure Core (p : Setup) (π : Primitives) where
  (seen : List (In p π)) (means : List (Digest × Meaning p π)) (entries : List ((Digest × Party p × List Digest) × Wires p π.bare))
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Whether a transcript has locked, and the number of its present opening. Both read public data alone. -/
def shape (b : Below p π) (V : Script p π.bare) : Bool × ℕ :=
  let c := program Γ H E (size (b.1.task, b.2) V.D) 0 0 b.1.task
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
def within (b : Below p π) (V : Digest) : Option (Script p π.bare) := ((c.script V).filter (·.1 = b)).map (·.2)
def claim (b : Below p π) (d : Digest) := (c.get d).bind fun | .claim b' y => if b' = b then some y else none | _ => none
/-- The parcel behind the digest for member `l` in a header of `i`, read in its batch. -/
def wire (sid : Digest) (i : Party p) (d : List Digest) (l : Party p) : Option (Wire p π.bare) := do
  let (b, o) ← c.listing sid
  let a ← (← c.parcel (← d[(roll b.2).idxOf l]?))
  if (b.2 l).isSome ∧ a.item.length = (if l ∈ seeded b.2 i then 0 else b.rows + 16) then
    some ⟨(l, i) ∈ o, a.ct, a.c, a.kappa, embed b.rows a.item⟩ else none
/-- The parcels behind a header. Those of an honest dealer must all be known. -/
def wires (sid : Digest) (i : Party p) (d : List Digest) : Option (Wires p π.bare) :=
  if i ∈ p.C then (c.entries.find? (·.1 = (sid, i, d))).map (·.2)
  else if ∃ b ∈ c.batch sid, d.length = (roll b.2).length ∧ (∃ e ∈ d[(roll b.2).idxOf i]?, c.parcel e = some none) ∧
      ∀ l ∈ roll b.2, l ≠ i → (c.wire sid i d l).isSome then some fun l => if l = i then none else c.wire sid i d l else none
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
    Option (Keyed.Head p π.bare) := (h i).bind fun k => (c.wires sid i k.digests).map (⟨·, coefficients b.2 i k.sums, γ i⟩)
/-- The input with meanings in place of digests. -/
def route : (x : In p π) → Option {y : Keyed.In p π.bare // y.Out = x.Out}
  | .mask f K ct sid i l κ => (c.batch sid).map fun b => ⟨.mask f K ct b i l κ, rfl⟩
  | .kappa k sid i l => (c.batch sid).map fun b => ⟨.kappa k b i l, rfl⟩
  | .stream k sid i l => (c.batch sid).map fun b => ⟨.stream k b i l, rfl⟩
  | .half k sid i l => (c.batch sid).map fun b => ⟨.half k b i l, rfl⟩
  | .tagKey k sid i l => (c.batch sid).map fun b => ⟨.tagKey k b i l, rfl⟩
  | .tag k sid i l y => (c.batch sid).bind fun b => (c.claim b y).map fun z => ⟨.tag k b i l z, rfl⟩
  | .pad k sid i l d n => (c.batch sid).bind fun b => (c.get d).bind fun
    | .group b' V G => if b' = b then some ⟨.pad k b V G n i l, rfl⟩ else none | _ => none
  | .coin d => (c.get d).bind fun | .dealing b i w => some ⟨.deal b i w, rfl⟩ | .script b V => some ⟨.coin b V, rfl⟩ | _ => none
  | _ => none
/-- The meaning of a new digest, given the challenges of the headers in a first view. -/
def meaning (γ : Party p → Ext Fq) : In p π → Option (Meaning p π)
  | .hash (.parcel w) => some (.parcel w)
  | .hash (.body v) => some (.body v)
  | .hash (.matrix v) => some (.matrix v)
  | .hash (.key rho t) => some (.key rho t)
  | .hash (.task .keygen _ none) => some (.task .keygen)
  | .hash (.task (.sign name w B) _ (some k)) => do
    let a ← c.label name
    if c.get k = some (.key a.rho a.t) then pure (.task (.sign a w B)) else none
  | .hash (.list task M o) => do pure (.batch (← c.task task, ← c.members task M o) o)
  | .hash (.gamma sid i d) => do pure (.dealing (← c.batch sid) i (← c.wires sid i d))
  | .hash (.first sid D h m) => do
    let b ← c.batch sid
    if (∀ i, ∀ k ∈ h i, (c.wires sid i k.digests).isSome ∧ values b.2 i (coefficients b.2 i k.sums) = k.sums) ∧
        match b.1 with | .keygen => m = none | .sign a .. => ∃ d ∈ m, c.get d = some (.matrix (mat a.rho a.t)) then
      pure (.script b ⟨D, c.heads sid b h γ, []⟩) else none
  | .hash (.next V e) => (c.script V).map fun y => .script y.1 (y.2.push e)
  | .hash (.group V G) => (c.script V).map fun y => .group y.1 y.2 G
  | .hash (.name sid V k) => do
    let b ← c.batch sid
    let .key rho t ← c.get k | none
    if b.1 = .keygen then pure (.label ⟨b.2, ← c.within b V, rho, t⟩) else none
  | .hash (.statement kind sid V d) => do
    let b ← c.batch sid
    if kind = 7 ∧ V = 0 ∧ d = 0 then return .claim b .vote
    let W ← c.within b V
    let (locked, shown) := shape Γ H E b W
    if d = 0 ∧ kind = (if locked then 3 else 1) then return .claim b (.vouch W)
    if kind = (if locked then 3 + shown else 2) then pure (.claim b (.shares W (← c.body d))) else none
  | .nonce n i task ek => if ∀ y ∈ c.means, ∀ i task ek, y.2 ≠ .nonce n i task ek then some (.nonce n i task ek) else none
  | _ => none
def before : In p π → Core p π | .hash (.gamma sid i d) => c.sight sid i d | _ => c
end Core
def In.digest : (x : In p π) → x.Out → Option Digest | .hash _, v | .nonce .., v => some v | _, _ => none
/-- The record after a call with the challenges `γ` and the value `v`. -/
def Core.after (c : Core p π) (x : In p π) (γ : Party p → Ext Fq) (v : x.Out) : Core p π :=
  let c := c.before x
  match x.digest v with
  | some d => if x ∈ c.seen then c else { c with seen := x :: c.seen, means := c.means ++ ((c.meaning mat Γ H E γ x).map (d, ·)).toList }
  | none => c
/-- A call in small steps: before a first view is hashed, the challenges of its headers are read. -/
def expand (x : In p π) : Prog (In p π × (Party p → Ext Fq)) (fun y => y.1.Out) x.Out := match x with
  | .hash (.first sid D h m) => do
    let γ ← each p.N fun i => (h i).elim (pure 0) fun k => do
      let d : Digest ← call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.hash (.gamma sid i k.digests), 0)
      call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.coin d, 0)
    call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.hash (.first sid D h m), γ)
  | x => call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (x, 0)
/-- One call of the oracle, answered by `back`, with the record kept up. -/
def note {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out) (x : In p π) (c : Core p π) :
    Prog Q R (x.Out × Core p π) :=
  (expand x).serve (fun y c => (fun v => (v, c.after mat Γ H E y.1 y.2 v)) <$> back c y.1) c
end Gyre.Keyed.Typed
