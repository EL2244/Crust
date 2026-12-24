import Common.Threshold
/-! # Ideal resources

A scheme may run over ideal resources in place of real channels or subprotocols. Each resource here answers a machine
without regard to who is corrupt, and what the adversary gains beyond that it gains by calls in its own name. The channels
and the computation leave the network its power to delay. The log does not, and so departs from the third rule on resources. A scheme takes
one by setting `Shared`, `Ask`, `Ans` and `ideal` to its fields and starting from `init` in the set-up. -/
noncomputable section
namespace Common.Threshold
open Classical Function

/-- An ideal resource for the machines `Id`. -/
structure Resource (Id : Type) (O : Type) (RO : O → Type) where
  (Shared Ask : Type) (Ans : Ask → Type) (init : Shared)
  serve : (Id → Prop) → Option Id → (x : Ask) → Shared → Prog O RO (Ans x × Shared)
variable {Id O M X Y : Type} {RO : O → Type}

/-- What a machine may ask of channels, and what the adversary may do: look at the traffic, deliver the `k`-th message in
flight, or deliver all. -/
inductive Channel (Id M : Type) | send (dest : Id) (m : M) | recv | traffic | deliver (k : ℕ) | flush
abbrev Channel.Ans {Id M : Type} : Channel Id M → Type
  | .send .. => Unit | .recv => List (Id × M) | .traffic => List (Id × Id × Option M) | .deliver _ | .flush => Unit
/-- Authenticated channels between machines, private if `hide` holds. A caller sends as itself. A message waits in flight
until the adversary delivers it, in any order, and the receiver then reads it with its sender, once. The adversary sees
the traffic in flight, with the messages unless `hide` holds and the receiver is clean of corruption, and sends and
receives as each corrupt machine. A message that was read is gone from the resource, which gives forward secrecy against
later corruption; a claim that needs less states it. -/
def Resource.channels (hide : Bool) : Resource Id O RO where
  Shared := List (Id × Id × M) × List (Id × Id × M)
  Ask := Channel Id M
  Ans := Channel.Ans
  init := ([], [])
  serve bad caller x q := pure <| match x, caller with
    | .send j m, some i => ((), q.1 ++ [(i, j, m)], q.2)
    | .recv, some i => (q.2.filterMap fun e => if e.2.1 = i then some (e.1, e.2.2) else none, q.1, q.2.filter (·.2.1 ≠ i))
    | .traffic, none => (q.1.map fun e => (e.1, e.2.1, if hide ∧ ¬ bad e.2.1 then none else some e.2.2), q)
    | .deliver k, none => ((), match q.1[k]? with | some e => (q.1.eraseIdx k, q.2 ++ [e]) | none => q)
    | .flush, none => ((), [], q.2 ++ q.1)
    | .send .., none | .deliver _, some _ | .flush, some _ => ((), q)
    | .recv, none | .traffic, some _ => ([], q)

/-- What a machine may ask of a log. -/
inductive Entry (Id M : Type) | append (m : M) | read
abbrev Entry.Ans {Id M : Type} : Entry Id M → Type | .append _ => Unit | .read => List (Id × M)
/-- An ordered log: each caller appends in its own name, and all read the same entries in the same order, with no stale
read. An entry can be read at once, so the network can neither delay nor drop it, and a claim over a log that lags needs
a resource of its own. The adversary appends as each corrupt machine, and reads. -/
def Resource.log : Resource Id O RO where
  Shared := List (Id × M)
  Ask := Entry Id M
  Ans := Entry.Ans
  init := []
  serve _ caller x l := pure <| match x, caller with
    | .append m, some i => ((), l ++ [(i, m)])
    | .append _, none => ((), l)
    | .read, _ => (l, l)

/-- What a machine or the adversary may ask of a computation: give an input to session `sid`, ask for one's output, or,
as the adversary, read the output of a corrupt machine, release a session or abort it in the name of a corrupt party. -/
inductive Compute (Id X : Type)
  | input (sid : ℕ) (x : X) | output (sid : ℕ) | peek (sid : ℕ) (i : Id) | release (sid : ℕ) | abort (sid : ℕ) (i : Id)
abbrev Compute.Ans {Id X : Type} (Y : Type) : Compute Id X → Type
  | .output _ | .peek .. => Option (Option Id ⊕ Y) | _ => Unit
/-- Computation with abort: the machines `parties sid` give inputs to session `sid`, and once all have given one, each gets
its output of `f sid`. The adversary reads the output of a corrupt machine at once. It then releases the outputs or, in
the name of a corrupt party of the session, aborts it for all alike: abort is unanimous, which a real computation with
abort may not give. If `named` holds, the parties learn that name, as in the identifiable abort of Ishai, Ostrovsky and
Zikas (ePrint 2015/325). Parties are told nothing else. -/
def Resource.compute (parties : ℕ → Finset Id) (f : ℕ → (Id → X) → Id → Y) [Inhabited X] (named : Bool := false) :
    Resource Id O RO where
  Shared := (ℕ → Id → Option X) × (ℕ → Option (Option Id))
  Ask := Compute Id X
  Ans := Compute.Ans Y
  init := (fun _ _ => none, fun _ => none)
  serve bad caller x s := pure <|
    let full (sid : ℕ) := ∀ i ∈ parties sid, (s.1 sid i).isSome
    let out (sid : ℕ) (i : Id) := f sid (fun j => (s.1 sid j).getD default) i
    match x, caller with
    | .input sid v, some i => ((), if i ∈ parties sid ∧ s.1 sid i = none then (update s.1 sid (update (s.1 sid) i (some v)), s.2) else s)
    | .output sid, some i => (if i ∉ parties sid then none else (s.2 sid).map fun
        | none => .inr (out sid i)
        | some j => .inl (if named then some j else none), s)
    | .peek sid i, none => (if full sid ∧ i ∈ parties sid ∧ bad i then some (.inr (out sid i)) else none, s)
    | .release sid, none => ((), if full sid ∧ s.2 sid = none then (s.1, update s.2 sid (some none)) else s)
    | .abort sid i, none => ((), if s.2 sid = none ∧ i ∈ parties sid ∧ bad i then (s.1, update s.2 sid (some (some i))) else s)
    | .input .., none | .output _, none | .peek .., some _ | .release _, some _ | .abort .., some _ => (default, s)
end Common.Threshold
