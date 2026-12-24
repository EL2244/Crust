import Sylvanite.Spec.Final.Client
/-!
Simulation-based security. One environment drives all honest servers and clients, carries every
message between them, plays the corrupt parties and asks the hash oracle. In the ideal world
outputs are values of random functions, and a simulator that never sees an input answers the rest.
The functionality is modelled on F_OPRF of Jarecki, Krawczyk and Xu (eprint 2018/163, Fig. 3), with many keys,
tags, batches and optional verifiability. The paper lists the differences, and Spec/Uc/Jkx.lean states the figure itself.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model

/-- The environment's calls. `free` holds the hash inputs that belong to other protocols. -/
inductive Call {Q : Type} (free : Q → Prop)
  /-- A hash computed by an honest party of another protocol. -/
  | hash (q : Q) (h : free q)
  /-- Init, Compromise, the upkeep of a key, and SndrComplete on a delivered request. -/
  | key (src : Option (ℕ × Bytes))
  | corrupt (i : ℕ)
  | upkeep (i : ℕ)
  | eval (i : ℕ) (tag req : Bytes)
  /-- OfflineEval by the server, and the same with only a comparison shown. -/
  | value (i : ℕ) (tag input : Bytes)
  | check (i : ℕ) (tag input out : Bytes)
  /-- Loading a key, Eval by a user, and delivery of a response. -/
  | cli (q : Cli (List Bytes))

abbrev Call.Ans {Q : Type} (R : Q → Type) (Leak : Type) {free : Q → Prop} : Call free → Type
  | .hash q _ => R q
  | .key src => (Srv.key src).Ans Leak
  | .corrupt i => (Srv.corrupt i).Ans Leak
  | .upkeep i => (Srv.upkeep i).Ans Leak
  | .eval i t req => (Srv.eval i t req).Ans Leak
  | .value i t x => (Srv.value i t x).Ans Leak
  | .check i t x y => (Srv.check i t x y).Ans Leak
  | .cli q => q.Ans Leak

abbrev Env {Q R} (M : Model Q R) (free : Q → Prop) (Leak : Type) :=
  M.Adv (Call free) (Call.Ans R Leak)

/-- The name of a random function: that of honest key `i`, or one that the adversary can compute,
under a key of its own or by altering responses. -/
inductive Index
  | own (i : ℕ)
  | other (ref : Bytes) (label : Option Bytes)
  deriving DecidableEq

/-- A function, a tag and an input. -/
abbrev Point := Index × Bytes × Bytes

/-- The ideal world's oracle: the hash function, and the random functions with values in `O`.
The theorems are about `World.rom` and its quantum counterpart. -/
structure World (Q : Type) (R : Q → Type) (O : Type) where
  M : Model (Q ⊕ Point) (SumR R fun _ => O)
  /-- How the operation `e` runs when the given points are locked. -/
  gate : (Point → Prop) → ∀ e : M.E, M.Prog (M.RE e)
  bytes : O → Bytes
  /-- The answer at a locked point. -/
  blank : O

/-- What the simulator is asked. Of an honest party's inputs it sees the lengths only. -/
inductive SimQ
  | key (src : Option (ℕ × Bytes))
  | corrupt (i : ℕ)
  | upkeep (i : ℕ)
  /-- Whether a request is answered, and then the answer. -/
  | accept (i : ℕ) (tag req : Bytes)
  | respond (i : ℕ) (tag req : Bytes)
  /-- Whether a direct evaluation or a comparison is made. A comparison that is not made has the verdict `false`. -/
  | permit (i : ℕ) (tag : Bytes) (len : ℕ)
  /-- The leakage of a comparison with the given verdict. -/
  | verdict (i : ℕ) (tag : Bytes) (len outLen : ℕ) (b : Bool)
  | load (l : Load)
  /-- Session `j` starts under held key `k`. -/
  | start (j k : ℕ) (tag : Bytes) (lens : List ℕ)
  | finish (j : ℕ) (resp : Bytes)

/-- `finish` refuses or names one function per output: `none` is the function of the session's key. -/
abbrev SimQ.Ans (Leak : Type) : SimQ → Type
  | .key _ => List Leak × Option (Bytes × Bytes)
  | .corrupt _ => Option Bytes
  | .upkeep _ => List Leak × Option Bytes
  | .accept .. => List Leak × Bool
  | .respond .. => Bytes
  | .permit .. => List Leak × Bool
  | .verdict .. => List Leak
  | .load _ => List Leak × Option Bytes
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Option (List (Option Bytes))

/-- A simulator for environments of the model `M`. It answers their hash queries and effects too.
Its one game oracle buys a value of an honest key's function with a ticket. -/
structure Simulator {Q R O} (M : Model Q R) (W : World Q R O) (Leak : Type) where
  σ : Type
  init : σ
  step : ∀ q : (M.E ⊕ Q) ⊕ SimQ, σ →
    W.M.Adv Triple (fun _ => Option O) (SumR (SumR M.RE R) (SimQ.Ans Leak) q × σ)

structure Session where
  (ref tag req : Bytes)
  inputs : List Bytes
  isOpen : Bool

/-- The functionality's state. -/
structure Fn where
  /-- The references of the honest keys and of the keys that clients hold. -/
  keys : List (Option Bytes) := []
  held : List (Option Bytes) := []
  /-- The reference of each public key that was made or accepted. -/
  named : List (Bytes × Bytes) := []
  corrupt : List ℕ := []
  sessions : List (Option Session) := []
  /-- Key, tag, request and response of each answer. -/
  answers : List (Triple × Bytes) := []
  tickets : ℕ → Bytes → ℕ := fun _ _ => 0
  rejected : ℕ := 0

namespace Fn
-- `pre req` is the prefix of a request, the part that identifies it.
variable (pre : Bytes → Bytes) (f : Fn)

/-- The honest key with this reference. -/
def owner (ref : Bytes) : Option ℕ := f.keys.idxOf? (some ref)

def index (ref : Bytes) : Option Bytes → Index
  | none => (f.owner ref).elim (.other ref none) .own
  | l => .other ref l

/-- The functions of honest keys are locked until the key is corrupt. -/
def locked : Point → Prop
  | (.own i, _) => i ∉ f.corrupt
  | _ => False
instance : DecidablePred f.locked := fun | (.own _, _) => inferInstanceAs (Decidable (_ ∉ _))
                                         | (.other .., _) => isFalse fun h => h

/-- Takes `n` tickets, which a corrupt key does not need. -/
def spend (i : ℕ) (tag : Bytes) (n : ℕ) : Option Fn :=
  if i ∈ f.corrupt then some f else if f.tickets i tag < n then none else
  some { f with tickets := fun j t => f.tickets j t - if (j, t) = (i, tag) then n else 0 }

/-- Key `i` has answered a request with this prefix under this tag. -/
def served (i : ℕ) (tag p : Bytes) : Bool :=
  f.answers.any fun a => (a.1.1, a.1.2.1, pre a.1.2.2) = (i, tag, p)

/-- Some session under this reference and tag has this prefix. -/
def started (ref tag p : Bytes) : Bool :=
  f.sessions.any fun s => s.any fun s => (s.ref, s.tag, pre s.req) = (ref, tag, p)

/-- An accepted request gives `n` tickets, unless its prefix was served before or is that of a
session. -/
def grant (n i : ℕ) (tag req : Bytes) : Fn :=
  if f.served pre i tag (pre req) || (f.keys[i]?.join.any fun r => f.started pre r tag (pre req)) then f else
  { f with tickets := fun j t => f.tickets j t + if (j, t) = (i, tag) then n else 0 }

/-- A session's prefix must be new under its reference and tag. -/
def fresh (ref tag req : Bytes) : Bool :=
  !f.started pre ref tag (pre req) && !(f.owner ref).any fun i => f.served pre i tag (pre req)

/-- The functions that give the outputs of session `s`, given the response and the simulator's
choice `v`. The simulator cannot refuse or alter the honest server's response to the session's
request. Values of an honest key are paid for unless its server answered the session's prefix. -/
def settle (verifiable : Bool) (s : Session) (resp : Bytes) (v : Option (List (Option Bytes))) :
    Option (List Index × Fn) := do
  let o := f.owner s.ref
  let ls ← if o.any fun i => ((i, s.tag, s.req), resp) ∈ f.answers
    then some (s.inputs.map fun _ => none) else v
  guard (ls.length = s.inputs.length ∧ (verifiable → ls.all (· = none)))
  let g ← match o with
    | some i => if f.served pre i s.tag (pre s.req) then f else f.spend i s.tag (ls.count none)
    | none => f
  pure (ls.map (f.index s.ref), g)

end Fn

variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {α : Type}

/-! ### The real world -/

noncomputable def parties (lim : ℕ∞) : ∀ q : Call free, S.Servers × S.Clients →
    Comp Q R (q.Ans R Leak × (S.Servers × S.Clients))
  | .hash q _, s => (·, s) <$> Comp.ask q
  | .key src, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.key src) s.1
  | .corrupt i, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.corrupt i) s.1
  | .upkeep i, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.upkeep i) s.1
  | .eval i t req, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.eval i t req) s.1
  | .value i t x, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.value i t x) s.1
  | .check i t x y, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.check i t x y) s.1
  | .cli q, s => (fun o => (o.1, s.1, o.2)) <$> S.clients lim q s.2

noncomputable def real (lim : ℕ∞) (Z : Env M free Leak α) : PMF α :=
  M.run (Prod.fst <$> serve (parties S lim) Z ({}, {}))

/-! ### The ideal world -/

/-- The value at a point. -/
def read (p : Point) : W.M.Prog O :=
  hon (Comp.ask (Q := Q ⊕ Point) (R := SumR R fun _ => O) (.inr p))

/-- The hash function. -/
def hash (q : Q) : W.M.Prog (R q) :=
  hon (Comp.ask (Q := Q ⊕ Point) (R := SumR R fun _ => O) (.inl q))

/-- What the simulator's calls do: a locked point is read only for a ticket. -/
def access : ∀ q : (W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple, Fn →
    W.M.Prog (SumR (SumR W.M.RE (SumR R fun _ => O)) (fun _ => Option O) q × Fn)
  | .inl (.inl e), f => (·, f) <$> W.gate f.locked e
  | .inl (.inr (.inl q)), f => (·, f) <$> hash q
  | .inl (.inr (.inr p)), f => if f.locked p then pure (W.blank, f) else (·, f) <$> read p
  | .inr (i, t, x), f => match f.spend i t 1 with
    | some g => (some ·, g) <$> read (.own i, t, x)
    | none => pure (none, f)

/-- One step of the simulator. -/
def sim (q : (M.E ⊕ Q) ⊕ SimQ) (s : X.σ × Fn) :
    W.M.Prog (SumR (SumR M.RE R) (SimQ.Ans Leak) q × (X.σ × Fn)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (X.step q s.1).sim access s.2

/-- The references that a key must have: the one that the client names and the one that this
public key had before. -/
def Fn.wanted (f : Fn) : Load → List Bytes
  | .full pk ref => ref.toList ++ (f.named.lookup pk).toList
  | .short _ ref => [ref]

def naming : Load → Option Bytes → List (Bytes × Bytes)
  | .full pk _, some r => [(pk, r)]
  | _, _ => []

/-- The functionality. As for the real clients, no response is processed after `lim` errors. -/
def functionality (verifiable : Bool) (lim : ℕ∞) : ∀ q : Call free, X.σ × Fn →
    W.M.Prog (q.Ans R Leak × (X.σ × Fn))
  | .hash q _, s => (·, s) <$> hash q
  | .key src, s => do
    let ((l, k), t, f) ← sim X (.inr (.key src)) s
    let k := k.filter fun k => some k.2 ∉ f.keys ∧ some k.2 ∉ f.held ∧ f.named.lookup k.1 = none
    pure ((l, k), t, { f with keys := f.keys ++ [k.map Prod.snd], named := k.toList ++ f.named })
  | .corrupt i, (t, f) => if f.keys[i]?.join = none then pure (none, t, f) else
    sim X (.inr (.corrupt i)) (t, { f with corrupt := i :: f.corrupt })
  | .upkeep i, s => if s.2.keys[i]?.join = none then pure (([], none), s) else
    sim X (.inr (.upkeep i)) s
  | .eval i tag req, s => if s.2.keys[i]?.join = none then pure (([], none), s) else do
    let ((l, ok), t, f) ← sim X (.inr (.accept i tag req)) s
    if !ok then pure ((l, none), t, f) else
    let (resp, t, f) ← sim X (.inr (.respond i tag req)) (t, f.grant S.reqId S.nOut i tag req)
    pure ((l, some resp), t, { f with answers := ((i, tag, req), resp) :: f.answers })
  | .value i tag x, s => if s.2.keys[i]?.join = none then pure (([], none), s) else do
    let ((l, ok), s) ← sim X (.inr (.permit i tag x.length)) s
    if !ok then pure ((l, none), s) else
    (fun y => ((l, some (W.bytes y)), s)) <$> read (.own i, tag, x)
  | .check i tag x y, s => if s.2.keys[i]?.join = none then pure (([], false), s) else do
    let ((_, ok), s) ← sim X (.inr (.permit i tag x.length)) s
    let b ← if ok then (fun y' => decide (W.bytes y' = y)) <$> read (.own i, tag, x) else pure false
    (fun o => ((o.1, b), o.2)) <$> sim X (.inr (.verdict i tag x.length y.length b)) s
  | .cli (.load ld), s => do
    let ((l, r), t, f) ← sim X (.inr (.load ld)) s
    let r := r.filter fun r => (f.wanted ld).all (· = r)
    pure ((l, r), t, { f with held := f.held ++ [r], named := naming ld r ++ f.named })
  | .cli (.start k tag xs), (t, f) =>
    match f.held[k]?.join with
    | none => pure (([], none), t, { f with sessions := f.sessions ++ [none] })
    | some ref => do
      let ((l, req), t, f) ← sim X (.inr (.start f.sessions.length k tag (xs.map List.length))) (t, f)
      let req := req.filter fun req => f.fresh S.reqId ref tag req ∧ xs.length = S.nOut
      pure ((l, req), t, { f with sessions := f.sessions ++ [req.map (⟨ref, tag, ·, xs, true⟩)] })
  | .cli (.finish j resp), (t, f) =>
    match f.sessions[j]?.join with
    | none => pure (([], none), t, f)
    | some s => if lim ≤ f.rejected then pure (([], none), t, f) else do
      let ((l, v), t, f) ← sim X (.inr (.finish j resp)) (t, f)
      let f := { f with sessions := f.sessions.set j (some { s with isOpen := false }) }
      match if s.isOpen then f.settle S.reqId verifiable s resp v else none with
      | none => pure ((l, none), t, { f with rejected := f.rejected + 1 })
      | some (is, f) => (fun ys => ((l, some ys), t, f)) <$>
          (is.zip s.inputs).mapM fun p => W.bytes <$> read (p.1, s.tag, p.2)

noncomputable def ideal (verifiable : Bool) (lim : ℕ∞) (Z : Env M free Leak α) : PMF α :=
  W.M.run (Prod.fst <$> Z.sim (fun
    | .inl q, s => sim X (.inl q) s
    | .inr q, s => functionality S X verifiable lim q s) (X.init, {}))

/-- The advantage of `Z` in telling the two worlds apart. -/
noncomputable def ucAdv (verifiable : Bool) (lim : ℕ∞) (Z : Env M free Leak Bool) : ℝ≥0∞ :=
  adv (real S lim Z) (ideal S X verifiable lim Z)

/-- The classical ideal world: the hash function and the random functions are random oracles. -/
noncomputable def World.rom (Q : Type) (R : Q → Type) [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {O : Type} [Fintype O] [Nonempty O] (bytes : O → Bytes) : World Q R O :=
  have : ∀ q : Q ⊕ Point, Fintype (SumR R (fun _ => O) q) := by rintro (q | q) <;> infer_instance
  have : ∀ q : Q ⊕ Point, Nonempty (SumR R (fun _ => O) q) := by rintro (q | q) <;> infer_instance
  { M := Final.rom _ _, gate := fun _ e => e.elim, bytes, blank := Classical.arbitrary O }

end Sylvanite.Final.Uc
