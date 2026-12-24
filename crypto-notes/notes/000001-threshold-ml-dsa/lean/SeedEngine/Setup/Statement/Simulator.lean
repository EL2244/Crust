import SeedEngine.Setup.Statement.Ideal
import SeedEngine.Keyed.Statement.Prf

/-! # The set-up of keys: the simulator and the claims for ideal and lasting pair keys

The simulator runs the code of the honest parties on a random function of its own, so it holds stand-ins for the hidden keys and
true copies of all others. It joins a name when a run forms it, and it stores when a run passes its test. It runs the honest
code once, straight through, and calls the hashes no more than this code does.

`Realizes` is Lemma 6 of `proofs/seed-engine.md` with the remark on pair keys that only the echo confirms. `Keys` adds the
terms for a PRF.

**Departures from that file.** The family of sets is any, and so is the corrupt set. The term for MACs counts each run once,
where Lemma 6 counts each MAC. An environment gets the bytes of the keys of sets, which is more than reads through `F`. It
reads pair keys through `F` only, on labels of other steps that name the set-up.

Labels that name no set-up, such as those of keys for a signing layer, are in `Statement.Stored`. If `F` ignores the name on some
labels, the PRF terms of `Keys` say nothing.

**Work.** The claims on cost count calls. Finders, solvers and the simulator also search the runs and their own tables, which
takes work about linear in runs, parties and keys if tables are sorted. For this `Id` and `S` are read as the runs and sets in use:
honest code loops over all names of sets, and the ideal step draws a key for each.

**Not covered.** The step from a hidden key to its streams (`Statement.Engine` has it for one set-up), a rule that keeps names of runs apart from names that a dealer gives, a count for collisions of a random oracle in place of the three hashes,
the reading of `F` as an oracle (`Statement.Oracle` has it for keys from a KEM), the bytes of labels and messages, the bound on the number of keys, adaptive corruption, quantum
calls and copied memory. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open GyreHelped.Links (Nil)
open SeedEngine.Keyed (fetch)

namespace Setting
variable {G : Setting} {L O α : Type}

/-- Party and input of the name of a run that has formed it. -/
def Run.input : G.Run L → Option (G.H × G.Named)
  | .named i x => some (i, x)
  | .dealt r | .echoed r | .stored r | .failed r => some (r.party, r.named)
  | _ => none

/-- A run that has sent its MACs. -/
def Run.sent : G.Run L → Option (G.Live L)
  | .echoed r | .stored r | .failed r => some r
  | _ => none

/-- Some run that has sent its MACs on the input `x` and whose party meets a test. -/
def State.find (s : G.State L) (x : G.Named) (test : G.H → Prop) : Option (G.Live L) :=
  if h : ∃ r, (∃ m, (s m).sent = some r) ∧ r.named = x ∧ test r.party then some h.choose else none

/-! ## The simulator -/

/-- Honest pairs call a function of origin and plain input. -/
def plain : (y : G.Link O × G.Plain) → Prog (O × G.Plain) (fun y => y.2.Ans) y.2.Ans := reach fun o z => call (o, z)

/-- Code over a random function of origin and plain input, which the table `T` keeps. -/
def onTable {Q : Type} {R : Q → Type} (p : G.Code (G.Link O) α) (T : (y : O × G.Plain) → Option y.2.Ans) :
    Prog Q R (α × ((y : O × G.Plain) → Option y.2.Ans)) := (p.via plain).serve (fetch fun y => unif y.2.Ans) T

/-- What the simulator tells the ideal step after a message, given the answer and the new state. At a pass it names the copy
of some honest member for each set, and the answers that each honest holder was given for its corrupt peers. -/
def tells : (c : G.Step (G.Link O)) → c.Ans → G.State (G.Link O) → Prog G.Adv (fun _ => Unit) Unit
  | .name m _, some h, _ => call (.join m h.name)
  | .finish m _, ok, s =>
    match s m with
    | .stored r => if ok then call (.store m
        (fun U => ((s.find r.named (· ∈ G.members r.named.1 U)).map (·.keys U)).getD 0)
        fun j l y => ((s.find r.named (· = j)).map fun u => (u.links l).2 (r.head.name, s(j, l), .inr y)).getD
          (Classical.arbitrary _)) else pure ()
    | _ => pure ()
  | _, _, _ => pure ()

variable (G O) in
/-- The simulator. -/
def simulator : G.Simulator (G.Step (G.Link O)) Step.Ans where
  σ := G.State (G.Link O) × ((y : O × G.Plain) → Option y.2.Ans)
  first := .pure (fun _ => .unused, fun _ => none)
  act c s := do
    let r ← onTable (steps c s.1) s.2
    tells c r.1.1 r.1.2
    pure (r.1.1, r.1.2, r.2)

/-- The message starts a run. -/
def Step.opens : G.Step L → Option (G.Id × G.H × G.Terms)
  | .start m i τ => some (m, i, τ)
  | _ => none

variable (G O) in
/-- The ideal world. -/
def ideal : Env (G.Call (G.Link O)) Call.Ans := idealWith Step.opens (G.simulator O)

/-! ## The finders of collisions -/

/-- A pair in `W` of two distinct inputs with one digest, if there is one, and else one input twice. -/
def clash {Z : Type} [Nonempty Z] (h : Z → G.Dg) (W : Set (Z × Z)) : Z × Z :=
  if e : ∃ p ∈ W, p.1 ≠ p.2 ∧ h p.1 = h p.2 then e.choose else (Classical.arbitrary Z, Classical.arbitrary Z)

/-- A finder runs the environment once, with the honest parties over a random function of plain inputs. It then searches pairs
`W` of inputs that honest runs have hashed. The value is the chance that it prints a collision of `h`. -/
def finds {Z : Type} [Nonempty Z] (h : Z → G.Dg) (W : G.State (G.Link O) → Set (Z × Z))
    (A : Prog (G.Call (G.Link O)) Call.Ans α) : ℝ :=
  collision Env.closed (fun z => pure (h z)) ((fun r => clash h (W r.1.2)) <$> onTable (play A) fun _ => none)

/-- The inputs of names, one for each run. -/
def State.names (s : G.State L) : Set G.Named := {x | ∃ m i, (s m).input = some (i, x)}
/-- Two runs on one input have sent their MACs. -/
def State.Mates (s : G.State L) (r u : G.Live L) : Prop :=
  (∃ m, (s m).sent = some r) ∧ (∃ m, (s m).sent = some u) ∧ r.named = u.named
/-- The copies of one key at two such runs, with name and set. -/
def State.keys (s : G.State L) : Set ((G.K × G.Dg × G.S) × G.K × G.Dg × G.S) :=
  {p | ∃ r u U, s.Mates r u ∧ r.party ∈ G.members r.named.1 U ∧ u.party ∈ G.members r.named.1 U ∧
    p = ((r.keys U, r.head.name, U), u.keys U, r.head.name, U)}
/-- The lists of digests for one pair of parties at two such runs. -/
def State.lists (s : G.State L) : Set (List G.Dg × List G.Dg) :=
  {p | ∃ r u j l, s.Mates r u ∧ j ≠ l ∧ r.party ∈ s(j, l) ∧ u.party ∈ s(j, l) ∧
    p = (digests r.named j l r.keys, digests r.named j l u.keys)}

/-- Collisions of the three hashes, repeated salts and guessed MACs, for at most `#Id` runs. -/
def bound (A : Prog (G.Call (G.Link O)) Call.Ans α) : ℝ :=
  finds G.hashName (fun s => s.names ×ˢ s.names) A + finds G.hashKey State.keys A + finds G.hashList State.lists A +
    (Fintype.card G.Id : ℝ) ^ 2 / Fintype.card G.Dg + Fintype.card G.Id / Fintype.card G.K

end Setting

/-! ## A PRF under many keys

A call holds the name of a key and a label. -/
section Many
variable {N K Λ : Type} {Y : Λ → Type} [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] (F : K → (l : Λ) → Y l)

/-- Each name has a uniform key, drawn at its first use. -/
def underKeys : Env (N × Λ) fun y => Y y.2 := Env.closed.served
  (fun y T => (fun r => (F r.1 y.2, r.2)) <$> fetch (fun _ => unif K) y.1 T) fun _ : N => none

/-- The names in the order of their first use, a table of keys, and a table of answers. -/
abbrev Mixed (N K : Type) {Λ : Type} (Y : Λ → Type) := List N × (N → Option K) × ((y : N × Λ) → Option (Y y.2))

/-- Keys before number `n` give way to a random function, number `n` goes to the challenge, and later ones are drawn. -/
def around (n : ℕ) (y : N × Λ) (s : Mixed N K Y) : Prog (Empty ⊕ Λ) (Two Nil Y) (Y y.2 × Mixed N K Y) :=
  let seen := if y.1 ∈ s.1 then s.1 else s.1 ++ [y.1]
  if seen.idxOf y.1 < n then (fun r => (r.1, seen, s.2.1, r.2)) <$> fetch (fun y : N × Λ => unif (Y y.2)) y s.2.2
  else if seen.idxOf y.1 = n then .ask (.inr y.2) fun a => .ret (a, seen, s.2)
  else (fun r => (F r.1 y.2, seen, r.2, s.2.2)) <$> fetch (fun _ => unif K) y.1 s.2.1

/-- **The solver for key number `n`.** It runs the game `D` once and returns its bit. -/
def solver (n : ℕ) (D : Prog (N × Λ) (fun y => Y y.2) Prop) : Prog (Empty ⊕ Λ) (Two Nil Y) Prop :=
  Prod.fst <$> D.serve (around F n) ([], fun _ => none, fun _ => none)

/-- The sum of the PRF terms of the first `k` keys. -/
def prfTerms (k : ℕ) (D : Prog (N × Λ) (fun y => Y y.2) Prop) : ℝ := ∑ n ∈ range k, Keyed.prf Env.closed F (solver F n D)
end Many

namespace Setting
variable {G : Setting} {L O α : Type}

/-- The environment with the honest parties, whose calls under keys of honest pairs stay open. It returns `out` of the
environment's result and the last state. -/
def game (out : α × G.State (G.Link O) → Prop) (A : Prog (G.Call (G.Link O)) Call.Ans α) : Prog (G.Keyed O) Keyed.Ans Prop :=
  out <$> (play A).via hashed

variable (G) in
/-- The number of pairs of honest parties. -/
def pairs : ℕ := #{a : Sym2 G.H | Quiet a ∧ ¬ a.IsDiag}

/-- The call is a message to a run. -/
def Call.isStep : G.Call L → Bool := Sum.isLeft
/-- The call reads a pair key. -/
def Call.isRead : G.Call L → Bool
  | .inr (.read ..) => true
  | _ => false

end Setting
open Setting

/-- **Lemma 6 on ideal pair keys.** For any family of sets, any corrupt set and any interleaving of runs, the honest parties and
the simulator over the ideal step lie within the bound, also if the environment gives the two ends of an honest pair
different random functions. -/
def Realizes : Prop := ∀ (G : Setting), G.Ok → ∀ (O : Type) [Fintype O] (α : Type) (A : Prog (G.Call (G.Link O)) Call.Ans α),
  statDist ((G.real O).law A) ((G.ideal O).law A) ≤ bound A

/-- **Lemma 6 on uniform pair keys,** at one PRF term for each key in use. A run uses one key for each peer. With a single
origin each honest pair has one lasting key, such as a dealer gives, and the terms number the honest pairs. -/
def Keys : Prop := ∀ (G : Setting), G.Ok → ∀ (O : Type) [Fintype O] (F : G.K → G.Known)
  (A : Prog (G.Call (G.Link O)) Call.Ans Prop) (k : ℕ),
  (Fintype.card G.Id * Fintype.card G.H ≤ k ∨ Fintype.card O * G.pairs ≤ k) →
  (onKeys (underKeys F)).Pr A ≤ (G.ideal O).Pr A + bound A + prfTerms F k (game Prod.fst A)

/-- **The calls of a solver.** Let a party hold at most `σ` keys of sets. A message costs at most one call for each such key, one for
each key and peer, and one for each peer. A read costs one. -/
def SolverCalls : Prop := ∀ (G : Setting) (O α : Type) (F : G.K → G.Known) (n t q σ : ℕ)
  (out : α × G.State (G.Link O) → Prop) (A : Prog (G.Call (G.Link O)) Call.Ans α),
  (∀ τ j, #{U | j ∈ G.members τ U} ≤ σ) → A.Calls Call.isStep t → A.Calls Call.isRead q →
  (solver F n (game out A)).Calls Sum.isRight (t * (σ + Fintype.card G.H * σ + Fintype.card G.H) + q)

end SeedEngine.Setup
