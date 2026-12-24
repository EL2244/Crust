import SeedEngine.Statement.Simulator
import SeedEngine.Statement.Secrecy

/-! # The engine on seeds: what all that pass hold, in the real world

The clause on what all that pass hold, in Theorem 1 of `proofs/seed-engine.md`. The promises of `Statement.Promise` hold of the functionality. Here they are
carried to the engine with honest parties. The *trace* lists the calls of the environment with their answers. Its *log* keeps the
calls that the promises read: the known streams, stores, starts that were taken, results, and early and late reads. The strings that
parties took are read from the trace too, and they fix the replies of the run behind the results.

**Not carried over.** The clauses of `Reading.Shows` on notes, on terms, entries and offsets at sum places, and on masks of loose
places. So replies at these places are those that the parties took, with no claim on their values, and a private reply is any
value. The stream of `C⁺` under a name is some stream that fits all clauses, with no claim on its distribution. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- Calls of the environment with their answers, the newest first. -/
abbrev Trace := List ((c : G.Call) × Call.Ans G c)

variable {G}

/-- The environment, run to its end. The result is the trace. -/
def watched {α : Type} (A : Prog G.Call (Call.Ans G) α) : Prog G.Call (Call.Ans G) G.Trace :=
  Prod.snd <$> A.serve (fun c (l : G.Trace) => (fun a => (a, ⟨c, a⟩ :: l)) <$> call c) []

/-- The number of salts that `i` has drawn. A run that starts now has this number. -/
def Trace.drawn (i : G.H) : G.Trace → ℕ
  | [] => 0
  | ⟨.draw j, some _⟩ :: l => drawn i l + if j = i then 1 else 0
  | _ :: l => drawn i l

/-- The log of a trace. -/
def Trace.log : G.Trace → G.Log
  | [] => []
  | ⟨.fix k, _⟩ :: l => ⟨.inr (.fix fun P => (k P).src), ()⟩ :: log l
  | ⟨.store s n v y, _⟩ :: l => ⟨.inl (.store s n v y), ()⟩ :: log l
  | ⟨.start i x a, some r⟩ :: l => ⟨.inl (.start i x a), some (r.1, drawn i l)⟩ :: log l
  | ⟨.result i n, o⟩ :: l => ⟨.inl (.result i n), o⟩ :: log l
  | ⟨.peek i n late, o⟩ :: l => ⟨.inl (.peek i n late), o⟩ :: log l
  | _ :: l => log l

/-- The strings that the run `n` of `i` has taken, the oldest first. -/
def Trace.taken : G.Trace → G.H → ℕ → List G.Str
  | [], _, _ => []
  | ⟨.reply j m e _, a⟩ :: l, i, n => taken l i n ++ if j = i ∧ m = n ∧ a ≠ .stop then [e] else []
  | _ :: l, i, n => taken l i n

/-- The replies that the strings `w` hold at the places of the program, with zero for private ones. -/
def Program.written (P : G.Program) (X : G.Profile) (w : List G.Str) : G.Replies := fun p =>
  ((w[P.round p - 1]?.bind (X.read P (P.round p))).map fun m => P.keep (P.round p) m (.prog p)).getD 0

/-- The points of `j` on the carried wires of a request, which are its points on the outputs at their addresses. -/
def Reading.carried (R : G.Reading) (y : G.Request) (j : G.H) : G.Cars := fun s c =>
  ((y.prog.reads s c).map fun a => R.pts a.rid s (y.source s c).2 j).getD 0

/-- The reading is that of the engine, where `took i n` lists the strings of a run. -/
structure Reading.Ran (R : G.Reading) (X : G.Profile) (l : G.Log) (took : G.H → ℕ → List G.Str) : Prop where
  /-- A lasting wire has the value in the store. -/
  stored : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ s n, y.prog.needs s n → ∃ z, l.store s n = some ((R.hand rid).las s n, z)
  /-- The replies are those that some party on the name took for all rounds, and those that each party with a result took. -/
  replies : ∀ rid ∈ R.done, ∀ y, l.Names X rid y →
    (∃ i n x a, l.Started i n x a rid ∧ (took i n).length = y.prog.last ∧ R.run rid = y.prog.written X (took i n)) ∧
    ∀ i n x a out, l.Started i n x a rid → ⟨.inl (.result i n), some out⟩ ∈ l → R.run rid = y.prog.written X (took i n)
  /-- The point of each holder on an output is the one that honest code computes from streams, carried points and replies. A member
  of `C⁺` reads known streams only, so these `f` points and the value fix the polynomial. -/
  points : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ s o u, y.prog.out s o = some u → ∀ j,
    R.pts rid s o j = y.prog.wire u.wire (some j) { R.hand rid with car := R.carried y j } (R.run rid)

/-- What all that pass hold. -/
structure Log.Agrees (l : G.Log) (X : G.Profile) (took : G.H → ℕ → List G.Str) : Prop where
  /-- Each result belongs to a run on a name. -/
  named : ∀ i n out, ⟨.inl (.result i n), some out⟩ ∈ l → ∃ rid y, l.Names X rid y ∧ l.Passed rid i out
  /-- All that join a name hold one input, and a party joins a name once. -/
  request : ∀ rid i n x a j m x' a', l.Started i n x a rid → l.Started j m x' a' rid → x = x' ∧ (i = j → n = m ∧ a = a')
  /-- A target passes only if all honest targets have joined. -/
  joined : ∀ rid i out, l.Passed rid i out → l.Joined X rid
  /-- Two results hold one digest exactly if they belong to one name. -/
  digest : ∀ rid i out rid' j out', l.Passed rid i out → l.Passed rid' j out' → (out.digest = out'.digest ↔ rid = rid')
  /-- Results on a name show the same values at places with no private reply. -/
  shown : ∀ rid y i out j out', l.Names X rid y → l.Passed rid i out → l.Passed rid j out' →
    ∀ p, y.prog.target p = none → out.shown p = out'.shown p
  /-- For each output there are one value and one polynomial of degree `f`, and each result on the name holds its point. -/
  points : ∀ rid y, l.Names X rid y → ∀ s o u, y.prog.out s o = some u → ∃ v ∈ (G.kind s).W, ∃ z,
    (G.kind s).pts.Shares ((G.kind s).slot u.wire.slot) Set.univ G.f z v ∧
    ∀ i out, l.Passed rid i out → out.held s o = some (u.heldBy rid v z i)
  /-- Results and reads are those of true runs, on carried wires at their addresses, on the lasting values in the store and on
  the replies that the parties took. -/
  values : ∃ R : G.Reading, R.Explains X l ∧ R.Ran X l took

end Setting
open Setting

/-- **All that pass agree.** Under the premises of `Realizes`, the trace of the engine with honest parties has a log that meets
`Log.Agrees`, but for the chance `ε_run`. -/
def Agree : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    mean ((real X).law (watched A)) (fun t => ind (¬ t.log.Agrees X t.taken)) ≤ .ofReal (bound X N k link)

end SeedEngine
