import SeedEngine.Specified.Statement.Oracle

/-! # The engine as specified: honest parties on keys, the ideal world and the theorem

The honest parties are those of `Keyed.Statement.Asks`. They call `H'` as `Statement.Oracle` says, read streams under keys, hash their salts
from fresh bytes, and take the reply to a round as one string, which holds their private replies and lacks their own lists. The
environment names the known keys once, before the first salt, and it calls `H'` in all forms itself.

**Time** is a call of the environment. While a run goes on, the call gives what time shows of one whole stream under the name or the newest digest of
the run. It serves each stream that a step reads (`TimeCovers`). The model takes the time of a step to be a function of public values and of `shown` on
each of these streams, one stream at a time. Then the environment gets all that this time shows, and more.

**The ideal world** is the functionality of `SeedEngine.Statement.Ideal` with a written simulator. This is the simulator of
`SeedEngine.Statement.Simulator` behind a layer that splits and completes strings. It hands each call of `H'` on and sets no answer. All pages
are drawn at the start, since the functionality takes the known streams under all names at once. The simulator names these streams
as the pages under the keys that `F` gives. A call for time reads one label. Under a known key the simulator computes the stream, and
under a hidden key it holds a uniform one, the same for all holders. Under a further hidden seed this is the stream whose values it names. `Statement.Work` bounds the entries of this table that a step reads. That pages and `F` can then be
computed entry by entry is a remark.

**Terms beside those of `proofs/seed-engine.md`.** Theorem 1 there counts equal digests once. Here the price of reading and the price of pages pay for them
again. That theorem has no term for streams that run out. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common Setting

variable {G : Setting} [G.Chosen] {Y : Hashing G}

/-- How a party takes the string of a round. The rule `split` reads its private replies, and `fill` gives the string that it reads and hashes,
with its own lists in place and no private reply. A string of another form may be completed to one that nobody can read. -/
structure Intake (G : Setting) where
  split : G.Program → G.H → ℕ → G.Str → List ((p : G.Place) × (G.kind (G.sort p)).V)
  fill : G.Fill

variable (G) in
/-- The program of a run that is joining or live, its name and its newest digest. -/
structure Stage where
  prog : G.Program
  (rid now : G.Dg)

/-- The stage of run `n` of party `i`. -/
def realStage (s : G.Real) (i : G.H) (n : ℕ) : Option (Stage G) :=
  match s.runs i n with
  | .joining L | .live L => some ⟨L.req.prog, L.view.rid, L.view.now⟩
  | _ => none

/-- The same in the simulator. -/
def simStage (s : G.Sim) (i : G.H) (n : ℕ) : Option (Stage G) :=
  match s.runs i n with
  | .joining L | .live L => some ⟨L.req.prog, L.view.rid, L.view.now⟩
  | _ => none

/-- Party `i` has the key of the label. Seeds and MACs stand under the name, and pads, covers and pads of Verdict under the newest digest.
The round in a label is free modulo `2¹⁶`, so more labels are due than the run reads. The specification writes the round of a cover in one byte
and runs programs with covers for under 256 rounds. On these bytes the rounds `r` and `r + 256` give one stream, and a call for time could ask for both. So the
term for a key for covers is one for the function of the specification only if `F` goes on to rounds from 256 on with other bytes. -/
def Stage.Due (t : Stage G) (i : G.H) (u : G.Use) : Prop :=
  Has i u.key ∧ match u with
    | .seed n _ | .join n .. => n = t.rid
    | .pad _ g _ | .verdict g .. | .cover _ g _ => g = t.now

section Code
variable (X : G.Profile) (I : Intake G)

/-- The honest parties in query form, who take private replies and the reply in one step. -/
def taking : (c : G.Call) → G.Real → G.Asking (Call.Ans G c × G.Real)
  | .reply i n e entry, s =>
    match s.runs i n with
    | .live L => do
      let r := L.view.len + 1
      let s ← (I.split L.req.prog i r e).foldlM (fun s y => Prod.snd <$> asks X (.aside i n y.1 y.2) s) s
      asks X (.reply i n (I.fill L.req.prog i r L.sent e) entry) s
    | _ => asks X (.reply i n e entry) s
  | c, s => asks X c s

/-- The layer that does the same from public values. -/
def intake : (c : G.Call) → G.Desk → Prog G.Call (Call.Ans G) (Call.Ans G c × G.Desk)
  | .reply i n e entry, d => do
    ((d.runs i n).elim [] fun y => I.split y.1 i y.2.1 e).forM fun y => call (R := Call.Ans G) (.aside i n y.1 y.2)
    desk X I.fill (.reply i n e entry) d
  | c, d => desk X I.fill c d

variable {Q : Type} {R : Q → Type} (S : Streaming Y) (hash : (z : Y.Raw) → Prog Q R (Y.Ans z))
  (under : G.H → (l : S.short.Label) → Prog Q R (S.short.Ans l))

/-- Holder `j` gets the answer of `F` under a label, and reads the pages. -/
def stream (j : G.H) (l : S.short.Label) : Prog Q R (S.long.Ans l) := do (S.lengthen l (← under j l)).via hash

/-- A step of an honest party. -/
def step (c : G.Call) (s : G.Real) : Prog Q R (Call.Ans G c × G.Real) := (taking X I c s).via fun
  | .inl z => (Y.expand z).via hash
  | .inr (j, P, u) => S.read P u <$> stream S hash under j (.inl u)

/-- What time shows of the stream that `p` gives, for a run of party `i` at the stage `o` and a label that is due. -/
def clocked (o : Option (Stage G)) (i : G.H) (u : G.Use) (p : Prog Q R (S.long.Raw u)) : Prog Q R (Option S.Shown) :=
  match o with
  | some t => if t.Due i u then (fun a : S.long.Raw u => some (S.shown t.prog u a)) <$> p else pure none
  | none => pure none

/-- A party draws fresh bytes, and its salt is their hash with `z`. -/
def salted (i : G.H) (z : Y.Beside) (s : G.Real) : Prog Q R (Option G.Dg × G.Real) :=
  if i ∉ G.corrupt ∧ s.known.isSome then do
    let b ← sample (unif Y.Fresh)
    let a : G.Dg ← hash (.inr (.salt b z))
    pure (some a, { s with
      count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store })
  else pure (none, s)
end Code

namespace Streaming
variable (S : Streaming Y)

/-- The calls of the environment. -/
inductive Act (S : Streaming Y)
  /-- A call of `SeedEngine.Statement.Real`. The calls that name streams or draw a salt do nothing here. The call for a private reply stays
  open, which gives the environment more than the specification does. -/
  | run (c : G.Call)
  /-- A party draws a salt. Its caller names what the salt hashes beside the fresh bytes. -/
  | draw (i : G.H) (z : Y.Beside)
  /-- Names the known keys, or answers of `F` in their place. Only the first such call counts. -/
  | fix (known : S.short.Named)
  /-- Reads the stream of a key under a label of another step. -/
  | read (a : G.KeyName) (x : S.Other)
  | hash (z : Y.Raw)
  /-- Asks what time shows of the stream under `u` in run `n` of party `i`. -/
  | clock (i : G.H) (n : ℕ) (u : G.Use)

variable {S} in
/-- The answers. -/
@[reducible] def Act.Ans : S.Act → Type
  | .run c => Call.Ans G c
  | .draw .. => Option G.Dg
  | .fix _ => Unit
  | .read _ x => S.long.Out x
  | .hash z => Y.Ans z
  | .clock .. => Option S.Shown

/-- Environments. -/
abbrev Holder := Prog S.Act Act.Ans
/-- Programs that call `H'` and ask for the answers of `F` under labels. -/
abbrev Solving := Prog (Y.Raw ⊕ S.short.Label) (Two Y.Ans S.short.Ans)
end Streaming
open Streaming

section Worlds
variable {α : Type} {S : Streaming Y} (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn)

/-! ## The engine on keys

The seeds of the sets in `C` are hidden, and `C⁺` is one of them, as in `Keyed.Statement.Worlds`. -/

/-- The honest parties, with the named keys beside their state. An answer of `F` under a hidden key is a call. -/
def opened (c : S.Act) (s : G.Real × Option S.short.Named) : S.Solving (c.Ans × G.Real × Option S.short.Named) :=
  let hash (z : Y.Raw) : S.Solving (Y.Ans z) := call (R := Two Y.Ans S.short.Ans) (.inl z)
  let under (l : S.short.Label) : S.Solving (S.short.Ans l) :=
    if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l)
    else pure ((s.2.getD (Classical.arbitrary _)).at F l)
  match c with
  | .run (.fix _) => pure ((), s)
  | .run (.draw _) => pure (none, s)
  | .run c => (fun o => (o.1, o.2, s.2)) <$> step X I S hash (fun _ => under) c s.1
  | .draw i z => (fun o => (o.1, o.2, s.2)) <$> salted hash i z s.1
  | .fix k => pure ((), { s.1 with known := some fun _ => s.1.hid }, some (s.2.getD k))
  | .read a x => (·, s) <$> do (S.lengthen (.inr (a, x)) (← under (.inr (a, x)))).via hash
  | .hash z => (·, s) <$> hash z
  | .clock i n u => (·, s) <$> clocked S (realStage s.1 i n) i u (stream S hash (fun _ => under) i (.inl u))

/-- The whole run, with these answers as calls. -/
def exposed (A : S.Holder α) : S.Solving α := Prod.fst <$> A.serve (opened X I C F) (.first (Classical.arbitrary _), none)

/-- **The engine as specified, on keys.** Hidden keys are uniform. Those in `T` are random functions already, and with `T = ∅` all answers under hidden keys
come from `F`. -/
def keyed (T : Finset G.KeyName) (A : S.Holder α) : PMF α := (unif S.short.Keys).bind fun k => (unif S.short.Streams).bind fun r =>
  Y.oracle.law ((exposed X I C F A).via (Keyed.answering fun l => if S.short.keyOf l ∈ T then r l else F (k (S.short.keyOf l)) l))

/-- **The solver for the hidden key `a`.** It runs the environment once, with the honest parties. -/
def solver (T : Finset G.KeyName) (a : G.KeyName) (A : S.Holder Prop) : S.Solving Prop :=
  Keyed.toKey F S.short.keyOf T (hiddenKeys C) a (exposed X I C F A)

/-- The sum of the PRF terms, one for each hidden key outside `T`. -/
def terms (T : Finset G.KeyName) (A : S.Holder Prop) : ℝ := ∑ a ∈ hiddenKeys C \ T, Keyed.prf Y.oracle F (solver X I C F T a A)

/-! ## The ideal world -/
variable (M : G.Program → G.Matching) (τ : Y.Book) (g : S.long.Streams)

/-- The stream under a label: a uniform one from `g` under a hidden key, and else the pages under the answer of `F`. -/
def given (k : S.short.Named) (l : S.short.Label) : S.long.Ans l :=
  if S.short.keyOf l ∈ hiddenKeys C then g l else S.lengthened τ l (k.at F l)

variable (Y) in
/-- Programs that call the functionality, and `H'` beside names. -/
abbrev Acting := Prog (G.Both ⊕ Y.Other) (Two (Both.Ans G) Hashing.Other.Ans)

/-- Names go to the oracle of the functionality, pages stand in `τ`, and all other calls go on. -/
def onward : (z : Y.Raw) → Acting Y (Y.Ans z)
  | .inl x => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl (.inr (.hash (.name x))))
  | .inr (.page κ p) => pure (τ (κ, p))
  | .inr z => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inr z)

/-- The simulator of `SeedEngine.Statement.Simulator` behind the layer for strings, with its calls of the hash as the specification makes them. -/
def inward (c : G.Call) (s : G.Desk × G.Sim) : Acting Y (Call.Ans G c × G.Desk × G.Sim) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (front X M) s.2).via fun
    | .inr (.hash z) => (Y.expand z).via (onward τ)
    | c => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl c)

/-- **The answer of the ideal world to a call.** It hands the calls of honest parties on, runs the simulator and keeps the named keys. Streams of
hidden keys under labels of other steps come from `g`, which stands beside the simulator (`OwnSide`). A call for time takes the stage from the
state of the simulator and the stream from `given`. -/
def simulator (c : S.Act) (s : (G.Desk × G.Sim) × Option S.short.Named) :
    Acting Y (c.Ans × (G.Desk × G.Sim) × Option S.short.Named) :=
  match c with
  | .run (.fix _) => pure ((), s)
  | .run (.draw _) => pure (none, s)
  | .run c => (fun o => (o.1, o.2, s.2)) <$> inward X I M τ c s.1
  | .draw i _ => (fun o => (o.1, o.2, s.2)) <$> inward X I M τ (.draw i) s.1
  | .fix k => (fun o => (o.1, o.2, some (s.2.getD k))) <$>
      inward X I M τ (.fix fun P => Answers.table fun u => S.read P u (given C F τ g k (.inl u))) s.1
  | .read a x => pure (given C F τ g (s.2.getD (Classical.arbitrary _)) (.inr (a, x)), s)
  | .hash z => (·, s) <$> onward τ z
  | .clock i n u => (·, s) <$> clocked S (simStage s.1.2 i n) i u
      (pure (s.2.elim (Classical.arbitrary _) fun k => given C F τ g k (.inl u)))

/-- The environment with the simulator, as a program that calls the two sides of the functionality. -/
def simulated (A : S.Holder α) : Prog G.Both (Both.Ans G) α :=
  aside (fun z : Y.Other => unif z.Ans) (Prod.fst <$> A.serve (simulator X I C F M τ g) ((⟨0, fun _ _ => none⟩,
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩), none))

/-- **The ideal world.** -/
def ideal (A : S.Holder α) : PMF α :=
  (unif Y.Book).bind fun τ => (unif S.long.Streams).bind fun g => (func X M).law (simulated X I C F M τ g A)
end Worlds

/-! ## Counts, premises and the price -/
variable {S : Streaming Y}

/-- A class of calls of the engine. -/
def Streaming.Act.mark (o : G.Call → Bool) : S.Act → Bool
  | .run c => o c
  | .draw i _ => o (.draw i)
  | _ => false

/-- The input of a start that the party takes. -/
def Streaming.Act.taken : (c : S.Act) → c.Ans → Option G.Name
  | .run c, a => Call.taken c a
  | _, _ => none

/-- The calls in which a stream may be read. -/
def Streaming.Act.reads : S.Act → Bool
  | .run c => c.reads
  | .read .. | .clock .. => true
  | _ => false

/-- The calls of `H'`. -/
def Streaming.Act.hashes : S.Act → Bool
  | .hash _ => true
  | _ => false

/-- The counts of `Counts.Bound`, at most `p` calls of `H'` in the forms of this folder, and at most `m` calls that may read a stream. -/
def Keeps {α : Type} (A : S.Holder α) (N : Counts) (p m : ℕ) : Prop :=
  N.Under Act.mark Act.taken A ∧ A.Calls Act.hashes p ∧ A.Calls Act.reads m

/-- The numbers in the bound: `k` and `link` as in `SeedEngine.Realizes`, `δ` and `apart` as in `Keyed.Realizes`, the share `η` of streams of `H'` that run
out, and a bound `most` on the keys of pages under one label. -/
structure Sizes where
  (k link apart most : ℕ)
  (δ η : ℝ)

variable (S) in
/-- The premises of `Keyed.Realizes`, and those on time, `η` and `most`. Setting and programs keep their rules, check rings are large, values that are read
from a uniform stream lie near uniform, time tells little of them, few streams of `H'` run out, and the seed of `C⁺` is hidden. -/
structure Premises (X : G.Profile) (M : G.Program → G.Matching) (C : Finset G.Sets) (z : Sizes) : Prop where
  setting : G.Ok
  profile : X.Ok M
  one : 1 ≤ z.k
  rings : ∀ c ∈ X.used, z.k ≤ residues (G.ring c).Λ
  linked : z.link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked
  reads : S.long.Reads X z.δ z.apart
  timed : S.Timed X z.δ z.apart
  suffices' : Suffices X z.η
  most : ∀ l, (S.reach l).keys ≤ z.most
  plus : G.plus ∈ C

variable (Y) in
/-- The price sums `ε_run` and the price of reading, with the `p` calls and one more call for each step among the calls of the hash, and three more
terms: streams that run out in each world, fresh bytes that are guessed or repeat, and equal keys of pages among at most `n` keys. Time has no
term of its own, but its calls count among the `m` calls that read. To see the time of a step takes one call for each hidden label that the step
reads, so `m` may be many times the number of steps that read. -/
def price (X : G.Profile) (z : Sizes) (N : Counts) (p m : ℕ) : ℝ :=
  let N' : Counts := { N with hashes := N.hashes + p + N.steps }
  let n : ℝ := (1 + Y.first.keys + 3 * z.most * Fintype.card G.Sets) * (N'.hashes + N.steps + m)
  bound X N' z.k z.link + G.readCost N' m z.δ z.apart + 2 * N'.calls G * z.η +
    N.salts * (p + N.salts) / Fintype.card Y.Fresh + 6 * n ^ 2 / Fintype.card G.Dg

/-! ## The claims -/

/-- **Theorem 1 for the engine as specified, on keys.** -/
def Realizes : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (M : G.Program → G.Matching)
  (C : Finset G.Sets) (z : Sizes), Premises S X M C z → ∀ (I : Intake G) (F : S.short.Fn), ∀ T ⊆ hiddenKeys C,
  ∀ (A : S.Holder Prop) (N : Counts) (p m : ℕ), Keeps A N p m →
    |(keyed X I C F T A True).toReal - (ideal X I C F M A True).toReal| ≤ price Y X z N p m + |terms X I C F T A|

/-- **On random functions in place of all hidden keys** the bound is a statistical distance. -/
def RealizesUnkeyed : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (M : G.Program → G.Matching)
  (C : Finset G.Sets) (z : Sizes), Premises S X M C z → ∀ (I : Intake G) (F : S.short.Fn) (α : Type)
  (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (keyed X I C F (hiddenKeys C) A) (ideal X I C F M A) ≤ price Y X z N p m

/-- **The calls of a solver.** It asks its challenge only for labels of its key `a`, and at most `perKey a` times for each call that may read a
stream. Let at most `b` pages be read for a first coin or under a label. Then a call of the hash that `ε_run` counts costs at most `1 + b` calls of `H'`, a
call that reads costs `b` for each set, and a salt or one of the `p` calls costs one, for programs of the stated shape. A party here reads all pages of
a stream at each step, spare pages among them, where the specification reads a spare page only after a refusal. -/
def Queries : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (T : Finset G.KeyName) (a : G.KeyName) (A : S.Holder Prop) (N : Counts) (p m : ℕ), Keeps A N p m →
  (solver X I C F T a A).Calls (Sum.elim (fun _ => false) fun l => S.short.keyOf l ≠ a) 0 ∧
  (solver X I C F T a A).Calls Sum.isRight (perKey a * m) ∧
  (X.Shaped → ∀ b, ∑ k, Y.first.count k ≤ b → (∀ l, ∑ k, (S.reach l).count k ≤ b) →
    (solver X I C F T a A).Calls Sum.isLeft ((1 + b) * N.calls G + b * Fintype.card G.Sets * m + N.salts + p))

/-- **The call for time serves each stream that a step reads,** at the stage of the run before the step or after it. A call for known values is apart:
it reads seeds under the name of a run that has passed Join, and the step that notes such a run leaves it going on with this program and name. -/
def TimeCovers : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (I : Intake G) (c : G.Call) (s : G.Real),
  Common.Leaves (fun r => (∀ j P u, .inr (j, P, u) ∈ r.2 →
      (∃ n t, (realStage s j n = some t ∨ realStage r.1.2 j n = some t) ∧ t.prog = P ∧ t.Due j u) ∨
      ∃ n late rid U, c = .peek j n late ∧ s.joined j n = some (P, rid) ∧ u = .seed rid U ∧ Has j u.key) ∧
      ∀ j n, r.1.2.joined j n = s.joined j n ∨ ∃ t, realStage r.1.2 j n = some t ∧ r.1.2.joined j n = some (t.prog, t.rid))
    ((taking X I c s).serve (fun y l => (·, y :: l) <$> (call y : G.Asking _)) [])

end SeedEngine.Specified
