import SeedEngine.Specified.Statement.Parties
import SeedEngine.Specified.Statement.Dealer
import SeedEngine.Setup.Statement.Engine

/-! # The engine as specified: from the set-up to the functionality

The honest parties of `Statement.Parties` read what a set-up has stored, through the code between the levels of
`Setup.Statement.Engine`, whose model holds here too. Corruption is static, and all oracles have classical calls. The last claims join all steps: the set-up of Algorithm 6 or the
dealer of section 7 in the specification `specs/seed-engine.md`, labels of `F` by use, long streams from a cipher in counter mode or from pages, salts from fresh bytes, coins from
streams, the two keys of the first coin, the strings of rounds, and the time that shows refused strings of streams under keys.

**Still no instance.**
1. A party that reads on when a stream runs out (`Statement.Oracle`).
2. Time shows refused strings under labels of the engine only. The time of arithmetic, of the set-up and of other steps is left out.
3. The environment forms the whole input of a name, with what a party takes from memory.
4. Labels name parties and sets, and each seed has a pad of its own in Algorithm 6. The specification writes places and reads one stream,
   and it agrees where all terms list the same holders in one order with one family.
5. One set-up is admitted, for one profile and all holders of the key. A game holds runs on a KEM or deals of honest dealers, not both. The name of a deal is
its salt, which the specification hashes again with the terms and the dealer. A dealer that sends keys to a wrong holder or twice, the steps against this (marks
on links, digests beside reports and a signed clearance) and the digests that end stored forms and dealt strings are left out.
6. Runs of section 11 and the sealed form of section 12 of the specification. Tests on public values, timeouts and restarts are left to the environment. The refusals of programs, of
short sets of preparers and of too many slots are premises on the profile.
7. A party that reads from a seed only the entries that this seed serves for the program of the batch. Here a reading gives all entries of one table for all owners and programs. With the three labels
   of the specification the price of counter mode counts the blocks of all of them. The figures of `Statement.Cipher` and `Statement.CipherSized` take the other entries from a fourth part of the label,
   which the specification lacks, and no claim says that a run ignores them.
8. The round in the label of a cover, which the specification writes in one byte. Here it is free modulo `2¹⁶` (`Stage.Due`).

Dots of a batch join in the check as in section 10 (`DotsJoin`, `DotsKeep`). No program with joined products is shown under the premises
of this file. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open SeedEngine.Setting (Has hiddenKeys Counts)
open Setup.Setting (Serves Gate Look Draw Wire Hedging Derive fromRun naming hiddenSets front idealWith reorder hedged unhedged
  freshOpens freshSimulator wiredBound wiredTerms)
open Keyed (Parts Counter expanded expanding toLabel prf prp)
open Streaming Dealing

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  {B Q α : Type} {RB : B → Type} {R : Q → Type}

variable (S P) in
/-- The calls of the environment at the level of the engine. -/
inductive Top
  /-- A call of the engine. The calls that name streams or draw a salt do nothing here, and the call for a private reply stays open. -/
  | run (c : E.Call)
  /-- A party draws a salt. What it hashes beside the fresh bytes may read the name of the admitted set-up. -/
  | draw (i : E.H) (z : P.Dg → Y.Beside)
  /-- Party `i` admits its stored run. -/
  | admit (i : E.H) (m : P.Id)
  /-- Party `i` reads the stream of a key that it has, under a label of another step. -/
  | stream (i : E.H) (a : E.KeyName) (x : S.Other)
  | hash (z : Y.Raw)
  /-- Asks what time shows of the stream under `u` in run `n` of party `i`. -/
  | clock (i : E.H) (n : ℕ) (u : E.Use)

/-- The answers. -/
@[reducible] def Top.Ans : Top S P → Type
  | .run c => c.Ans
  | .draw .. => Option E.Dg
  | .admit .. => Unit
  | .stream _ _ x => Option (S.long.Out x)
  | .hash z => Y.Ans z
  | .clock .. => Option S.Shown

variable (S P) in
/-- An environment of set-up and engine. -/
abbrev Joint (B : Type) (RB : B → Type) := Prog ((B ⊕ P.Look) ⊕ Top S P) (Two (Two RB Look.Ans) Top.Ans)

variable (S P) in
/-- What the code between the levels hands on. -/
inductive Down
  | fix (name : P.Dg)
  | run (c : E.Call) (runs : E.H → Option P.Id)
  | draw (i : E.H) (z : Y.Beside)
  | stream (i : E.H) (m : P.Id) (a : E.KeyName) (x : S.Other)
  | hash (z : Y.Raw)
  | clock (i : E.H) (n : ℕ) (u : E.Use) (runs : E.H → Option P.Id)

/-- The answers. -/
@[reducible] def Down.Ans : Down S P → Type
  | .fix _ => Unit
  | .run c _ => c.Ans
  | .draw .. => Option E.Dg
  | .stream _ _ _ x => S.long.Out x
  | .hash z => Y.Ans z
  | .clock .. => Option S.Shown

variable (S P) in
/-- Programs between the levels. -/
abbrev Between (B : Type) (RB : B → Type) := Prog ((B ⊕ P.Look) ⊕ Down S P) (Two (Two RB Look.Ans) Down.Ans)

/-- The code between the levels. Calls of the set-up and admissions go through `Setup.Setting.gate`. A party draws a salt or reads a stream
only after it has admitted its run. A call for time needs a run of the engine, and so a salt and an admission. -/
def gate (c : (B ⊕ P.Look) ⊕ Top S P) (t : Gate E P) : Between S P B RB (Two (Two RB Look.Ans) Top.Ans c × Gate E P) :=
  let down (c : Down S P) : Between S P B RB c.Ans := .ask (.inr c) .ret
  let old := Setup.Setting.gate T (R := Two (Two RB Look.Ans) Down.Ans) (fun c => .ask (.inl c) .ret) fun
    | .fix n => down (.fix n)
    | .run c runs => down (.run c runs)
    | .stream .. => pure (Classical.arbitrary _)
  match c with
  | .inl c => old (.inl c) t
  | .inr (.admit i m) => old (.inr (.admit i m)) t
  | .inr (.run c) => (·, t) <$> down (.run c t.runs)
  | .inr (.draw i z) => if (t.runs i).isSome then (·, t) <$> down (.draw i (z (t.name.getD (Classical.arbitrary _)))) else pure (none, t)
  | .inr (.stream i a x) =>
    match t.runs i with
    | some m => if Has i a then (some ·, t) <$> down (.stream i m a x) else pure (none, t)
    | none => pure (none, t)
  | .inr (.hash z) => (·, t) <$> down (.hash z)
  | .inr (.clock i n u) => (·, t) <$> down (.clock i n u t.runs)

/-- The environment behind this code. -/
def gated (A : Joint S P B RB α) : Between S P B RB α := Prod.fst <$> A.serve (gate T) ⟨none, fun _ => none, fun _ => False⟩

variable (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn)

/-- The honest parties of the engine, where `stored j m l` is the answer of `F` that holder `j` gets from its run `m`. -/
def parties (hash : (z : Y.Raw) → Prog Q R (Y.Ans z)) (stored : E.H → P.Id → (l : S.short.Label) → Prog Q R (S.short.Ans l)) :
    (c : Down S P) → E.Real → Prog Q R (c.Ans × E.Real)
  | .fix _, s => pure ((), { s with known := some fun _ => s.hid })
  | .run (.fix _) _, s => pure ((), s)
  | .run (.draw _) _, s => pure (none, s)
  | .run c runs, s => step X I S hash (fun j l => (runs j).elim (pure (Classical.arbitrary _)) (stored j · l)) c s
  | .draw i z, s => salted hash i z s
  | .stream i m a x, s => (·, s) <$> stream S hash (stored · m) i (.inr (a, x))
  | .hash z, s => (·, s) <$> hash z
  | .clock i n u runs, s => (·, s) <$> clocked S (realStage s i n) i u
      (stream S hash (fun j l => (runs j).elim (pure (Classical.arbitrary _)) (stored j · l)) i (.inl u))

/-- **The environment with the engine as specified and `H'`,** as an environment of the set-up. -/
def above (A : Joint S P B RB α) : Prog (B ⊕ P.Look) (Two RB Look.Ans) α :=
  aside Y.law (Prod.fst <$> (gated T A).serve (Q' := (B ⊕ P.Look) ⊕ Y.Raw) (R' := Two (Two RB Look.Ans) Y.Ans) (σ := E.Real) (fun
    | .inl c, s => .ask (.inl c) fun a => .ret (a, s)
    | .inr c, s => parties X I (R := Two (Two RB Look.Ans) Y.Ans) (fun z => .ask (.inr z) .ret)
        (fromRun T F fun c => .ask (.inl (.inr c)) .ret) c s)
      (.first (Classical.arbitrary _)))

/-! ## The ideal step as a part of the environment of the engine -/
variable (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)

/-- The first state of the ideal step. -/
def blank (P : Setup.Setting) : P.Func := ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩

/-- The environment with the ideal world of the set-up, as an environment that names keys to the engine. -/
def beneath (A : Joint S P B RB α) : S.Holder α := do
  let z ← sample Z.first
  aside (Draw.law P) (Prod.fst <$> (gated T A).serve (σ := Z.σ × P.Func) (R' := Two Act.Ans (Draw.Ans P)) (fun
    | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((front opens Z c s.1).serve Setup.Setting.step s.2).via fun w => .ask (.inr w) .ret
    | .inr (.fix n), s => .ask (.inr (.inl n)) fun hid =>
        .ask (.inl (.fix (naming T F n ((s.2.named n).getD (Classical.arbitrary _)) hid))) fun _ => .ret ((), s)
    | .inr (.run c _), s => .ask (.inl (.run c)) fun a => .ret (a, s)
    | .inr (.draw i z), s => .ask (.inl (.draw i z)) fun a => .ret (a, s)
    | .inr (.stream _ _ a x), s => .ask (.inl (.read a x)) fun a => .ret (a, s)
    | .inr (.hash z), s => .ask (.inl (.hash z)) fun a => .ret (a, s)
    | .inr (.clock i n u _), s => .ask (.inl (.clock i n u)) fun a => .ret (a, s)) (z, blank P))

/-- **The ideal world:** the chance of a true result with the functionality and the simulator of the engine, beside the ideal step and the
simulator `Z` of the set-up. -/
def goal (M : E.Program → E.Matching) (A : Joint S P B RB Prop) : ℝ :=
  (ideal X I C (Classical.arbitrary _) M (beneath T F opens Z A) True).toReal

/-! ## The solvers for hidden seeds and hidden keys for covers -/

variable (S P) in
/-- Programs that call `H'` and ask for answers of `F` by name and label. -/
abbrev Solving := Prog (Y.Raw ⊕ P.Dg × S.short.Label) (Two Y.Ans fun z => S.short.Ans z.2)

/-- The whole run over the ideal step. An answer of `F` under such a key is a call. -/
def revealed (A : Joint S P B RB α) : Solving S P α := do
  let z ← sample Z.first
  aside (Draw.law P) (Prod.fst <$> (gated T A).serve (σ := (Z.σ × P.Func) × E.Real)
    (R' := Two (Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (Draw.Ans P)) (fun
    | .inl c, s => (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$>
        ((front opens Z c s.1.1).serve Setup.Setting.step s.1.2).via fun w => .ask (.inr w) .ret
    | .inr c, s => (fun r => (r.1, s.1, r.2)) <$> parties X I (fun z => .ask (.inl (.inl z)) .ret) (fun j m l =>
        if S.short.keyOf l ∈ hiddenSets C then .ask (.inl (.inr ((s.1.2.name m).getD (Classical.arbitrary _), l))) .ret
        else fromRun T F (fun c => (Prod.fst <$> Setup.Setting.step (.inl (.look c)) s.1.2).via fun w => .ask (.inr w) .ret) j m l) c s.2)
      ((z, blank P), .first (Classical.arbitrary _)))

/-- **The solver for the key `a`** runs this once. -/
def setSolver (a : E.KeyName) (A : Joint S P B RB Prop) : Solving S P Prop :=
  Keyed.toKey (fun k z => F z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (hiddenSets C) a (revealed T X I F opens Z C A)

/-- The sum of their PRF terms. -/
def setTerms (A : Joint S P B RB Prop) : ℝ :=
  ∑ a ∈ hiddenSets C, prf Y.oracle (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (setSolver T X I F opens Z C a A)

/-! ## Counts -/

/-- A class of calls at the level of the engine, read on the calls that they become. -/
def Top.mark (o : S.Act → Bool) : (B ⊕ P.Look) ⊕ Top S P → Bool
  | .inr (.run c) => o (.run c)
  | .inr (.draw i z) => o (.draw i (z (Classical.arbitrary _)))
  | .inr (.stream _ a x) => o (.read a x)
  | .inr (.hash z) => o (.hash z)
  | .inr (.clock i n u) => o (.clock i n u)
  | _ => false

/-- The input of a start that the party takes. -/
def Top.taken : (c : (B ⊕ P.Look) ⊕ Top S P) → Two (Two RB Look.Ans) Top.Ans c → Option E.Name
  | .inr (.run c), a => Setting.Call.taken c a
  | _, _ => none

/-- The counts of `Keeps`. -/
def Counted (A : Joint S P B RB α) (N : Counts) (p m : ℕ) : Prop :=
  N.Under (fun o => Top.mark (Act.mark o)) Top.taken A ∧ A.Calls (Top.mark Act.hashes) p ∧ A.Calls (Top.mark Act.reads) m

/-- The calls that may bring a new label of a seed: starts, and reads under labels of other steps. Time reads seeds under names of starts only. -/
def Streaming.Act.brings : S.Act → Bool
  | .run c => c.starts
  | .read .. => true
  | _ => false

/-! ## Labels by use, and a cipher in counter mode -/

variable (S P) in
/-- The function under seeds and keys for covers, as the specification builds it. A label has parts, one for each use, and `F₀` answers
each part. At a *long* part this answer holds the key of a cipher, and `gen` is counter mode with at most `blocks` blocks. At other parts `gen` takes
uniform values to uniform values, as the identity does. In the form with Keccak no part is long, and `blocks` is zero. -/
structure Form where
  π : Parts (P.Dg × S.short.Label) fun z => S.short.Ans z.2
  Y₀ : π.B → Type
  [fin : ∀ b, Fintype (Y₀ b)] [some : ∀ b, Nonempty (Y₀ b)]
  F₀ : S.short.Key → (b : π.B) → Y₀ b
  gen : (b : π.B) → Y₀ b → π.Z b
  long : π.B → Prop
  (Blk κ : Type)
  [blk : Fintype Blk] [blk' : Nonempty Blk] [key : Fintype κ] [key' : Nonempty κ]
  enc : κ → Equiv.Perm Blk
  counter : Counter {l // long l} (fun l => π.Z l) Blk
  (parts blocks : ℕ)
  seeds : ∀ z i, long (π.part z i) → S.OfSeed z.2
  count : ∀ z, π.count z ≤ parts
  len : ∀ l, counter.len l ≤ blocks
  plain : ∀ b, ¬ long b → expanded gen b = unif _
  cipher : ∀ l : {l // long l}, expanded gen l = (unif κ).map (counter.gen enc l)

attribute [instance] Form.fin Form.some Form.blk Form.blk' Form.key Form.key'

namespace Form
variable (L : Form S P)
/-- The function on labels. -/
def fn : P.Dg → S.short.Fn := fun x k l => L.π.joined (fun k b => L.gen b (L.F₀ k b)) k (x, l)

/-- One term for `F₀` under each hidden seed and key for covers, and `parts` terms for the cipher for each hidden seed and each of `n` calls that
may bring a new label. -/
def terms (A : Joint S P B RB Prop) (n : ℕ) : ℝ :=
  ∑ a ∈ hiddenSets C, prf Y.oracle L.F₀ (((setSolver T X I L.fn opens Z C a A).via L.π.asking).via (expanding L.gen)) +
    ∑ U ∈ C, ∑ m ∈ range (L.parts * n),
      prp Y.oracle L.enc ((toLabel L.gen L.long m ((setSolver T X I L.fn opens Z C (.inl U) A).via L.π.asking)).via L.counter.atLong)

/-- The price of counter mode. It counts each start, each long part and the longest stream at its full length with all spare blocks, so the
figures for AES in `proofs/seed-engine.md` are no instance (`Statement.Cipher` and `Statement.CipherSized` count names and the blocks that are read, and these
figures stay computed there too). In the instance of `Witness.Size` a stream has `2¹⁵` blocks of data and 193 times as many with its spares. There a
start or a read costs `2^(-82.2)`, against `2^(-97.4)` on the data alone, and `2¹⁸` blocks of data would give `2^(-76.2)`. So this price is over `2⁻¹⁹` at `2⁶⁴` starts, over `2⁻¹⁴`
at `2⁶⁴` batches of 25, and over 1 at `2⁸³` starts, which the caps of `PriceAtSize` allow. -/
def squares (n : ℕ) : ℝ := #C * (L.parts * n) * (L.blocks * (L.blocks - 1) / 2 / Fintype.card L.Blk)
end Form

/-! ## `F` under seeds and keys for covers as an oracle -/

variable (S P) in
/-- An environment that also calls this function on any name, key and label. -/
abbrev Caller (B : Type) (RB : B → Type) := Prog (((B ⊕ P.Look) ⊕ Top S P) ⊕ P.Dg × S.short.Key × S.short.Label)
  (Two (Two (Two RB Look.Ans) Top.Ans) fun y => S.short.Ans y.2.2)

/-- The environment, with these calls answered. -/
def Caller.at (A : Caller S P B RB α) (F : P.Dg → S.short.Fn) : Joint S P B RB α :=
  A.via (Keyed.answering fun y : P.Dg × S.short.Key × S.short.Label => F y.1 y.2.1 y.2.2)

variable (S P) in
/-- The mean over a uniform function. -/
def overF (f : (P.Dg → S.short.Fn) → ℝ) : ℝ := (∑ F, f F) / Fintype.card (P.Dg → S.short.Fn)

/-! ## The claims -/

/-- **The engine as specified on the ideal step of the set-up,** under any simulator for it. Each set in `C` holds all corrupt holders. -/
def OnStep : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) → ∀ (I : Intake E) (F : P.Dg → S.short.Fn)
  (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (A : Joint S P B RB Prop) (N p m),
  Counted A N p m → |(idealWith opens Z).Pr (above T X I F A) - goal T X I F opens Z C M A| ≤
    price Y X z N p m + |setTerms T X I F opens Z C A|

/-- **Labels by use and long streams.** The terms for the function on labels differ from the terms for `F₀` and the cipher by at most
`squares`. -/
def ByUse : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (L : Form S P) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) (A : Joint S P B RB Prop) (n : ℕ), A.Calls (Top.mark Act.brings) n →
  |setTerms T X I L.fn opens Z C A - L.terms T X I opens Z C A n| ≤ L.squares C n

/-- **The engine as specified, from its set-up to the functionality.** The first part starts from Algorithm 6, with `q` calls of the hash
for pair keys and `q'` of the hashes for salts and coins. The second starts from a dealer, with `d` deals and `q` calls of its hashes. -/
def Whole : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : Counts) (p m n : ℕ),
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
    Counted A N p m → A.Calls (Top.mark Act.brings) n → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
    A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' ≤ goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredBound (unhedged D A') q +
      (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + price Y X z N p m +
      |L.terms T X I (freshOpens D) (freshSimulator D) C A n| + L.squares C n) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (d q : ℕ), Counted A N p m → A.Calls (Top.mark Act.brings) n →
    A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q →
    let A' := above T X I L.fn A
    dealtFresh D A' ≤ goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' d + dealtCost D d q + price Y X z N p m +
      |L.terms T X I Post.opens (dealtSimulator D) C A n| + L.squares C n

/-- **The same with `F` under seeds and keys for covers as an oracle,** for `n` calls of it by the environment. Each costs one over the number of
keys. The ideal world and the terms of solvers are means over `F`. The form with AES is no instance. With pages this is the form with Keccak in part: the
specification has one KMAC, and here the function under pair keys and under the key of a dealer is a fixed one apart from the oracle, with its PRF terms. The solvers in
these terms hold `F` as a table. That one solver may draw it value by value is a remark. -/
def WholeOracle : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (N : Counts) (p m n : ℕ),
  (∀ (W : P.Wiring) (D : Hedging W) (A : Caller S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
    (∀ F, Counted (A.at F) N p m) → A.Calls Sum.isRight n →
    A.Calls (fun | .inl (.inl (.inl (.inl (.hash _)))) => true | _ => false) q →
    A.Calls (fun | .inl (.inl (.inl (.inr _))) => true | _ => false) q' →
    let A' (F : P.Dg → S.short.Fn) := (above T X I F (A.at F)).via (reorder D)
    overF S P (fun F => hedged D (A' F)) ≤
      overF S P (fun F => goal T X I F (freshOpens D) (freshSimulator D) C M (A.at F) + wiredBound (unhedged D (A' F)) q) +
      (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + price Y X z N p m + n / Fintype.card S.Key) ∧
  ∀ (D : Dealing P) (A : Caller S P D.Post Post.Ans Prop) (d q : ℕ), (∀ F, Counted (A.at F) N p m) → A.Calls Sum.isRight n →
    A.Calls (fun | .inl (.inl (.inl c)) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl (.inl c)) => c.hashes | _ => false) q →
    let A' (F : P.Dg → S.short.Fn) := above T X I F (A.at F)
    overF S P (fun F => dealtFresh D (A' F)) ≤
      overF S P (fun F => goal T X I F Post.opens (dealtSimulator D) C M (A.at F) + dealtTerms D (A' F) d) +
      dealtCost D d q + price Y X z N p m + n / Fintype.card S.Key

/-- **The price at the sizes of the specification,** with the modulus `q` or with both moduli. Take the caps of `Counts.Capped` with the `p` calls and
one more call for each step among the calls of the hash, at most `2¹²⁸` calls that read, 64 fresh bytes, two keys for the first coin, three for a label, `2³¹` sets, refused strings
that cost `2⁻¹²⁹` in all, and a share `2⁻²⁶⁰` of streams that run out. Then the price is under `2⁻¹²⁰ + 2⁻¹²⁸`. With the modulus 1021 the price of
refused strings caps the calls that read further. -/
def PriceAtSize : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (l : ℕ), (E.Sized l ∨ E.Paired l) → E.Rings l X.rowed →
  ∀ (z : Sizes) (N : Counts) (p m : ℕ), z.k = q ^ 11 → z.link ≤ 1 → z.apart ≤ 1 → z.most ≤ 3 → z.η ≤ 1 / 2 ^ 260 →
  E.perStep * m * z.δ ≤ 1 / 2 ^ 129 → Counts.Capped { N with hashes := N.hashes + p + N.steps } X → m ≤ 2 ^ 128 →
  Fintype.card Y.Fresh = 2 ^ 512 → Y.first.keys ≤ 2 → Fintype.card E.Sets ≤ 2 ^ 31 →
  price Y X z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128

/-- **Both set-ups at the sizes of the specification.** Take a price as in `PriceAtSize`, keys of 256 bits, digests of 512 bits, 64 fresh bytes,
at most `2⁶⁴` runs among 32 parties or `2⁶⁴` deals, `2¹²⁸` calls of the hashes of the set-up and a KEM that fails with a chance of at most `2⁻¹⁷⁴`. Beside the terms
of solvers and the price of counter mode, the bound of `Whole` is under `2⁻¹¹⁹`, with `2⁻¹⁶⁹` more for each run on a KEM. *Terms and work* below says what stands
beside this figure. -/
def WholeAtSize : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : Counts) (p m n : ℕ), price Y X z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128 →
  Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 →
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop),
    Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 → W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
    Counted A N p m → A.Calls (Top.mark Act.brings) n →
    A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
      |L.terms T X I (freshOpens D) (freshSimulator D) C A n| + L.squares C n + 1 / 2 ^ 119 + Fintype.card P.Id / 2 ^ 169) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop), Fintype.card D.Fresh = 2 ^ 512 → Counted A N p m →
    A.Calls (Top.mark Act.brings) n → A.Calls (fun | .inl (.inl c) => c.deals | _ => false) (2 ^ 64) →
    A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) (2 ^ 128) →
    let A' := above T X I L.fn A
    dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' (2 ^ 64) +
      |L.terms T X I Post.opens (dealtSimulator D) C A n| + L.squares C n + 1 / 2 ^ 119

/-! ## Terms and work

The figure `2⁻¹¹⁹` is not the level of security. It stands beside the price of counter mode (`Form.squares`), which is the largest known term with AES, and
beside the terms of solvers.

**Number.** On a KEM there are up to `2⁶⁹` terms for the KEM and as many for pair keys. A search with work `2¹²⁸` for a secret of 256 bits gives `2⁻⁵⁹` for
each of the two sums. Three more terms are those of finders of collisions in the hashes of the set-up for names, keys and lists, which are fixed functions apart
from the oracle. With dealers there are up to `2⁶⁴` terms for deals and one for each run and party. The claim caps neither runs nor parties
there, and `2⁶⁴` deals to 13 honest holders among 31 parties need over `2⁷²` such terms. Each hidden seed and key for covers has one term. The cipher has `parts`
terms for each hidden seed and each start or read of another step. At `2⁶⁴` batches of 25 with three parts the same search gives `2^(-57.8)` for one seed.

**Work.** A solver runs the environment once, with all honest parties, and searches for no secret. The claims below count calls of oracles and no
other work. A party here reads all pages or blocks of a stream at each step, spare ones among them. In the instance of `Witness.Size` among 25 holders a seed has
2,508,288 pages under a name, 1,633 times those that hold data, and a party has 2,704,156 seeds. So a step may cost over `2⁴²` calls of `H'` with Keccak, or
`2^45.5` calls of the cipher with AES, which no claim counts. The count of `SetCalls` is over `2⁴³` for each call that reads, and over `2¹⁶³` at `2¹²⁰` such
calls. These pages lie outside the cap of `2¹²⁸` calls in `PriceAtSize`. A search for a key at this work gives `2^(-92.4)`, so `m` must fall by the seeds
and pages of a step before the PRF terms fit the figure. The solvers for the KEM, for pair keys and for deals run the same parties, and `AboveCalls` counts their
messages and reads only. These solvers answer `H'` themselves, and an answer of the chain has 17.8 million bytes in the instance. On a KEM each solver also draws all
slots at its start (`Setup.Statement.Kem`). That long answers can be drawn page by page is a remark. -/

/-- **The calls of a solver for a seed or a key for covers,** as in `Queries`. -/
def SetCalls : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets), ∀ a ∈ hiddenSets C, ∀ (A : Joint S P B RB Prop) (N p m), Counted A N p m →
  let D := setSolver T X I F opens Z C a A
  D.Calls (Sum.elim (fun _ => false) fun z => S.short.keyOf z.2 ≠ a) 0 ∧ D.Calls Sum.isRight m ∧
  (X.Shaped → ∀ b, ∑ k, Y.first.count k ≤ b → (∀ l, ∑ k, (S.reach l).count k ≤ b) →
    D.Calls Sum.isLeft ((1 + b) * N.calls E + b * Fintype.card E.Sets * m + N.salts + p))

/-- **The calls of the solvers in `Form.terms`.** A solver for `F₀` asks its challenge at most `parts` times for each call that reads, and a solver for the
cipher at most `blocks` times in all. Neither calls `H'` more often than the solver of `SetCalls`. -/
def FormCalls : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (L : Form S P) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) (a : E.KeyName) (A : Joint S P B RB Prop) (h m : ℕ),
  let D := setSolver T X I L.fn opens Z C a A
  D.Calls Sum.isLeft h → D.Calls Sum.isRight m →
  (((D.via L.π.asking).via (expanding L.gen)).Calls Sum.isLeft h ∧ ((D.via L.π.asking).via (expanding L.gen)).Calls Sum.isRight (L.parts * m)) ∧
  ∀ n, ((toLabel L.gen L.long n (D.via L.π.asking)).via L.counter.atLong).Calls Sum.isLeft h ∧
    ((toLabel L.gen L.long n (D.via L.π.asking)).via L.counter.atLong).Calls Sum.isRight L.blocks

/-- **The calls of the engine toward the set-up.** It sends no message, and a call that reads makes at most `N + 1` times as many reads of pair keys
as there are pairs. Here a party with itself counts as a pair too, so `N` holders have `N (N + 1) / 2` pairs. -/
def AboveCalls : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) (B α : Type) (RB : B → Type) (A : Joint S P B RB α) (o : B → Bool) (n m q : ℕ),
  A.Calls (fun | .inl (.inl c) => o c | _ => false) n → A.Calls (Top.mark Act.reads) m →
  A.Calls (fun | .inl (.inr (.read ..)) => true | _ => false) q →
  (above T X I F A).Calls (Sum.elim o fun _ => false) n ∧ (above T X I F A).Calls (fun | .inr (.read ..) => true | _ => false)
    (m * (Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1)) + q)

end SeedEngine.Specified
