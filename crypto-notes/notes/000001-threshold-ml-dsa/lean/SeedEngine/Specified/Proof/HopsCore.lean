import SeedEngine.Specified.Proof.HopsBase
import Common.Tools.Coupled
/-! One run over a family of basic calls, the hosts that give the worlds between the two ends of the step, and the hops as claims. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β σ : Type}

/-- The basic calls: the two forms in which the environment calls the hash, the calls of the code, the naming of keys, and reads under
labels of other steps. -/
inductive HopsCore (S : Streaming Y)
  | raw (z : Y.Raw)
  | typed (z : G.Hash)
  | code (q : HopsQuery G)
  | fix (n : S.short.Named)
  | read (a : G.KeyName) (x : S.Other)

/-- The answers. -/
@[reducible] def HopsCore.Ans : HopsCore S → Type
  | .raw z => Y.Ans z
  | .typed z => Hash.Ans G z
  | .code q => HopsAns S q
  | .fix _ => Unit
  | .read _ x => S.long.Out x

variable (S) in
/-- Programs that make basic calls. -/
abbrev HopsRun := Prog (HopsCore S) HopsCore.Ans

section Front
variable (X : G.Profile) (I : Intake G) (k : HopsCode S σ) (fx : σ → σ) (st : Staging G σ)

/-- The code behind the layer for strings, as a host that makes basic calls. -/
def hopsFront (c : S.Act) (s : G.Desk × σ) : HopsRun S (c.Ans × G.Desk × σ) :=
  let go (c : G.Call) : HopsRun S (Call.Ans G c × G.Desk × σ) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve k s.2).via fun q => call (R := HopsCore.Ans) (.code q)
  match c with
  | .run (.fix _) => pure ((), s)
  | .run (.draw _) => pure (none, s)
  | .run (.hash z) => (·, s) <$> call (R := HopsCore.Ans) (.typed z)
  | .run c => go c
  | .draw i _ => go (.draw i)
  | .fix n => (fun _ => ((), s.1, fx s.2)) <$> call (R := HopsCore.Ans) (.fix n)
  | .read a x => (·, s) <$> call (R := HopsCore.Ans) (.read a x)
  | .hash z => (·, s) <$> call (R := HopsCore.Ans) (.raw z)
  | .clock i n u => (·, s) <$> clocked S (st s.2 i n) i u (call (R := HopsCore.Ans) (.code (.inr u)))

/-- The environment with the code. -/
def hopsOuter (s₀ : σ) (A : S.Holder α) : HopsRun S α := Prod.fst <$> A.serve (hopsFront X I k fx st) (⟨0, fun _ _ => none⟩, s₀)
end Front

section Back
variable (C : Finset G.Sets) (F : S.short.Fn)

/-- The basic calls as the specification makes them, with pages in τ and hidden streams in g. -/
def hopsAbove (τ : Y.Book) (g : S.long.Streams) : (c : HopsCore S) → Option S.short.Named → Y.Code (c.Ans × Option S.short.Named)
  | .raw z, o => (·, o) <$> hopsPaged τ z
  | .typed z, o => (·, o) <$> (Y.expand z).via (hopsPaged τ)
  | .code q, o => (·, o) <$> hopsUp C F τ g o q
  | .fix n, o => pure ((), some (o.getD n))
  | .read a x, o => pure (given C F τ g (o.getD (Classical.arbitrary _)) (.inr (a, x)), o)

variable (S) in
/-- The pages as they stand with the salts, and the named keys with the pages as they stood when the keys were named. -/
abbrev HopsShelf := Shelf Y × Option (S.short.Named × Y.Book)

/-- The basic calls over the plain hash. The code reads known streams from the pages as they stand, if now is true, and else as they
stood when keys were named. It sees the tuple of an answer if the stream meets keep. -/
def hopsBelow (now : Bool) (keep : G.Tail → Prop) (g : S.long.Streams) (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) :
    (c : HopsCore S) → HopsShelf S → Prog G.Hash (Hash.Ans G) (c.Ans × HopsShelf S)
  | .raw z, s => (fun r => (r.1, r.2, s.2)) <$> shelve d z s.1
  | .typed z, s => (fun r => (r.1, r.2, s.2)) <$> (Y.expand z).serve (shelve d) s.1
  | .code (.inl z), s => (fun a => (hopsDrop keep z a, s)) <$> call z
  | .code (.inr u), s => pure (s.2.elim (Classical.arbitrary (S.long.Raw u)) fun n =>
      given C F (if now then s.1.1 else n.2) g n.1 (.inl u), s)
  | .fix n, s => pure ((), s.1, some (s.2.getD (n, s.1.1)))
  | .read a x, s => pure (given C F s.1.1 g ((s.2.map Prod.fst).getD (Classical.arbitrary _)) (.inr (a, x)), s)

/-- The run on given pages and hidden streams. -/
def hopsAboveOn (τ : Y.Book) (g : S.long.Streams) (D : HopsRun S α) : PMF α :=
  Y.oracle.law (Prod.fst <$> D.serve (hopsAbove C F τ g) none)

/-- Hidden streams are the pages under uniform keys. -/
def hopsShortWorld (D : HopsRun S α) : PMF α := (unif Y.Book).bind fun τ => (unif S.short.Streams).bind fun r =>
  hopsAboveOn C F τ (fun l => S.lengthened τ l (r l)) D

/-- Hidden streams are uniform. -/
def hopsAboveWorld (D : HopsRun S α) : PMF α := (unif Y.Book).bind fun τ => (unif S.long.Streams).bind fun g => hopsAboveOn C F τ g D

/-- The worlds over the plain hash. -/
def hopsBelowWorld (now : Bool) (keep : G.Tail → Prop) (D : HopsRun S α) : PMF α :=
  (unif (Lots Y)).bind fun ω => (unif S.long.Streams).bind fun g =>
    G.oracle.law (Prod.fst <$> D.serve (hopsBelow C F now keep g ω.1) ((ω.2, fun _ => none), none))
end Back

/-! ## Properties of a run -/

/-- All calls of the hash but those of the code for links. -/
def HopsCore.hashes : HopsCore S → Bool
  | .raw _ | .typed _ => true
  | .code q => hopsTails q
  | _ => false

/-- The reads that may touch pages. -/
def HopsCore.reads : HopsCore S → Bool
  | .code q => hopsSeeds q
  | .read .. => true
  | _ => false

/-- The run does not read the tuple in an answer to the code whose stream lies outside short. -/
def HopsRunBlind (short : Finset G.Tail) : HopsRun S α → Prop
  | .ret _ => True
  | .draw _ f => ∀ b, HopsRunBlind short (f b)
  | .ask (.code (.inl z)) f => ∀ a, f (hopsDrop (· ∈ short) z a) = f a ∧ HopsRunBlind short (f a)
  | .ask _ f => ∀ a, HopsRunBlind short (f a)

/-- The code reads a seed only under a name in D or under one that its calls for names have given since. -/
def HopsRunNamed : HopsRun S α → Set G.Dg → Prop
  | .ret _, _ => True
  | .draw _ f, D => ∀ b, HopsRunNamed (f b) D
  | .ask (.code (.inl z)) f, D => ∀ a, HopsRunNamed (f a) (hopsAdd D z a)
  | .ask (.code (.inr u)) f, D => (∀ n U, u = .seed n U → n ∈ D) ∧ ∀ a, HopsRunNamed (f a) D
  | .ask _ f, D => ∀ a, HopsRunNamed (f a) D

/-! ## Pages under hidden keys, in general -/
section Book
variable {O P K No Page : Type} {RO : O → Type} (r : P → Reach No)

/-- The pages of a point, the keys of a point, and all pages under one key. -/
inductive BookAsk (P K : Type)
  | tail (i : P)
  | keys (i : P)
  | column (κ : K)

variable (Page) in
/-- The answers. The keys of a point come with all pages under them. -/
@[reducible] def BookAsk.Ans : BookAsk P K → Type
  | .tail i => (r i).Pages Page
  | .keys i => (Fin (r i).keys → K) × (Fin (r i).keys → No → Page)
  | .column _ => No → Page

/-- The number of keys that a call touches. -/
def bookWeight : O ⊕ BookAsk P K → ℕ
  | .inl _ => 0
  | .inr (.tail i) | .inr (.keys i) => (r i).keys
  | .inr (.column _) => 1

/-- The pages of a point are those under its keys. -/
def bookChained (d : (i : P) → Fin (r i).keys → K) (τ : K × No → Page) :
    (c : O ⊕ BookAsk P K) → Prog O RO (Two RO (BookAsk.Ans Page r) c)
  | .inl y => call y
  | .inr (.tail i) => pure fun k p => τ (d i k, (r i).number k p)
  | .inr (.keys i) => pure (d i, fun k no => τ (d i k, no))
  | .inr (.column κ) => pure fun no => τ (κ, no)

/-- The pages w, laid out under the keys κ. -/
def bookLay (e : Reach No) (κ : Fin e.keys → K) (w : e.Pages Page) (b : K × No → Page) : K × No → Page := fun y =>
  if h : ∃ x : Σ k, Fin (e.count k), y = (κ x.1, e.number x.1 x.2) then w h.choose.1 h.choose.2 else b y

/-- A point has pages of its own, which are laid out under its keys when these are asked. -/
def bookApart (d : (i : P) → Fin (r i).keys → K) (t : (i : P) → (r i).Pages Page) :
    (c : O ⊕ BookAsk P K) → (K × No → Page) → Prog O RO (Two RO (BookAsk.Ans Page r) c × (K × No → Page))
  | .inl y, b => (·, b) <$> call y
  | .inr (.tail i), b => pure (t i, b)
  | .inr (.keys i), b => pure ((d i, fun k no => bookLay (r i) (d i) (t i) b (d i k, no)), bookLay (r i) (d i) (t i) b)
  | .inr (.column κ), b => pure (fun no => b (κ, no), b)
end Book

/-- A run that touches at most n keys tells the two apart with a chance of at most n² over the number of keys. -/
def HopsBook : Prop := ∀ (O P K No Page α σ : Type) (RO : O → Type) [Fintype P] [Fintype K] [Nonempty K] [Fintype No] [Fintype Page]
  [Nonempty Page] (r : P → Reach No) [Fintype ((i : P) → Fin (r i).keys → K)] [Fintype ((i : P) → (r i).Pages Page)]
  [Fintype (K × No → Page)] (h : (c : O) → σ → PMF (RO c × σ)) (s : σ) (φ : α → ℝ≥0∞), (∀ a, φ a ≤ 1) →
  ∀ (D : Prog (O ⊕ BookAsk P K) (Two RO (BookAsk.Ans Page r)) α) (n : ℕ), D.Spent (bookWeight r) n →
    mean (unif ((i : P) → Fin (r i).keys → K)) (fun d => mean (unif (K × No → Page)) fun τ =>
      mean (lawWith h (D.via (bookChained r d τ)) s) fun a => φ a.1) ≤
    mean (unif ((i : P) → Fin (r i).keys → K)) (fun d => mean (unif (K × No → Page)) fun τ =>
      mean (unif ((i : P) → (r i).Pages Page)) fun t => mean (lawWith h (D.serve (bookApart r d t) τ) s) fun a => φ a.1.1) +
      n * (n / Fintype.card K)

/-! ## The hops -/

/-- Pages under hidden keys are uniform streams. -/
def HopsHidden : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (C : Finset G.Sets) (F : S.short.Fn) (most : ℕ),
  (∀ l, (S.reach l).keys ≤ most) → ∀ (α : Type) (D : HopsRun S α) (T R : ℕ), D.Calls HopsCore.hashes T → D.Calls HopsCore.reads R →
    statDist (hopsShortWorld C F D) (hopsAboveWorld C F D) ≤ (((1 + Y.first.keys) * T + most * R : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg

/-- The pages of a first coin come from the plain hash. -/
def HopsPages : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (C : Finset G.Sets) (F : S.short.Fn) (most : ℕ),
  (∀ l, (S.reach l).keys ≤ most) → ∀ (α : Type) (D : HopsRun S α) (T R : ℕ), D.Calls HopsCore.hashes T → D.Calls HopsCore.reads R →
    statDist (hopsAboveWorld C F D) (hopsBelowWorld C F true (fun _ => False) D) ≤
      (((1 + Y.first.keys) * T + most * R : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg

/-- Known seeds are read from the pages as they stood when keys were named. -/
def HopsKnown : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (C : Finset G.Sets) (F : S.short.Fn) (most : ℕ),
  (∀ l, (S.reach l).keys ≤ most) → ∀ (α : Type) (D : HopsRun S α) (T : ℕ), D.Calls HopsCore.hashes T → HopsRunNamed D ∅ →
    statDist (hopsBelowWorld C F true (fun _ => False) D) (hopsBelowWorld C F false (fun _ => False) D) ≤
      (((Y.first.keys + most * Fintype.card G.Sets) * T : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg

/-- The code sees the tuples. -/
def HopsTuples : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (C : Finset G.Sets) (F : S.short.Fn)
  (short : Finset G.Tail) (η : ℝ), (#short : ℝ) ≤ η * Fintype.card G.Tail →
  ∀ (α : Type) (D : HopsRun S α) (T : ℕ), D.Calls HopsCore.hashes T → HopsRunBlind short D →
    statDist (hopsBelowWorld C F false (fun _ => False) D) (hopsBelowWorld C F false (fun _ => True) D) ≤ T * η

/-- The two ends of the step are worlds of one run, and the run has the properties that the hops ask for. -/
def HopsEnds : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (σ : Type) (k : HopsCode S σ) (fx : σ → σ) (st : Staging G σ) (Inv : Set G.Dg → σ → Prop) (short : Finset G.Tail),
  HopsFit short k fx st Inv → ∀ s₀, Inv ∅ s₀ → ∀ (α : Type) (A : S.Holder α),
    let D := hopsOuter X I k fx st s₀ A
    hopsHighWorld X I C F k fx st s₀ A = hopsAboveWorld C F D ∧
    hopsLowWorld X I C F k fx st s₀ A = hopsBelowWorld C F false (fun _ => True) D ∧ HopsRunBlind short D ∧ HopsRunNamed D ∅ ∧
    ∀ (N : Counts) (p m : ℕ), Keeps A N p m → D.Calls HopsCore.hashes (N.hashes + p + N.steps + m) ∧
      D.Calls HopsCore.hashes (Counts.calls { N with hashes := N.hashes + p } G) ∧
      D.Calls HopsCore.reads (3 * Fintype.card G.Sets * m)

end SeedEngine.Specified.Proof
