import SeedEngine.Specified.Statement.Layer
import SeedEngine.Specified.Proof.ClockTools
/-! Code in query form, its world over the calls of the specification, its plain world behind the layer, and the step between them. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β σ : Type}

variable (G) in
/-- Calls of the hash, and reads of the whole stream under a label of the engine. -/
abbrev HopsQuery := G.Hash ⊕ G.Use
variable (S) in
/-- The answers. -/
abbrev HopsAns : HopsQuery G → Type := Two (Hash.Ans G) S.long.Raw
variable (S) in
/-- Programs that make these calls. -/
abbrev HopsProg := Prog (HopsQuery G) (HopsAns S)
variable (S) in
/-- Code in query form, with states of the type σ. -/
abbrev HopsCode (σ : Type) := (c : G.Call) → σ → HopsProg S (Call.Ans G c × σ)

/-! ## Properties of code -/

/-- The answer with zeros in the place of the tuple, unless its stream meets keep. -/
def hopsDrop (keep : G.Tail → Prop) : (z : G.Hash) → Hash.Ans G z → Hash.Ans G z
  | .chain .., a => if keep a.2.2 then a else (a.1, 0, a.2.2)
  | .coin .., a => if keep a.2 then a else (0, a.2)
  | .name _, a => a
  | .link .., a => a

/-- The program does not read the tuple of an answer whose stream lies outside short. -/
def HopsBlind (short : Finset G.Tail) : HopsProg S α → Prop
  | .ret _ => True
  | .draw _ f => ∀ b, HopsBlind short (f b)
  | .ask (.inl z) f => ∀ a, f (hopsDrop (· ∈ short) z a) = f a ∧ HopsBlind short (f a)
  | .ask (.inr _) f => ∀ a, HopsBlind short (f a)

/-- The names so far, with the answer to a call for a name. -/
def hopsAdd (D : Set G.Dg) : (z : G.Hash) → Hash.Ans G z → Set G.Dg
  | .name _, a => insert a D
  | _, _ => D

/-- On each path a seed is read only under a name in D or under one that a call for names has given since, and the result meets P
with the names so far. -/
def HopsNamed : HopsProg S α → Set G.Dg → (α → Set G.Dg → Prop) → Prop
  | .ret a, D, P => P a D
  | .draw _ f, D, P => ∀ b, HopsNamed (f b) D P
  | .ask (.inl z) f, D, P => ∀ a, HopsNamed (f a) (hopsAdd D z a) P
  | .ask (.inr u) f, D, P => (∀ n U, u = .seed n U → n ∈ D) ∧ ∀ a, HopsNamed (f a) D P

/-- The calls of the hash other than those for links. -/
def hopsTails : HopsQuery G → Bool
  | .inl (.link ..) => false
  | .inl _ => true
  | .inr _ => false

/-- The reads of seeds. -/
def hopsSeeds : HopsQuery G → Bool
  | .inr (.seed ..) => true
  | _ => false

variable (G) in
/-- The stage of each run in a state. -/
abbrev Staging (σ : Type) := σ → G.H → ℕ → Option (Stage G)

/-- What the step asks of the code k, of the map fx that marks known streams as named, of the stages st of runs, and of an invariant Inv on
the names so far and the state. -/
structure HopsFit (short : Finset G.Tail) (k : HopsCode S σ) (fx : σ → σ) (st : Staging G σ) (Inv : Set G.Dg → σ → Prop) : Prop where
  hash : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)
  tails : ∀ c s, (k c s).Calls hopsTails (2 * c.active.toNat)
  seeds : ∀ c s, (k c s).Calls hopsSeeds (3 * Fintype.card G.Sets * c.reads.toNat)
  mono : ∀ D D' s, D ⊆ D' → Inv D s → Inv D' s
  fix : ∀ D s, Inv D s → Inv D (fx s)
  blind : ∀ D s c, (∀ z, c ≠ .hash z) → Inv D s → HopsBlind short (k c s)
  named : ∀ D s c, Inv D s → HopsNamed (k c s) D fun r D' => Inv D' r.2
  stage : ∀ D s i n t, Inv D s → st s i n = some t → t.rid ∈ D

variable (S) in
/-- The calls of an environment that names streams and asks what time shows. -/
abbrev ClockCall := KCall S.long ⊕ G.H × ℕ × G.Use
variable (S) in
/-- The answers. -/
abbrev ClockAns : ClockCall S → Type := Two (KCall.Ans S.long) fun _ => Option S.Shown
variable (S) in
/-- Such environments. -/
abbrev ClockHolder := Prog (ClockCall S) (ClockAns S)

/-! ## The two worlds -/
section Worlds
variable (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn) (k : HopsCode S σ) (fx : σ → σ)
  (st : Staging G σ)

/-- Pages stand in τ, and all other calls go on. -/
def hopsPaged (τ : Y.Book) : (z : Y.Raw) → Y.Code (Y.Ans z)
  | .inr (.page κ p) => pure (τ (κ, p))
  | z => call (R := Y.Ans) z

/-- The calls of the code as the specification makes them. Before keys are named a read gives a fixed value. -/
def hopsUp (τ : Y.Book) (g : S.long.Streams) (o : Option S.short.Named) : (q : HopsQuery G) → Y.Code (HopsAns S q)
  | .inl z => (Y.expand z).via (hopsPaged τ)
  | .inr u => pure (o.elim (Classical.arbitrary (S.long.Raw u)) fun n => given C F τ g n (.inl u))

/-- The code behind the layer for strings, on the calls of the specification. -/
def hopsHigh (τ : Y.Book) (g : S.long.Streams) (c : S.Act) (s : G.Desk × σ × Option S.short.Named) :
    Y.Code (c.Ans × G.Desk × σ × Option S.short.Named) :=
  let go (c : G.Call) : Y.Code (Call.Ans G c × G.Desk × σ × Option S.short.Named) :=
    (fun r => (r.1.1, r.1.2, r.2, s.2.2)) <$> ((intake X I c s.1).serve k s.2.1).via (hopsUp C F τ g s.2.2)
  match c with
  | .run (.fix _) => pure ((), s)
  | .run (.draw _) => pure (none, s)
  | .run c => go c
  | .draw i _ => go (.draw i)
  | .fix n => pure ((), s.1, fx s.2.1, some (s.2.2.getD n))
  | .read a x => pure (given C F τ g (s.2.2.getD (Classical.arbitrary _)) (.inr (a, x)), s)
  | .hash z => (·, s) <$> hopsPaged τ z
  | .clock i n u => (·, s) <$> clocked S (st s.2.1 i n) i u (hopsUp C F τ g s.2.2 (.inr u))

/-- The world of the code over the calls of the specification, with all pages and the streams of hidden keys drawn at the start. -/
def hopsHighWorld (s₀ : σ) (A : S.Holder α) : PMF α := (unif Y.Book).bind fun τ => (unif S.long.Streams).bind fun g =>
  Y.oracle.law (Prod.fst <$> A.serve (hopsHigh X I C F k fx st τ g) (⟨0, fun _ _ => none⟩, s₀, none))

/-- The calls of the code in the plain world. -/
def hopsDown (g : S.long.Streams) (o : Option S.long.Named) : (q : HopsQuery G) → Prog G.Hash (Hash.Ans G) (HopsAns S q)
  | .inl z => call z
  | .inr u => pure (o.elim (Classical.arbitrary (S.long.Raw u)) fun n =>
      if u.key ∈ hiddenKeys C then g (.inl u) else n.at (Classical.arbitrary _) (.inl u))

/-- The code on the calls of an environment that names streams. -/
def hopsLow (g : S.long.Streams) : (c : KCall S.long) → σ × Option S.long.Named →
    Prog G.Hash (Hash.Ans G) (KCall.Ans S.long c × σ × Option S.long.Named)
  | .run (.fix _), s => pure ((), s)
  | .run c, s => (fun o => (o.1, o.2, s.2)) <$> (k c s.1).via (hopsDown C g s.2)
  | .fix n, s => pure ((), fx s.1, some (s.2.getD n))
  | .read a x, s => pure (if a ∈ hiddenKeys C then some (g (.inr (a, x))) else none, s)

/-- The same, with the call for time. -/
def hopsTimed (g : S.long.Streams) : (c : ClockCall S) → σ × Option S.long.Named →
    Prog G.Hash (Hash.Ans G) (ClockAns S c × σ × Option S.long.Named)
  | .inl c, s => hopsLow C k fx g c s
  | .inr (i, n, u), s => (·, s) <$> clocked S (st s.1 i n) i u (hopsDown C g s.2 (.inr u))

/-- The plain world of the code. -/
def hopsPlain (s₀ : σ) (B : ClockHolder S α) : PMF α := (unif S.long.Streams).bind fun g =>
  G.oracle.law (Prod.fst <$> B.serve (hopsTimed C k fx st g) (s₀, none))

/-- The part of the layer that makes pages and salts, names streams and completes strings. It hands the call for time on. -/
def hopsLayer (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (c : S.Act) (s : G.Desk × Shelf Y × Option S.short.Named) :
    ClockHolder S (c.Ans × G.Desk × Shelf Y × Option S.short.Named) :=
  let run (c : G.Call) : ClockHolder S (Call.Ans G c) := call (R := ClockAns S) (.inl (.run c))
  let hash {β : Type} (p : Y.Code β) : ClockHolder S (β × G.Desk × Shelf Y × Option S.short.Named) :=
    (fun r => (r.1, s.1, r.2, s.2.2)) <$> (p.serve (shelve d) s.2.1).via fun z => run (.hash z)
  let step (c : G.Call) := (fun r => (r.1, r.2, s.2)) <$> (intake X I c s.1).via run
  match c with
  | .run (.fix _) => pure ((), s)
  | .run (.draw _) => pure (none, s)
  | .run (.hash z) => hash (Y.expand z)
  | .run c => step c
  | .draw i _ => step (.draw i)
  | .fix k => (fun _ => ((), s.1, s.2.1, some (s.2.2.getD k))) <$>
      call (R := ClockAns S) (.inl (.fix fun _ => .inr fun l => S.lengthened s.2.1.1 l (k.at F l)))
  | .read a x =>
    if a ∈ hiddenKeys C then (fun v : Option (S.long.Out x) => (v.getD (S.long.out' x).some, s)) <$>
      call (R := ClockAns S) (.inl (.read a x))
    else pure (S.lengthened s.2.1.1 (.inr (a, x)) ((s.2.2.getD (Classical.arbitrary _)).at F (.inr (a, x))), s)
  | .hash z => hash (call z)
  | .clock i n u => (·, s) <$> call (R := ClockAns S) (.inr (i, n, u))

/-- The environment behind this part. -/
def hopsLayered (ω : Lots Y) (A : S.Holder α) : ClockHolder S α :=
  Prod.fst <$> A.serve (hopsLayer X I C F ω.1) (⟨0, fun _ _ => none⟩, (ω.2, fun _ => none), none)

/-- The plain world behind it. -/
def hopsLowWorld (s₀ : σ) (A : S.Holder α) : PMF α := (unif (Lots Y)).bind fun ω => hopsPlain C k fx st s₀ (hopsLayered X I C F ω A)
end Worlds

variable (Y) in
/-- A bound on the keys of pages that a run touches. -/
def hopsKeys (most : ℕ) (N : Counts) (p m : ℕ) : ℕ :=
  (1 + Y.first.keys + 3 * most * Fintype.card G.Sets) * (N.hashes + p + N.steps + m)

variable (Y) in
/-- The price of the step: streams that run out, and twice the chance that keys of pages meet. -/
def hopsCost (z : Sizes) (N : Counts) (p m : ℕ) : ℝ :=
  Counts.calls { N with hashes := N.hashes + p } G * z.η + 2 * (hopsKeys Y z.most N p m : ℝ) ^ 2 / Fintype.card G.Dg

theorem hopsCost_add (z : Sizes) (N : Counts) (p m : ℕ) :
    hopsCost Y z N (p + N.steps) m + (hopsKeys Y z.most N (p + N.steps) m : ℝ) ^ 2 / Fintype.card G.Dg = layerCost Y z N p m := by
  simp only [hopsCost, layerCost, hopsKeys, Counts.calls]
  push_cast
  ring

theorem hopsCost_le (z : Sizes) (N : Counts) (p m : ℕ) : hopsCost Y z N (p + N.steps) m ≤ layerCost Y z N p m := by
  rw [← hopsCost_add]
  exact le_add_of_nonneg_right (by positivity)

/-- **The step.** The world of fit code over the calls of the specification lies near its plain world behind the layer. -/
def HopsStep : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (σ : Type) (k : HopsCode S σ) (fx : σ → σ) (st : Staging G σ) (Inv : Set G.Dg → σ → Prop) (short : Finset G.Tail)
  (z : Sizes), HopsFit short k fx st Inv → (#short : ℝ) ≤ z.η * Fintype.card G.Tail → (∀ l, (S.reach l).keys ≤ z.most) →
  ∀ s₀, Inv ∅ s₀ → ∀ (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (hopsHighWorld X I C F k fx st s₀ A) (hopsLowWorld X I C F k fx st s₀ A) ≤ hopsCost Y z N p m

theorem keeps_more {A : S.Holder α} {N : Counts} {p m : ℕ} (h : Keeps A N p m) (n : ℕ) : Keeps A N (p + n) m :=
  ⟨h.1, h.2.1.mono (Nat.le_add_right ..), h.2.2⟩

/-! ## Tools for the properties -/

theorem subset_hopsAdd (D : Set G.Dg) (z : G.Hash) (a : Hash.Ans G z) : D ⊆ hopsAdd D z a := by
  cases z <;> first | exact Set.subset_insert _ _ | exact Set.Subset.rfl

namespace HopsBlind
variable {short : Finset G.Tail}

theorem pure (a : α) : HopsBlind short (Pure.pure a : HopsProg S α) := trivial

/-- The steps after a program need the property on its possible results only. -/
theorem bind' {P : α → Prop} {p : HopsProg S α} {f : α → HopsProg S β} (h : HopsBlind short p) (l : Common.Leaves P p)
    (hf : ∀ a, P a → HopsBlind short (f a)) : HopsBlind short (p >>= f) := by
  induction p with
  | ret a => exact hf a l
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih =>
    cases x with
    | inl z => exact fun a => ⟨congrArg (·.bind f) (h a).1, ih a (h a).2 (l a)⟩
    | inr u => exact fun a => ih a (h a) (l a)

theorem bind {p : HopsProg S α} {f : α → HopsProg S β} (h : HopsBlind short p) (hf : ∀ a, HopsBlind short (f a)) :
    HopsBlind short (p >>= f) := h.bind' (Keyed.Proof.Ends.triv p) fun a _ => hf a

theorem map {p : HopsProg S α} (h : HopsBlind short p) (f : α → β) : HopsBlind short (f <$> p) := h.bind fun _ => trivial

/-- A program that calls the hash for names and links only. -/
theorem of_calls {p : HopsProg S α}
    (h : p.Calls (fun | .inl (.chain ..) | .inl (.coin ..) => true | _ => false) 0) : HopsBlind short p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with (x | ⟨r, g, e⟩ | ⟨rid, b, o⟩ | ⟨g, j, i, t, b⟩) | u
    · exact fun a => ⟨rfl, ih a (h.2 a)⟩
    · exact absurd h.1 (by simp)
    · exact absurd h.1 (by simp)
    · exact fun a => ⟨rfl, ih a (h.2 a)⟩
    · exact fun a => ih a (h.2 a)
end HopsBlind

namespace HopsNamed
variable {p : HopsProg S α} {D : Set G.Dg} {P P' : α → Set G.Dg → Prop}

theorem pure {a : α} (h : P a D) : HopsNamed (Pure.pure a : HopsProg S α) D P := h

/-- The condition on results may use that the names only grow. -/
theorem mono (h : HopsNamed p D P) (i : ∀ a D', D ⊆ D' → P a D' → P' a D') : HopsNamed p D P' := by
  induction p generalizing D with
  | ret a => exact i _ _ Set.Subset.rfl h
  | draw d k ih => exact fun b => ih b (h b) i
  | ask x k ih =>
    cases x with
    | inl z => exact fun a => ih a (h a) fun b D' e => i b D' ((subset_hopsAdd D z a).trans e)
    | inr u => exact ⟨h.1, fun a => ih a (h.2 a) i⟩

theorem bind {f : α → HopsProg S β} {P' : β → Set G.Dg → Prop} (h : HopsNamed p D P)
    (hf : ∀ a D', D ⊆ D' → P a D' → HopsNamed (f a) D' P') : HopsNamed (p >>= f) D P' := by
  induction p generalizing D with
  | ret a => exact hf _ _ Set.Subset.rfl h
  | draw d k ih => exact fun b => ih b (h b) hf
  | ask x k ih =>
    cases x with
    | inl z => exact fun a => ih a (h a) fun b D' e => hf b D' ((subset_hopsAdd D z a).trans e)
    | inr u => exact ⟨h.1, fun a => ih a (h.2 a) hf⟩

theorem map {f : α → β} {P' : β → Set G.Dg → Prop} (h : HopsNamed p D P) (hf : ∀ a D', D ⊆ D' → P a D' → P' (f a) D') :
    HopsNamed (f <$> p) D P' := h.bind hf

/-- A program that reads no seed. -/
theorem of_leaves {E : α → Prop} (h : p.Calls hopsSeeds 0) (l : Common.Leaves E p) (D : Set G.Dg) :
    HopsNamed p D fun a D' => E a ∧ D ⊆ D' := by
  induction p generalizing D with
  | ret a => exact ⟨l, Set.Subset.rfl⟩
  | draw d k ih => exact fun b => ih b (h b) (l b) D
  | ask x k ih =>
    have h₂ (a) : (k a).Calls hopsSeeds 0 := by simpa using h.2 a
    cases x with
    | inl z => exact fun a => (ih a (h₂ a) (l a) _).mono fun _ _ _ e => ⟨e.1, (subset_hopsAdd D z a).trans e.2⟩
    | inr u =>
      refine ⟨fun n U e => ?_, fun a => ih a (h₂ a) (l a) D⟩
      subst e
      exact absurd h.1 (by simp [hopsSeeds])

theorem leaves (h : HopsNamed p D P) : Common.Leaves (fun a => ∃ D', D ⊆ D' ∧ P a D') p := by
  induction p generalizing D with
  | ret a => exact ⟨D, Set.Subset.rfl, h⟩
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | inl z => exact fun a => Keyed.Proof.Ends.mono (ih a (h a)) fun _ ⟨D', e, t⟩ => ⟨D', (subset_hopsAdd D z a).trans e, t⟩
    | inr u => exact fun a => ih a (h.2 a)
end HopsNamed

end SeedEngine.Specified.Proof
