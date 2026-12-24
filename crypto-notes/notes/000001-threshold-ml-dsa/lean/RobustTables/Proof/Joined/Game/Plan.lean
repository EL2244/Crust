import RobustTables.Proof.Joined.Game.Defs

/-! # Joined accounts beside the run: the steps of the proof -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-! ## From the claim to code over all oracles -/
/-- Logged signatures stand, the streams of the run are drawn first, and masks and veils go out. -/
def Real : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ν : Laws)
  (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α), J.Ok C →
  (J.Y.Γ.beside p.N True (J.oracles C ν.1 ν.2)).law (tested U Q key A test) True ≤
    mean (wordStreams (J.R.words C)) fun w₁ => mean (tallyStreams (J.R.tallying C)) fun w₂ => drawn ν (realRun U (w₁, w₂) Q key A test) True
/-- One table for all oracles, in place of nested ones. -/
def Feigned : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ν : Laws)
  (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α),
  ((wordStreams (J.R.words C)).bind fun w₁ => (tallyStreams (J.R.tallying C)).bind fun w₂ => drawn ν (Prod.fst <$> simRun U (w₁, w₂) Q key A test)) =
    lazy ν.1 (do let r ← closed ν.2 (Course.shownRan U Q key (unsworn U A)); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2.1)) fun _ => none
/-- The pair keys may be drawn first. -/
def Early : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (ν : Laws) (α : Type) (D : J.Code C α),
  drawn ν D = (unif (PairKeys X)).bind fun t => drawn ν (D.via (plant t))
/-- From linked functions to random oracles. -/
def Tables : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (ν : Laws) (α β : Type) (D : J.Code C α)
  (D' : J.Code C β) (φ : α → ℝ≥0∞) (φ' : PairKeys X → β → ℝ≥0∞), (∀ g g', Linked g g' → mean (fixed g D) φ ≤ mean (fixed g' D') (φ' (keysIn g'))) →
  mean (drawn ν D) φ ≤ mean (unif (PairKeys X)) fun t => mean (drawn ν (D'.via (plant t))) (φ' t)
/-- Digests rarely collide. -/
def Clashes : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ)
  (ν : Laws) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), A.Calls h h' m →
  mean (drawn ν (simRun U w Q key A test)) (fun r => ind (Clash digestOf r.2)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Dg ∧
  mean (drawn ν (simRun U w Q key A test)) (fun r => ind (Clash summaryOf r.2)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Sm
/-- A call rarely holds the key of an honest pair. -/
def Guesses : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ)
  (ν : Laws) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), A.Calls h h' m →
  (mean (unif (PairKeys X)) fun t => mean (drawn ν ((simRun U w Q key A test).via (plant t))) fun r => ind (Guess t r.2)) ≤ h' / Fintype.card X.R.K
/-- The calls of the simulator, and the signatures that a forger asks for. -/
def Counts : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q h h' m : ℕ)
  (α : Type) (A : J.Player C α), A.Calls h h' m → (unsworn U A).Calls h (h' + m) ((J.Y.most + 2) * m) ∧
    ∀ key test j k, Law.Calls Sum.isRight (Scheme.forger (tested U Q key A test) j k) m

/-! ## Calls of the game below -/
/-- A call that stays reads pads in one way, and no ideal signature. -/
def Blind : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ)
  (key : Key) (g g' : Fns J C) (x : X.Move ⊕ J.R.Turn C) (s : J.Inside C), Linked g g' → (∀ y, x = .inl y → ¬ Ledger.Gone y) →
  fixed g (inside U w.1 w.2 Q key (.inr x) (wiped s)) = (fixed (mid g') (below U w Q key (.inr x) s)).map fun r => (r.1, wiped r.2)
/-- A move of the holders keeps the invariant and the wires of named sources, if it names residues and the slots of the layout. -/
def KeepsCore : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ)
  (ε : ℝ) (key : Key) (a : All X), X.Fine C U.1 ε → Kept U w key a (first J C) (fun _ _ => none) ∧
  ∀ (x : X.Move) (s : J.Inside C) (K : Records J) (broken : Prop), Kept U w key a s K →
    (∀ y m n, x = .name y m n → Residues m ∧ ∀ i, y = some (.attempt i) → m.slot = J.R.slotOf i) → ∀ r ∈ (fixed a (Firm.move C U.1 Q key x s.1.1)).support,
      Kept U w key a ((r.2, s.1.2.1, broken), s.2) K ∧ Stays w key a s ((r.2, s.1.2.1, broken), s.2)
/-- The same for a move that is passed on, which the simulator follows. -/
def KeepsMove : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ)
  (ε : ℝ) (key : Key) (a : Under J C) (x : X.Move) (s : J.Inside C) (K : Records J), X.Fine C U.1 ε → Kept U w key a.low s K →
  (∀ y m n, x = .name y m n → Residues m ∧ ∀ i, y = some (.attempt i) → m.slot = J.R.slotOf i) →
  ∀ r ∈ (fixed a (below U w Q key (.inr (.inl x)) s)).support,
    Kept U w key a.low r.2 K ∧ Stays w key a.low s r.2 ∧ ∀ u, Tracks u s → Tracks (followed u (.inl x) r.1) r.2
/-- The same for a step of a run, with the records after it. A start is answered only on a batch whose values stand. -/
def KeepsTurn : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ)
  (ε : ℝ) (key : Key) (a : Under J C) (s : J.Inside C) (K : Records J), X.Fine C U.1 ε → Kept U w key a.low s K →
  (∀ x : J.R.Turn C, ∀ r ∈ (fixed a (below U w Q key (.inr (.inr x)) s)).support,
    Kept U w key a.low r.2 (recordOf a.links K x r.1) ∧ Stays w key a.low s r.2 ∧ ∀ u, Tracks u s → Tracks (followed u (.inr x) r.1) r.2) ∧
  ∀ j b y, ∀ r ∈ (fixed a (below U w Q key (.inr (.inr (.start j b y))) s)).support, r.1 ≠ none → r.2.1.2.1.offers b ≠ none

/-! ## Points -/
/-- Each wire has degree `f`, and the points of a corrupt holder read no secret, hidden mask or hidden stream. -/
def Wires : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ),
  X.Fine C U.1 ε → J.Ok C → (∀ (W : J.World C) c y, Lies (J.Y.points c) Set.univ p.f fun l => hand U W l c y) ∧
  ∀ (w : Hid J C) key a t s u src runs side, Tracks u s → ∀ l ∈ C, hand U (worldOf w key a t s src runs side) l = hand U (falseOf C a t u.1 src runs side) l
/-- Hands and answers have degree `f`, and their points on `C` read no hidden stream and no secret. -/
def Fits : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ) (k : J.Streams C),
  X.Fine C U.1 ε → J.Ok C →
  (∀ (W : J.World C) j st S c, Fit (J.Y.points c) ((J.accounting C).forms c) Set.univ p.f fun l => withKnown k j st S l (hand U W l) c) ∧
  (∀ (z : J.Summary C) (W : J.World C) sm v, Checks.Straight (G := (J.accounting C).toChecks) (flat C z.claim) →
    (∀ c, Lies (J.Y.points c) Set.univ p.f fun l => z.points U k W sm v l c) ∧ ∀ l ∈ C, z.points U k W sm v l = z.points U k W sm 0 l) ∧
  (∀ (z : J.Summary C) (w : Hid J C) key a t s u side sm, Tracks u s → ∀ l ∈ C,
    z.points U k (worldOf w key a t s z.sources z.runs side) sm 0 l = z.points U k (falseOf C a t u.1 z.sources z.runs side) sm 0 l) ∧
  ∀ j src runs st S t (W : J.World C) sm, ∃ y : p.Party → (J.accounting C).veils.Vals,
    (∀ c, (J.Y.points c).Shares ((J.Y.points c).x j) Set.univ p.f (y · c) 0) ∧ ∀ v l c,
      Summary.points U (⟨j, src, runs, st, S, t, fun _ => [], fun _ => (0, 0)⟩ : J.Summary C) k W sm v l c =
        Groups.delta (G := (J.accounting C).toChecks) S t c (Accounting.masked v j st (flat C S) l (withKnown k j st S l (hand U W l)) c) + y l c
/-- A statement on values that a party has sent reads named sources and runs, and is zero on the true points of the party. -/
def Truth : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (ε : ℝ)
  (key : Key) (a : All X) (t : PairKeys X) (s : J.Inside C) (K : Records J) (j : p.Party) (c : J.Matter) (S : J.Statement), X.Fine C U.1 ε → J.Ok C →
  Kept U w key a s K → s.1.2.1.known ≠ none → statedOf a s K j c = some S → Named s (sourcesOf c).1 (sourcesOf c).2 ∧ ∀ side (h : (J.accounting C).Hand),
    (∀ r, (h r).1 = hand U (worldOf w key a t s (sourcesOf c).1 (sourcesOf c).2 side) j r) →
      Checks.Sound (G := (J.accounting C).toChecks) (flat C S) h (Groups.part (G := (J.accounting C).toChecks) S [] h)

/-! ## Calls -/
/-- A claim on calls in all settings. -/
def Each (P : ∀ {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}, Bytes ⊕ J.Deed C → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (ε : ℝ) (key : Key)
    (g g' : Fns J C) (x : Bytes ⊕ J.Deed C), X.Fine C U.1 ε → J.Ok C → Linked g g' → P x → Matches U w Q key g g' x
def OnMove : Prop := Each fun x => (∃ z, x = .inl z) ∨ ∃ y, x = .inr (.move y)
def OnSmall : Prop := Each fun x => (∃ z, x = .inr (.ask z)) ∨ x = .inr .pairs ∨ x = .inr .keys ∨ (∃ j, x = .inr (.secret j)) ∨ ∃ a k, x = .inr (.fix a k)
def OnProve : Prop := Each fun x => ∃ j c, x = .inr (.prove j c)
def OnAnswer : Prop := Each fun x => ∃ l s σ, x = .inr (.answer l s σ)
def OnSign : Prop := Each fun x => ∃ j l d mine ψ, x = .inr (.sign j l d mine ψ)
def OnPoint : Prop := Each fun x => ∃ g j l d ψ ψ' σ σ', x = .inr (.point g j l d ψ ψ' σ σ')

/-! ## The join -/
variable (J) in
/-- Guesses and collisions. -/
def slack (h' m : ℕ) : ℝ≥0∞ := h' / Fintype.card X.R.K + ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Dg + ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Sm
/-- The step beside logged signatures. -/
def Logs : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → A.Calls h h' m →
  (J.Y.Γ.beside p.N True (J.oracles C η ν)).law (tested U Q key A test) True ≤
    lazy η (do let r ← closed ν (Course.shownRan U Q key (unsworn U A)); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2.1)) (fun _ => none) True + slack J h' m

end RobustTables.Knitting
