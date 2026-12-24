import RobustTables.Proof.Sworn.Defs

/-! # Accounts, signatures and pair keys: the steps of the proof -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-! ## From the claim to code over all oracles -/
/-- Logged signatures stand, and masks and veils go out. -/
def Real : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ν : Laws) (key : Key)
  (α : Type) (A : Y.Player C α) (test : X.Look α), Y.Ok C →
  (Y.Γ.beside p.N True (Y.oraclesBy C ν.1 ν.2)).law (tested C' Q key A test) True ≤ drawn ν (realRun C' Q key A test) True
/-- One table for all oracles, in place of nested ones. -/
def Feigned : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ν : Laws) (key : Key)
  (α : Type) (A : Y.Player C α) (test : X.Look α), drawn ν (Prod.fst <$> simRun C' Q key A test) =
    lazy ν.1 (closed ν.2 (do let r ← played C C' Q key (unsworn C' A); test r.1 r.2.1 r.2.2.1.toCore r.2.2.2)) fun _ => none
/-- The pair keys may be drawn first. -/
def Early : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C : Finset p.Party) (ν : Laws) (α : Type) (D : Y.Code C α),
  drawn ν D = (unif (PairKeys X)).bind fun t => drawn ν (D.via (plant t))
/-- From linked functions to random oracles. -/
def Tables : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C : Finset p.Party) (ν : Laws) (α β : Type) (D : Y.Code C α) (D' : Y.Code C β)
  (φ : α → ℝ≥0∞) (φ' : PairKeys X → β → ℝ≥0∞), (∀ g g', Linked g g' → mean (fixed g D) φ ≤ mean (fixed g' D') (φ' (keysIn g'))) →
  mean (drawn ν D) φ ≤ mean (unif (PairKeys X)) fun t => mean (drawn ν (D'.via (plant t))) (φ' t)
/-- Digests rarely collide. -/
def Clashes : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ν : Laws) (key : Key)
  (α : Type) (A : Y.Player C α) (test : X.Look α) (h h' m : ℕ), A.Calls h h' m →
  mean (drawn ν (simRun C' Q key A test)) (fun r => ind (Clash digestOf r.2)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Y.Dg ∧
  mean (drawn ν (simRun C' Q key A test)) (fun r => ind (Clash summaryOf r.2)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Y.Sm
/-- A call rarely holds the key of an honest pair. -/
def Guesses : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ν : Laws) (key : Key)
  (α : Type) (A : Y.Player C α) (test : X.Look α) (h h' m : ℕ), A.Calls h h' m →
  (mean (unif (PairKeys X)) fun t => mean (drawn ν ((simRun C' Q key A test).via (plant t))) fun r => ind (Guess t r.2)) ≤ h' / Fintype.card X.R.K
/-- The calls of the simulator, and the signatures that a forger asks for. -/
def Counts : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q h h' m : ℕ), Y.Ok C →
  (∀ (α : Type) (A : Y.Player C α), A.Calls h h' m → (unsworn C' A).Calls h (h' + m) ((Y.most + 2) * m) ∧
    ∀ key test j k, Law.Calls Sum.isRight (Scheme.forger (tested C' Q key A test) j k) m) ∧
  ∀ A : KeyShown → Y.Player C (Bytes × Sig), (∀ w, (A w).Calls h h' m) → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (sworn C' Q A) j k) m

/-! ## Moves of the game below -/
/-- Each move keeps the invariant and the wires of named sources. -/
def Keeps : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (a : All X), X.Fine C C' ε →
  Kept C C' key a ({}, {}, {}) ∧ ∀ (x : X.Move) (s : X.State), Kept C C' key a s → (∀ y m n, x = .name y m n → Residues m) →
    ∀ r ∈ (fixed a (move C C' Q key x s)).support, Kept C C' key a r.2 ∧ Stays key a s r.2
/-- The simulator follows each move. -/
def Follows : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (a : All X) (x : X.Move) (s : X.State)
  (u : X.Front × Set Item × Prop), Tracks u s → ∀ r ∈ (fixed a (move C C' Q key x s)).support,
    (∀ y m n, x = .name y m n → Tracks (u.1.note u.2.1 x, u.2) r.2) ∧ ((∀ y m n, x ≠ .name y m n) → Tracks (u.1, seenBy u.2 x r.1) r.2)
/-- A move that stays reads pads in one way, and no ideal signature. -/
def Blind : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g g' : Fns Y C) (x : X.Move) (s : X.State),
  Linked g g' → ¬ Gone x → fixed g (routed (move C C' Q key x (unsign s))) = (fixed (low g') (move C C' Q key x s)).map fun r => (r.1, unsign r.2)

/-! ## Points -/
/-- Hands and answers have degree `f`, and their points on `C` read no hidden stream and no secret. -/
def Fits : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (ε : ℝ) (k : Y.Streams C), X.Fine C C' ε → Y.Ok C →
  (∀ (W : X.World) j st S c, Fit (Y.points c) ((Y.accounting C).forms c) Set.univ p.f fun l => withKnown k j st S l (handOf Y C' W l) c) ∧
  (∀ (z : Y.Summary C) (W : X.World) sm w, Checks.Straight (G := (Y.accounting C).toChecks) z.claim →
    (∀ c, Lies (Y.points c) Set.univ p.f fun l => z.points C' k W sm w l c) ∧ ∀ l ∈ C, z.points C' k W sm w l = z.points C' k W sm 0 l) ∧
  (∀ (z : Y.Summary C) key a t F F' V side sm, F'.names = F.names → F'.points = F.points → ∀ l ∈ C,
    z.points C' k (worldOf key a t F V z.sources side) sm 0 l = z.points C' k (falseOf a t C F' z.sources side) sm 0 l) ∧
  ∀ j src st S t (W : X.World) sm, ∃ y : p.Party → (Y.accounting C).veils.Vals,
    (∀ c, (Y.points c).Shares ((Y.points c).x j) Set.univ p.f (y · c) 0) ∧ ∀ w l c,
      Summary.points C' (⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩ : Y.Summary C) k W sm w l c =
        Checks.delta (G := (Y.accounting C).toChecks) S t c (Accounting.masked w j st S l (withKnown k j st S l (handOf Y C' W l)) c) + y l c
/-- The four statements are valid and of degree two, and have no input. -/
def Shapes : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (ε : ℝ) (a : All X) (F : X.Front) (j : p.Party) (c : X.Fore ⊕ X.Aft),
  X.Fine C C' ε → Y.Ok C → let G := (Y.accounting C).toChecks; let S := statementOf Y a F j c
  Checks.Valid (G := G) S ∧ Checks.Straight (G := G) S ∧ Checks.depth (G := G) S ≤ Y.deep ∧ ∀ r, (S r).inner = [] ∧ (S r).small = 0
/-- The terms of a party up to the view of a dispute, from a world. -/
def termsIn (C' : Finset p.Party) (W : X.World) (A : Mat) (d : X.Dispute) (j : p.Party) : X.Opens := let v := d.view
  gathered j v (term C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ W.values 0 (W.coin v.list.coin, fun i => W.kit (position v i).kit) j)
/-- The row of (D2) in the ring `c`. -/
def RowIn (c : Ring) (part : ∀ {p : Profile} {X : Firm p} (Y : X.Ledger), X.Both → Y.carrier c) : Prop :=
  ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (ε : ℝ) (W : X.World) (j : p.Party) (d : X.Dispute) ω mine ψ A v,
  X.Fine C C' ε → Y.Ok C → (∀ y, Residues (W.named y)) → Regular d.view →
  ((onRow (Y := Y) (fun κ => (W.named (some (.kit κ))).slot) j d ω mine ψ c).rows.map fun r => r.eval (handOf Y C' W j c, v)) =
    [part Y (rowSum d ω j (termsIn C' W A d j) mine ψ (W.masks d))]
def RowKey : Prop := RowIn .key fun _ x => x.1
def RowWide : Prop := RowIn .wide fun _ x => x.2
/-- A statement on values that a party has sent reads named sources, and is zero on the true points of the party. A sketch that it signs is that of the pair. -/
def Truth : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (ε : ℝ) (key : Key) (a : All X) (t : PairKeys X) (s : X.State) (j : p.Party),
  X.Fine C C' ε → Y.Ok C → Kept C C' key a s →
  (∀ c, Told s j c → Named s.1 (sourcesOf c) ∧ ∀ side (h : (Y.accounting C).Hand) e,
    (∀ r, (h r).1 = handOf Y C' (worldOf key a t s.1 s.2.2 (sourcesOf c) side) j r) → Checks.Sound (G := (Y.accounting C).toChecks) (statementOf Y a s.1 j c) h e) ∧
  ∀ d mine ψ l, Told s j (.inr (.row d mine ψ)) → (∃ y ∈ s.2.1.answered j d.view.list.coin, l ∈ y.1.view.list.signers.erase j) →
    ψ l = After.sketchOf C (wiresOf a) (latesOf a) d s(j, l)

/-! ## Calls -/
/-- A claim on calls in all settings. -/
def Each (P : ∀ {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}, Bytes ⊕ Y.Deed C → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g g' : Fns Y C) (x : Bytes ⊕ Y.Deed C),
    X.Fine C C' ε → Y.Ok C → Linked g g' → P x → Matches C' Q key g g' x
def OnMove : Prop := Each fun x => (∃ z, x = .inl z) ∨ ∃ y, x = .inr (.move y)
def OnSmall : Prop := Each fun x => (∃ z, x = .inr (.ask z)) ∨ x = .inr .pairs ∨ x = .inr .keys ∨ (∃ j, x = .inr (.secret j)) ∨ ∃ a k, x = .inr (.fix a k)
def OnProve : Prop := Each fun x => ∃ j c, x = .inr (.prove j c)
def OnAnswer : Prop := Each fun x => ∃ l s σ, x = .inr (.answer l s σ)
def OnSign : Prop := Each fun x => ∃ j l d mine ψ, x = .inr (.sign j l d mine ψ)
def OnPoint : Prop := Each fun x => ∃ g j l d ψ ψ' σ σ', x = .inr (.point g j l d ψ ψ' σ σ')

end RobustTables.Sworn
