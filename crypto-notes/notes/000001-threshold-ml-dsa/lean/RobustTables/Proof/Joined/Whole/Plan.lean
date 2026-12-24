import RobustTables.Proof.Joined.Whole.Kept
import RobustTables.Proof.Sworn.Join

/-! # All tools on messages: the steps of the proof -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]

/-- A claim for all settings, keys and streams that meet the premises. -/
def Each (S : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
    [Fintype F.R.Slot] [Fintype F.R.R₁], Setup E J → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Knit)
    [Fintype F.R.Slot] [Fintype F.R.R₁] (Z : Setup E J) (ε : ℝ), Good Z ε → S Z

/-! ## From the claim to code over all oracles -/
/-- Logged signatures stand, the key and all streams are drawn first, and masks and veils go out. -/
def Real : Prop := Always fun {p _ _ _ _} E J _ _ X code N many _ => ∀ ν (A : KeyShown → Player E J (Bytes × Sig)),
  (J.Y.Γ.beside p.N True (oracles E J ν)).law (whole X N many code A) True ≤ overAll X N many code fun v Z e => drawn ν (realRun Z e (A v)) True
/-- One table for all oracles, in place of nested ones. -/
def Feigned : Prop := Always fun {_ F _ C C'} E J _ _ X code N many _ => ∀ ν (A : KeyShown → Player E J (Bytes × Sig)),
  (overAll X N many code fun v Z e => mean (drawn ν (simRun Z e (A v))) fun r => ind r.1) =
    withPeeks E X.profile (Chain.play X N code ν false ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩
      fun v => unsworn X many (A v)) True
/-- The pair keys may be drawn first. -/
def Early : Prop := Each fun {_ _ Y _ _ E J _ _} _ => ∀ ν (α : Type) (D : Code E J α), drawn ν D = (unif (PairKeys Y.firm)).bind fun t => drawn ν (D.via (plant t))
/-- From linked functions to random oracles. -/
def Tables : Prop := Each fun {_ _ Y _ _ E J _ _} _ => ∀ ν (α β : Type) (D : Code E J α) (D' : Code E J β) (φ : α → ℝ≥0∞) (φ' : PairKeys Y.firm → β → ℝ≥0∞),
  (∀ g g', Linked g g' → mean (fixed g D) φ ≤ mean (fixed g' D') (φ' (keysIn g'))) →
  mean (drawn ν D) φ ≤ mean (unif (PairKeys Y.firm)) fun t => mean (drawn ν (D'.via (plant t))) (φ' t)
/-- Digests rarely collide. -/
def Clashes : Prop := Each fun {_ _ _ _ _ E J _ _} Z => ∀ ν e (A : Player E J (Bytes × Sig)) (h h' h'' m b a g : ℕ), A.Calls h h' h'' m b a g →
  mean (drawn ν (simRun Z e A)) (fun r => ind (Clash digestOf r.2)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Dg ∧
  mean (drawn ν (simRun Z e A)) (fun r => ind (Clash summaryOf r.2)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Sm
/-- A call rarely holds the key of an honest pair. -/
def Guesses : Prop := Each fun {_ F Y _ _ E J _ _} Z => ∀ ν e (A : Player E J (Bytes × Sig)) (h h' h'' m b a g : ℕ), A.Calls h h' h'' m b a g →
  (mean (unif (PairKeys Y.firm)) fun t => mean (drawn ν ((simRun Z e A).via (plant t))) fun r => ind (Guess t r.2)) ≤ h' / Fintype.card F.R.K
/-- The calls of the simulator, and the signatures that a forger asks for. -/
def Counts : Prop := Always fun E J _ _ X code N many _ => ∀ (A : KeyShown → Player E J (Bytes × Sig)) (h h' h'' m b a g : ℕ), (∀ w, (A w).Calls h h' h'' m b a g) →
  (∀ w, (unsworn X many (A w)).Calls h (h' + m) h'' ((J.Y.most + 2) * m + many * g) (b + many * g) a) ∧
  ∀ j k, Law.Calls Sum.isRight (Scheme.forger (whole X N many code A) j k) g

/-! ## Moves of the game below -/
/-- The move stands for no ideal tool. -/
def Passed : Chain.Act E J.R → Prop | .batch (.move x) => ¬ Ledger.Gone x | .told .. => False | _ => True
/-- Named points of the key modulo P are residues. -/
def Trim : Chain.Act E J.R → Prop | .batch (.key named) => ∀ k i l, (named k).gram i l ∈ F.R.up.range | _ => True
/-- A move that is passed on reads pads in one way, and no ideal signature. -/
def Blind : Prop := Each fun {_ _ _ _ _ E J _ _} Z => ∀ (g g' : Fns E J) (x : Chain.Act E J.R) (s : Inside E J.toJoint), Linked g g' → Passed x →
  fixed g (inside Z.X Z.N Z.code Z.key Z.υ Z.w Z.t x (wiped s)) = (acted Z (mid g') x s).map fun r => (r.1, wiped r.2)
/-- The move keeps all invariants, and what was named or kept stays. -/
def Keeps (Z : Setup E J) (x : Chain.Act E J.R) : Prop := ∀ (a : Under E J) s L, Kept Z a s L → ∀ r ∈ (acted Z a x s).support,
  Kept Z a r.2 (logAfter Z a L x r.1) ∧ Grew s L r.2 (logAfter Z a L x r.1)
/-- A description gives the points of the run that it follows. -/
def Faithful : Prop := Each fun {_ F _ C C' _ _ _ _} Z => ∀ (d : Told F) (v : (F.setting C C').Live) (t : (F.setting C C').Table) j, Follows Z.X d v →
  ∀ i y, owned (d.result Z.X (t.src d.rid) j) i y = owned (v.result t j) i y
/-- The record after the message stays sound if the points of marked items stay, and when the key is made. -/
def RearStays : Prop := Each fun {p F Y C _ _ _ _ _} Z => ∀ (a : All Y.firm) (W : Y.firm.Held) (m m' : p.Party → Mine F), Rear C Z.key a W m →
  ((∀ j y, W.desk.book.mark j y ≠ none → m' j (some y) = m j (some y) ∧ m' j none = m j none) → Rear C Z.key a W m') ∧
  (W.desk.book.key = none → ∀ k, Rear C Z.key a { W with desk := { W.desk with book := { W.desk.book with key := k, keyed := True } } } m')
/-- The facts on runs stay if views, seats and records stay. -/
def RanStays : Prop := Each fun {_ _ _ _ _ E J _ _} Z => ∀ (a : Under E J) s L s' L', Kept Z a s L → Grew s L s' L' → s'.1.1.track.runs = s.1.1.track.runs →
  s'.1.2 = s.1.2 → L'.records = L.records → Ran Z a s' L'
/-- The first state, and the moves on batches. -/
def KeepsBatch : Prop := Each fun {_ _ _ _ _ E J _ _} Z => (∀ (a : Under E J) e, Kept Z a (first J e) {}) ∧
  ∀ x, (∀ y, x ≠ .move y) → Trim (E := E) (J := J) (.batch x) → Keeps Z (.batch x)
/-- The moves of the holders after a batch. -/
def KeepsMove : Prop := Each fun Z => ∀ x, Keeps Z (.batch (.move x))
/-- The moves of a run. A start is answered only on a batch whose values stand. -/
def KeepsRun : Prop := Each fun {_ _ _ _ _ E J _ _} Z => (∀ x, Keeps Z (.run x)) ∧
  ∀ (a : Under E J) s j b y, ∀ r ∈ (acted Z a (.run (.start j b y)) s).support, r.1 ≠ none → r.2.1.1.track.offers b ≠ none

/-! ## Points -/
/-- Each wire has degree f, and the points of a corrupt holder read no secret, hidden mask or hidden stream. -/
def Wires : Prop := Each fun {p _ _ C _ E J _ _} Z => (∀ src (W : World J.toJoint C) c y, Lies (J.Y.points c) Set.univ p.f fun l => hand Z.X src W l c y) ∧
  ∀ (a : Under E J) t s L src side, Kept Z a s L → L.Stands Z.many src → ∀ l ∈ C, hand Z.X src (worldOf Z a t s L src side) l = hand Z.X src (falseOf Z a t L src side) l
/-- Hands and answers have degree f, and their points on C read no hidden stream and no secret. -/
def Fits : Prop := Each fun {p _ _ C _ E J _ _} Z => ∀ k : Streams J.toJoint C,
  (∀ src (W : World J.toJoint C) j st S c, Fit (J.Y.points c) ((accounting J.toJoint C).forms c) Set.univ p.f fun l => withKnown k j st S l (hand Z.X src W l) c) ∧
  (∀ (z : Summary J C) (W : World J.toJoint C) sm v, Checks.Straight (G := (accounting J.toJoint C).toChecks) (flat C z.claim) →
    (∀ c, Lies (J.Y.points c) Set.univ p.f fun l => z.points Z.X k W sm v l c) ∧ ∀ l ∈ C, z.points Z.X k W sm v l = z.points Z.X k W sm 0 l) ∧
  (∀ (z : Summary J C) (a : Under E J) t s L side sm, Kept Z a s L → L.Stands Z.many z.sources → ∀ l ∈ C,
    z.points Z.X k (worldOf Z a t s L z.sources side) sm 0 l = z.points Z.X k (falseOf Z a t L z.sources side) sm 0 l) ∧
  ∀ j src st S t (W : World J.toJoint C) sm, ∃ y : p.Party → (accounting J.toJoint C).veils.Vals,
    (∀ c, (J.Y.points c).Shares ((J.Y.points c).x j) Set.univ p.f (y · c) 0) ∧ ∀ v l c,
      Summary.points Z.X (⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩ : Summary J C) k W sm v l c =
        Groups.delta (G := (accounting J.toJoint C).toChecks) S t c (Accounting.masked v j st (flat C S) l (withKnown k j st S l (hand Z.X src W l)) c) + y l c
/-- The statement on a matter whose values the party has sent is zero on its true points. -/
def TrueOn (Z : Setup E J) (c : J.Matter) : Prop := ∀ (a : Under E J) t s L j S, Kept Z a s L → j ∉ C → L.Stands Z.many (L.sources j c) → statedOf a s L j c = some S →
  ∀ side (h : (accounting J.toJoint C).Hand), (∀ r, (h r).1 = hand Z.X (L.sources j c) (worldOf Z a t s L (L.sources j c) side) j r) →
    Checks.Sound (G := (accounting J.toJoint C).toChecks) (flat C S) h (Groups.part (G := (accounting J.toJoint C).toChecks) S [] h)
def TrueClaims : Prop := Each fun Z => ∀ c, TrueOn Z (.inl c)
def TrueRuns : Prop := Each fun Z => ∀ y, TrueOn Z (.inr y)

/-! ## Calls -/
/-- A claim on calls. -/
def OnCalls (P : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
    [Fintype F.R.Slot] [Fintype F.R.R₁], Bytes ⊕ Deed E J → Prop) : Prop :=
  Each fun {_ _ _ _ _ E J _ _} Z => ∀ (g g' : Fns E J) (x : Bytes ⊕ Deed E J), Linked g g' → P x → Matches Z g g' x
def OnMove : Prop := OnCalls fun x => (∃ z, x = .inl z) ∨ ∃ y, x = .inr (.move y)
def OnSmall : Prop := OnCalls fun x => (∃ z, x = .inr (.ask z)) ∨ x = .inr .pairs ∨ x = .inr .keys ∨ (∃ j, x = .inr (.secret j)) ∨ ∃ a k, x = .inr (.fix a k)
def OnProve : Prop := OnCalls fun x => ∃ j c, x = .inr (.prove j c)
def OnAnswer : Prop := OnCalls fun x => ∃ l s σ, x = .inr (.answer l s σ)
def OnSign : Prop := OnCalls fun x => ∃ j l d mine ψ, x = .inr (.sign j l d mine ψ)
def OnPoint : Prop := OnCalls fun x => ∃ g j l d ψ ψ' σ σ', x = .inr (.point g j l d ψ ψ' σ σ')

/-! ## The join -/
/-- The step beside logged signatures, for one key and one choice of streams. -/
def Logs : Prop := Each fun {_ _ _ _ _ E J _ _} Z => ∀ ν e (A : Player E J (Bytes × Sig)) (h h' h'' m b a g : ℕ), A.Calls h h' h'' m b a g →
  drawn ν (realRun Z e A) True ≤ mean (drawn ν (simRun Z e A)) (fun r => ind r.1) + Sworn.slack J.Y h' m

end RobustTables.Whole.Knit.Hop
