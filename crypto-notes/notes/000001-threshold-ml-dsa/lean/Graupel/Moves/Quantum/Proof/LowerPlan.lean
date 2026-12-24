import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Moves.Proof.Plan
import Graupel.Moves.Quantum.Statement.Layers
/-! # Across resharing with calls in superposition: the games below front, their hops and the counts -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Gains Sends onBelow)
open Graupel.Adaptive.After (Staged staged blank)
open Graupel.Proof.Sign (Positive eSeed)
open Graupel.Tamper (above any)
namespace Wide.Steady
open Graupel.Falls.Wide.Steady (Tossed Ahead everywhere)
variable {Q Z σ π τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator} {L : Line}

/-! ## The games -/
/-- The answers of Wide.answering under the rules with calls that keep the state. -/
def answering (F : Primitives E) (cell : (z : Deal.Cell L) → Prog Z V z.Ans) (code : Setting E → Dealt L → Code V E L σ)
    (extra : Setting E → Extra V E L σ) : (x : Both E L) → Floor E L σ → Prog Z V (x.Reply × Floor E L σ)
  | .inl x, (κ, ρ, s) => let P : Setting E := ⟨F, .above κ.table⟩
      (fun r => (r.1, κ, (marking ρ.1 x r.1, ρ.2), r.2)) <$> serve P (code P (κ, ρ.2.share)) (extra P) x s
  | .inr y, s => Wide.answering F cell code (.inr y) s
variable (L) in
/-- The layer Wide.vault with these answers. -/
def vault (S : Source) (F : Primitives E) (rel : Bool) (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans) (code : Setting E → Dealt L → Code (Two R V) E L σ)
    (extra : Setting E → Extra (Two R V) E L σ) (s₀ : σ) (ok : σ → Prop) : Layer (Public engine) (Asked E L S) Output Unit R Bool :=
  staged ν (answering F cell code extra) (fun o s => (· && decide (¬ s.2.2.1.bad ∧ (∀ c, ¬ (s.2.2.1.book c).bad) ∧ ok s.2.2.2)) <$>
      Up.forges s.1.table up o (if rel then s.2.2.1.freed else s.2.2.1.mus)) false
    (fun _ => do
      let κ ← (Two.Up.start engine).via up; let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
      pure (blank κ.table.toPublic, ((κ, (.start, .start (ringElement κ.x') a), .start, s₀) : Floor E L σ)))
    (fun x s => if x.isEarly then answering F cell code extra x s else pure (any x, s))
    (fun c s => (fun y => (y.1, After.put s.1 y, s.2)) <$> sample (S.draw c (above s.1)))
    fun d s => pure (d.1.passes s.1, d.1.low s.1, (s.2.1.1.dealt, s.2.1.2.changed d.1.shares), s.2.2.1.dealt d.2, s.2.2.2)
/-- The coin's oracle from its table, with no further step. -/
def plainly : Extra (Two R (Table'.Ans (L := L))) E L σ := ⟨fun _ _ p => table (.coin p), fun _ _ => pure, fun _ _ => pure⟩
section
variable (P : Setting E) (toss : Toss.Call coins → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × τ))
/-- If the list y is ripe and has no coin yet, its coin is due. -/
def claim (m : Memory E L) (y : Job L × ByParty Digest) (s : Waiting L π τ) : Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Waiting L π τ) :=
  if Ripe P m s.seals y ∧ s.kept y = none then do
    let p ← pieces P s.seals y fun z => table (.own (.inr z)); let r ← toss (.ask (P.tid y.1, y.2, p) true) s.coins
    pure { s with coins := r.2, kept := update s.kept y (some (p, r.1)) }
  else pure s
/-- The additions to the code waiting. look answers the coin's oracle where no coin was kept, and ahead is the step before a
request. After an opening, the coins of all lists are claimed, and close follows. -/
def waitingExtra (look : Toss → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) Digest)
    (ahead : Call E L → Memory E L → Waiting L π τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Waiting L π τ))
    (close : Memory E L → Waiting L π τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Waiting L π τ)) :
    Extra (Two R (Table'.Ans (L := L))) E L (Waiting L π τ) where
  coin m s p := (keptAt P m s.kept p).elim (look p s.coins) pure
  before := ahead
  after
    | .reveal .., m, s | .bare .., m, s => m.listed.foldlM (fun s y => claim P toss m y s) s >>= close m
    | _, _, s => pure s
/-- The oracle's streams behind all commitments to pieces of coins. -/
def coinStreams : Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Stem × Digest → Falls.Wide.Stream) :=
  (fun a => fun | (.coin tid j, c) => a (tid, j, c) | _ => 0) <$>
    everywhere fun z : Digest × Party × Digest => table (.own (.inr (.coin z.1 z.2.1, z.2.2)))
/-- The points of the lists that are ripe and have no coin, at the table gs of streams. -/
def ripened (gs : Stem × Digest → Falls.Wide.Stream) (m : Memory E L) (s : Falls.Wide.Seals')
    (kept : Job L × ByParty Digest → Option (List Digest × Digest)) : List Toss :=
  (m.listed.filter fun y => Ripe P m s y ∧ kept y = none).map fun y =>
    (P.tid y.1, y.2, y.1.signers.sort.map fun k => (Falls.Wide.back gs s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1)
/-- These points once party j has opened the piece u of its batch, on the list l if it is given. -/
def foresee (gs : Stem × Digest → Falls.Wide.Stream) (m : Memory E L) (s : Waiting L π τ) (j : Party) (string : Seed)
    (l : Option (ByParty Digest)) (u : Digest) : List Toss :=
  ((m.slot j string).bind fun y => (handle none y.no).map fun h => ripened P gs
    { m with listed := l.elim m.listed fun l => (y.t, l) :: m.listed } (s.seals.openAt h (.coin (P.tid y.t) j) (y.c, (u, 0)) 0) s.kept).getD []
/-- Before an opening, the points that it makes due. -/
def ahead : Call E L → Memory E L → Waiting L π Ahead → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Waiting L π Ahead)
  | .reveal j string l, m, s => (fun gs => { s with coins := foresee P gs m s j string (some l) }) <$> coinStreams
  | .bare j string, m, s => (fun gs => { s with coins := foresee P gs m s j string none }) <$> coinStreams
  | _, _, s => pure s
end
/-- The routine on coins over the games on coins. -/
def boxed : Toss.Call coins → Ahead → Prog (_ ⊕ Table' L) (Two Tossed Table'.Ans) (Digest × Ahead)
  | .ask p false, f => (·, f) <$> call (Sum.inl (Toss.Steady.Call.plain p))
  | .ask p true, f => (·, f) <$> call (Sum.inl (Toss.Steady.Call.claim p))
  | .draw, f => (·, f) <$> call (Sum.inl (Toss.Steady.Call.opens f))
/-- A coin that is due is fresh. -/
def fresh : Toss.Call coins → Unit → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × Unit)
  | .ask p false, _ => (·, ()) <$> table (.coin p)
  | .ask p true, _ => (·, ()) <$> (sample (unif Digest) >>= fun u => table (.fresh (coins.key p, u)))
  | .draw, _ => (·, ()) <$> sample (unif Digest)
variable (L) (S : Source) (F : Primitives E) (rel : Bool)
/-- The real steps over the games on the gate. -/
def gated : Layer (Public engine) (Asked E L S) Output Unit Gates.Call.Reply Bool :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z)) plain (fun _ => plainly) (fun _ => none) fun _ => True
/-- The steps over the games on commitments. -/
def committed : Layer (Public engine) (Asked E L S) Output Unit Sealed Bool :=
  vault L S F rel Table'.law (fun z => box (.ora (.inl z))) (fun z => table (.deal z)) sealing (fun _ => plainly) (.start, fun _ => none)
    fun _ => True
/-- The steps with late openers over the games on coins, with real pads. -/
def tossing : Layer (Public engine) (Asked E L S) Output Unit Tossed Bool :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z))
    (fun P κ => waiting (π := (L.Place → Book (Input E L)) × Given L) P κ (Pads.realHost (pads L P) fun c z => table (.pad c z)) boxed)
    (fun P => waitingExtra P boxed (fun p _ => call (Sum.inl (Toss.Steady.Call.look p))) (ahead P)
      fun _ s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close))
    (.start (fun _ => .start, fun _ => none) fun _ => []) fun s => ¬ s.seals.clash ∧ ∀ c, ¬ (s.pads.1 c).bad
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pads.Call (pads L P) L.Place) → π → Prog (Empty ⊕ Table' L) (Two Nothing Table'.Ans) (x.Reply × π)) :
    Game (Public engine) (Asked E L S) Output :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z)) (fun P κ => waiting P κ (pad P) fresh)
    (fun P => waitingExtra P fresh (fun p _ => table (.coin p)) (fun _ _ => pure) fun _ => pure)
    (.start s₀ ()) fun s => ¬ s.seals.clash ∧ good s.pads
def realPads := padded L S F rel ((fun _ => .start, fun _ => none) : (L.Place → Book (Input E L)) × Given L) (fun s => ∀ c, ¬ (s.1 c).bad)
  fun P => Pads.realHost (pads L P) fun c z => table (.pad c z)
def idealPads := padded L S F rel ((fun _ => .start, fun _ => none, 0) : Ideal E L) (fun s => ∀ c, ¬ (s.1 c).bad)
  fun P => Pads.idealHost (pads L P) fun c z => table (.pad c z)

/-! ## Their hops -/
variable {L} in
/-- Marks the requests that answer a call in superposition. -/
abbrev steady : (Both E L ⊕ Change × Digest) ⊕ S.Choice → Bool := onBelow (onBelow looks)
/-- One statement for all callers with gains v and at most m other requests. -/
def Gained (p : ∀ (L : Line) (S : Source) (E : Evaluator) (_ : Primitives E) (_ : Bool), Asker L S E → Gains → ℕ → Prop) : Prop :=
  Each fun L S E F rel B => ∀ v m, Positive v → v.Bounds (steady S) B → Sends (steady S) B m → p L S E F rel B v m
/-- A read of coins that comes too early loses the classical game. -/
def Calmed : Prop := Each fun L S _ F rel B =>
  Gates.real.chance ((Wide.gated L S F rel).run B) ≤ Gates.real.chance ((gated L S F rel).run B)
/-- The gate with given values, for a caller with gains. -/
def GateBox : Prop := ∀ (B : Hop.Caller Gates.Call.Reply) (v : Gains) (m : ℕ), Positive v → v.Bounds (onBelow Gate.Call.isAsk) B →
  Law.Calls (onBelow Gate.Call.isSend) (B ()) m → Common.Near (Gates.real.chance B) (Gates.late.chance B) (v.hideX 1 (56 * m) eSeed) (v.hideE 1 (56 * m) eSeed)
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gated : Prop := Gained fun L S _ F rel B v m =>
  Common.Near (Gates.real.chance ((gated L S F rel).run B)) ((Commit.real _).chance ((committed L S F rel).run B))
    (v.hideX 1 (56 * m) eSeed) (v.hideE 1 (56 * m) eSeed)
/-- Openers are drawn late. -/
def Seals : Prop := Gained fun L S _ F rel B v m => ∀ x e, Commit.Parts (steady S) B x e → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  let t := 2 ^ 8 * (m + 2)
  Common.Near ((Commit.real _).chance ((committed L S F rel).run B)) ((Commit.last _).chance ((committed L S F rel).run B))
    (v.hideX 1 t (2 ^ 64 / 2 ^ 384) + x 1 t)
    (v.hideE 1 t (2 ^ 64 / 2 ^ 384) + e 1 t + max 0 (v.search 1 t (2 ^ 64 / 2 ^ 512)) + t / 2 ^ 445 + 1 / 2 ^ 250)
/-- Values wait for the opening, and each coin is claimed when it is due. -/
def Waits : Prop := Each fun L S _ F rel B =>
  (Commit.last _).chance ((committed L S F rel).run B) ≤ (Toss.Steady.real coins).chance ((tossing L S F rel).run B)
/-- The coin of a list is fresh. -/
def Tosses : Prop := Gained fun L S _ F rel B v m =>
  Common.Near ((Toss.Steady.real coins).chance ((tossing L S F rel).run B)) ((realPads L S F rel).chance B)
    (v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)) (v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505))
/-- Pads show nothing but sums. -/
def Padding : Prop := Each fun L S _ F rel B => (realPads L S F rel).chance B ≤ (idealPads L S F rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Each fun L S E F rel B => (idealPads L S F rel).chance B ≤ (Sums.sums L E S rel).chance ((imitate L S F).run B)
end Wide.Steady

namespace Steady
/-- Marks the requests for sums that answer a call in superposition. -/
abbrev middle {L : Line} (S : Source) : (Sums.Call L ⊕ Change) ⊕ S.Choice → Bool := onBelow (onBelow Sums.Steady.looks)
open Graupel.Adaptive.After.Steady (lowest)
/-- Strings may be fetched at the corruption. -/
def Fetches : Prop := ∀ S (E : Evaluator) (L : Line) rel B, Sized L →
  (After.sign S rel).chance ((Sums.toSign L E S).run B) ≤ (After.sign S rel).chance ((Sums.Steady.toSign L E S).run B)
/-- The two layers keep their states at such calls. -/
def Profiles : Prop := ∀ S (E : Evaluator) (L : Line) (F : Primitives E),
  (Wide.Steady.imitate L S F).Profile (Wide.Steady.steady S) (middle S) (max · 2) ∧
  (Sums.Steady.toSign L E S).Profile (middle S) (lowest S) (max · 1)
/-- The layers' own calls below: those that answer as oracles, and the others. -/
def Imitated : Prop := ∀ S (E : Evaluator) (L : Line) (F : Primitives E) (B : Wide.Asker L S E) m, Sends (Wide.Steady.steady S) B m →
  (Wide.Steady.imitate L S F).Own (Wide.Steady.steady S) (onBelow (middle S)) B (300 * m + 3) ∧
  (Wide.Steady.imitate L S F).Own (Wide.Steady.steady S) (onBelow (!middle S ·)) B (3 * m)
def Paid : Prop := ∀ S (E : Evaluator) (L : Line) B m, Sized L → Sends (middle S) B m →
  (Sums.Steady.toSign L E S).Own (middle S) (onBelow (lowest S)) B (35 * m + 3) ∧
  (Sums.Steady.toSign L E S).Own (middle S) (onBelow (!lowest S ·)) B (129 * m)
/-- All hops below front. -/
structure Below : Prop where
  (calmed : Wide.Steady.Calmed) (gated : Wide.Steady.Gated) (seals : Wide.Steady.Seals) (waits : Wide.Steady.Waits)
  (tosses : Wide.Steady.Tosses) (pads : Wide.Steady.Padding) (joins : Wide.Steady.Joins) (fetches : Fetches) (profiles : Profiles)
  (imitated : Imitated) (paid : Paid)
end Steady
end Graupel.Reshare.Moves
