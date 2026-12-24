import Graupel.Adaptive.Quantum.Proof.After.All
import Graupel.Adaptive.Quantum.Proof.Strong.Plan
import Graupel.Adaptive.Quantum.Statement.StrongAfter
import Graupel.Proof.Tamper.Strong.Main
/-! # The strong form after influenced keys: the games, their hops, the counts and the join

Each game is a game in three stages whose last stage is the game of the strong form with an unaltered dealer. -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Sends Gains onBelow)
open Common.Hop (Keyed.early)
open Graupel.Adaptive.Strong (Verdict Note Taken beyondGoal noted trueSum beside)
open Graupel.Falls.Wide (Setting Memory Dealt Ground names)
open Graupel.Falls.Wide.Steady (Cache)
open Graupel.Proof.Sign (Positive eSeed)
open Graupel.Release (relast)
open Graupel.Release.Marks (Points)
open Graupel.Tamper (any above)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {Q X σ τ α : Type} {R : Q → Type} (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ)

/-! ## The real game -/
def beyond := success (S := S) F n N Opens (beyondGoal F n N)
/-- The game with its checks, and the last step of the strong form. -/
def checked : Game (Given E) (Reply S F n N) (Forgery types) := relast (Mirror.checked S F n N true)
  fun f (s : Bool × (Keys × Config (scheme F n N)) ⊕ Bool × Keys × Falls.Mirror.Real F n N) => match s with
    | .inr (true, s) => (Adaptive.Strong.checked F n N).last f s.2
    | _ => pure false

/-! ## The games on single attempts, for any verdict -/
variable (fin : Verdict E α)
/-- A layer of the form vault in three stages with this verdict. view is the identity on its state. -/
def ended (L : Layer (Public engine) (Asked S E) Sign.Output Unit R Bool)
    (view : L.σ → Bool × τ ⊕ Bool × (Digest × X) × Dealt × Memory E × σ × Cache)
    (up : (z : Top) → Prog (Q ⊕ L.Z) (Two R L.V) (z.Ans engine)) (ok : σ → Prop) : Layer (Public engine) (Asked S E) α Unit R Bool :=
  relast L fun o s => match view s with
    | .inr (true, h, κ, m, s, _) => (· && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s)) <$> (fin ⟨named F h.1, n, N, .above κ.1.table⟩ κ m o).via up
    | _ => pure false
def keyed := ended S F n N fin (Steady.keyed S F n N true) id (fun z => call (Sum.inr (Ground.top z))) (¬ ·.bad)
def real : Game (Public engine) (Asked S E) α := (keyed S F n N fin).comp (Keyed.early names PrfInput.dist)
def gated := ended S F n N fin (Steady.gated S F n N true) id (fun z => Wide.table (.top z)) fun _ => True
def committed := ended S F n N fin (Steady.committed S F n N true) id (fun z => Wide.box (.ora (.inl z))) fun _ => True
def tossing := ended S F n N fin (Steady.tossing S F n N true) id (fun z => Wide.table (.top z)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
def realPads : Game (Public engine) (Asked S E) α :=
  ended S F n N fin (Steady.realPads S F n N true) id (fun z => Wide.table (.top z)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
def idealPads : Game (Public engine) (Asked S E) α :=
  ended S F n N fin (Steady.idealPads S F n N true) id (fun z => Wide.table (.top z)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.1.bad
abbrev Asking (E : Evaluator) (α : Type) := Public engine → Prog _ (Asked S E) α
/-- One statement for all sources, verdicts that draw nothing and make at most eight calls, and callers. -/
def Each (p : ∀ (S : Source) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (α : Type), Verdict E α → Asking S E α → Prop) : Prop :=
  ∀ S E F n N α fin B, 1 ≤ n → n ≤ N → N ≤ 128 → (∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) → p S E F n N α fin B
def Gained (p : ∀ (S : Source) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (α : Type), Verdict E α → Asking S E α → Gains → ℕ → Prop) : Prop :=
  Each fun S E F n N α fin B => ∀ v m, Positive v → v.Bounds (isOra S) B → Sends (isOra S) B m → p S E F n N α fin B v m
def Keyed : Prop := Gained fun S _ F n N _ fin B v m =>
  Common.Near ((real S F n N fin).chance B) (Game.chance Gate.real ((gated S F n N fin).run B))
    (v.hideX 1 (2 ^ 9 * m) eSeed) (v.hideE 1 (2 ^ 9 * m) eSeed)
def Gates : Prop := Gained fun S _ F n N _ fin B v m =>
  Common.Near (Game.chance Gate.real ((gated S F n N fin).run B)) ((Commit.real _).chance ((committed S F n N fin).run B))
    (v.hideX 1 (56 * m) eSeed) (v.hideE 1 (56 * m) eSeed)
def Seals : Prop := Gained fun S _ F n N _ fin B v m => ∀ x e, Commit.Parts (isOra S) B x e → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  let t := 2 ^ 8 * (m + 2)
  Common.Near ((Commit.real _).chance ((committed S F n N fin).run B)) ((Commit.last _).chance ((committed S F n N fin).run B))
    (v.hideX 1 t (2 ^ 64 / 2 ^ 384) + x 1 t)
    (v.hideE 1 t (2 ^ 64 / 2 ^ 384) + e 1 t + max 0 (v.search 1 t (2 ^ 64 / 2 ^ 512)) + t / 2 ^ 445 + 1 / 2 ^ 250)
def Waits : Prop := Each fun S _ F n N _ fin B =>
  (Commit.last _).chance ((committed S F n N fin).run B) ≤ (Toss.Steady.real Wide.coins).chance ((tossing S F n N fin).run B)
def Tosses : Prop := Gained fun S _ F n N _ fin B v m =>
  Common.Near ((Toss.Steady.real Wide.coins).chance ((tossing S F n N fin).run B)) ((realPads S F n N fin).chance B)
    (v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)) (v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505))
def Padding : Prop := Each fun S _ F n N _ fin B => (realPads S F n N fin).chance B ≤ (idealPads S F n N fin).chance B

/-! ## Notes, sums and the ideal signer -/
/-- The layer noting in three stages. It follows the table and the handle, and before the change it passes each request on. -/
def noting : Layer (Wide.Public engine) (Asked S E) Wide.Output (Wide.Public engine) (Asked S E) (Wide.Output × List (Note E)) :=
  staged (σ := Digest × Table × Taken E × List (Note E)) (τ := Table) (V := Nothing) (fun e => e.elim)
    (fun x s => ((fun r => (r.1, s.1, r.2)) <$> (Adaptive.Strong.noting (named F s.1) n N).host x s.2).via widen)
    (fun o s => pure (o, s.2.2.2)) (none, []) (fun i => ((fun y => (i, y.2.1)) <$> (Adaptive.Strong.noting F n N).first i).via widen)
    (fun x t => ((·, t) <$> wide x).via widen)
    (fun c t => (fun (r : Option Bodies) => (r.getD 0, fill (r.getD 0) t)) <$> call (Sum.inl (Sum.inr c)))
    fun d t => (fun _ => (true, handle F n N d (d.table t), d.table t, fun _ _ _ => none, [])) <$> call (Sum.inl (Sum.inl (Sum.inr d)))
variable (E) in
/-- The game on sums with its record of points. -/
def sums : Game (Public engine) (Staged Sums.Call.Reply Change S.Choice) Sign.Output := let G := Adaptive.Strong.sums E n
  staged (σ := (Dealt × Sums.Tries (Vec 5 Fq) × List Bytes) × Points) (τ := (Dealt × Sums.Tries (Vec 5 Fq) × List Bytes) × Points)
    G.ν G.host G.last false (fun _ => (fun y => (blank y.1, y.2)) <$> G.first ())
    (fun x s => if isEarly x then G.host x s else pure (any x, s))
    (fun c s => (fun y => (y.1, ((put s.1.1.1 y, s.1.1.2), s.1.2), s.2)) <$> sample (S.draw c (above s.1.1.1)))
    fun d s => pure (d.passes s.1.1.1, ((d.low s.1.1.1, s.1.1.2 + d.shares), s.1.2), s.2)
/-- The game with one ideal signer and its record of points. -/
def sign : Game (Public engine) (Signing S) Sign.Output := let G := Adaptive.Strong.sign
  staged (τ := Up.Keys engine) G.ν G.host G.last false
    (fun _ => (fun κ => (blank κ.table.toPublic, κ)) <$> (Two.Up.start engine).via fun z => call (Sum.inr z))
    (fun | .ora z, κ => (·, κ) <$> call (Sum.inr z) | x, κ => pure (any x, κ))
    (fun c κ => (fun y => (y.1, put κ y)) <$> sample (S.draw c (above κ)))
    fun d κ => pure (true, (Tamper.shifted d (κ.k, seedOf κ.x), (.start, ()), .start), .start)
/-- Under true answers, the caller lists valid signatures with their commitments. -/
def Sound (B : Public engine → Prog _ (Staged Sums.Call.Reply Change S.Choice) Sign.Output) : Prop := ∀ v A i,
  Sign.Low.Gives (Tamper.Strong.okBelow (Tamper.Strong.okBelow (trueSum v i.rho A))) (Sign.Low.Sound v ⟨i.rho, A, high i.T⟩) (B i)

/-! ## The other hops -/
/-- One statement for all sources, committees and adversaries with at most M moves beside oracle calls. -/
def Sending (α : Type) (p : ∀ (S : Source) (E : Evaluator) (F : Primitives E) (T N : ℕ),
    (Given E → Prog (Call S F T N) (Reply S F T N) α) → ℕ → Prop) : Prop :=
  ∀ S E F T N A M, 1 ≤ T → T ≤ N → N ≤ 128 → Sends (isOracle F T N) A M → p S E F T N A M
def Split : Prop := Sending Many fun S _ F T N A _ => ∀ k, (∀ x, Leaves (·.2.2.length ≤ k) (A x)) →
  forge F T N Opens A ≤ World.rom.msis65 ((toMsis S F T N k).run ((sifting S F T N k).run A)) + beyond S F T N ((sorted S F T N k).run A)
/-- The count by answered attempts lies below the count on ciphertexts, and the count in the clear within ε above it. -/
def Counts : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (A : Given E → Prog (Call S F T N) (Reply S F T N) Many),
  forge F T N Answered A ≤ forge F T N Opens A ∧ ∀ ε, 0 ≤ ε → Right S E ε → forge F T N Clear A ≤ forge F T N Opens A + ε
def Outer : Prop := Sending (Forgery types) fun S _ F T N A M => ∀ v : Gains, v.Bounds (isOracle F T N) A →
  beyond S F T N A ≤ advCollision F T N A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) + (checked S F T N).chance A
def Mirrors : Prop := Sending (Forgery types) fun S _ F T N A _ => (∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (A x)) →
  (checked S F T N).chance A ≤ (real S F T N noted).chance ((noting S F T N).run ((front S F T N).run A))
def Joins : Prop := After.Each fun S E F n N _ B =>
  (idealPads S F n N noted).chance ((noting S F n N).run B) ≤ (sums S E n).chance ((Steady.eager S F n N).run B)
def Spares : Prop := After.Each fun S E F n N _ B =>
  (sums S E n).chance ((Steady.eager S F n N).run B) ≤ (sums S E n).chance ((Steady.imitate S F n N).run B)
def Smudged : Prop := ∀ S (E : Evaluator) (n : ℕ) (e : ℝ) B, 1 ≤ n → n ≤ 128 → 0 ≤ e → Rare S E n e → Sound S B →
  (sums S E n).chance B ≤ e + (1.04 * (sign S).chance ((After.toSign S E n).run B)) ^ (4095 / 4096 : ℝ)
def Fetches : Prop := ∀ S (E : Evaluator) (n : ℕ) B, 1 ≤ n → n ≤ 128 →
  (sign S).chance ((After.toSign S E n).run B) ≤ (sign S).chance ((Steady.toSign S E n).run B)
open Graupel.Falls.Signer.Steady (below within) in
set_option exponentiation.threshold 500 in
/-- The chain below the ideal signer, after the dealer. -/
def Chain : Prop := ∀ (B : Caller dealer) (v : Gains) (m : ℕ), Positive v → v.Bounds (Steady.lowest dealer) B → Sends (Steady.lowest dealer) B m →
  beside (below v m) ≤ 1 / 2 ^ 197 →
  (sign dealer).chance B ≤ splitFactor * (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) +
    Actual.proved.eK + (√(within v m + (advantage generator ((toBlocks dealt).run (tableless dealt B) ()) +
      ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run ((toLock dealt).run (freshBlocks dealt B)) ())) +
      rejection (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger dealt.offset).run ((toStatic dealt).run (freshBlocks dealt B))))) +
      Signer.Steady.beyond v m) ^ 2)
/-- The counts of the layer noting. -/
def Noted : Prop := ∀ S (E : Evaluator) (F : Primitives E) n N (B : Asker S E) m, Sends (isOra S) B m →
  (noting S F n N).Profile (isOra S) (isOra S) id ∧ (noting S F n N).Own (isOra S) (onBelow (isOra S)) B (160 * m + 3) ∧
  (noting S F n N).Own (isOra S) (onBelow (!isOra S ·)) B m
/-- The counts of the first layers, and what their lists hold. -/
def Packed : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N k, let P := sorted S F T N k
  P.Profile (isOracle F T N) (isOracle F T N) id ∧ Nonempty P.σ ∧ ∀ A M, Sends (isOracle F T N) A M →
    P.Own (isOracle F T N) (onBelow (isOracle F T N)) A (11 * k) ∧ Sends (isOracle F T N) (P.run A) M ∧
    (∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (P.run A x)) ∧
    Sound S ((Steady.imitate S F T N).run ((front S F T N).run (P.run A)))
/-- All hops. -/
structure Hops : Prop where
  (split : Split) (counts : Counts) (outer : Outer) (mirrors : Mirrors) (keyed : Keyed) (gates : Gates) (seals : Seals) (waits : Waits)
  (tosses : Tosses) (pads : Padding) (joins : Joins) (spares : Spares) (smudged : Smudged) (fetches : Fetches) (chain : Chain)
  (noted : Noted) (packed : Packed)
end Graupel.Adaptive.After.Strong
