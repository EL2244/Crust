import Glaze.Game.Quantum.Statement.Joined
import Glaze.Game.Quantum.Statement.Tosses

/-! # Glaze on the engine, with `G` for commitments and tosses called in superposition

The game is that of `Statement/Joined`. Here the adversary also calls the engine's oracle `G` in superposition, and its counts hold these calls. So it calls all random oracles of this game in
superposition. The compiler runs the ideal host of `Statement/Tosses` in place of the one with tables, so it answers a call of `G` from written values and private oracles. The classical count of
collisions in `G` gives way to `tossLoss`.

**Three forms of `G`.** The game and the solvers against the PRF and the hash hold `G` itself (`direct`). The lattice solvers of the engine hold `points`, where a slot makes two calls with short answers for a
commitment. The claims of `Statement/Whole` ask for one call a slot, so the adversary over ideal coins of this file holds `bundles`, where one answer has `2⁵²²` bits. **So the forger and the solvers in
`AllSecure`, `AllAssembled` and `AllInFigures` have no price as they are written here.** `Statement/ShortAnswers` shows that they have the advantages of circuits on points and restates the three bounds there,
with short answers for commitments. A toss stays whole.

**Limits.** All limits of `Statement/Joined` hold but the classical calls of `G`.
* This is still not the quantum random oracle model for the whole protocol. The specification also takes the reference string and the escrow matrices from `G`, and it hashes channel keys, coins, names of
  pools and names of sessions. Here these are ideal, and by reading the calls for the matrices of a seed serve no pool (`Unseeded`).
* Calls of `G` now count in the terms of the argument. So the bound is void from `2¹²⁵` calls of `G` on (`AllVoid`), and the figures take under `2⁹⁶` classical calls, where `Statement/Joined` takes `2¹⁸⁰`.
  At 192 bits the figure for tosses at `2¹²⁸` queries stands where the whole bound is void, and `TossContent` gives `2⁻¹³⁶` at `2⁹⁶`. These three claims are in `Statement/AllLimits`.
* The count of messages (`Mailed`) is asked of the program that the adversary plays.
* The figures are those of `InFigures`. Each printed sum leaves out the cross terms and `2^0.56 R Qa spill`, which has no cap in `Sized`. A remainder of `2⁻⁷²` voids the figures.
  They hold at `spill = 2⁻²⁷²`, where `Statement/ShortCounts` adds this term to the sum of the third line, for the circuits on points. From `q = 2¹²⁵` on all three lines are trivial.

**Costs of the solvers.** Gates, time, memory, draws and calls of the PRF are not counted.
* A call of the model's `G` returns a whole toss, of about `2³³` entries, or 128 matrices, where a call of the specification's `G` reads one stream. That is `2¹²⁹` entries at `2⁹⁶` calls and `2¹⁶¹` at `2¹²⁸`.
* A slot of each solver that holds the compiler reads the written commitments and tosses at no count. A scan costs about `2¹⁶²` comparisons at `q = 2⁹⁶` and `2⁶⁴` runs, and it moves `2¹⁹⁵` entries if whole tosses move.
  The ends at about 193 and 199 bits hold the compiler beside the two databases of `Statement/Whole`, so they have content only if memory that is read in superposition is cheap.
* All private oracles of the tosses have infinite domains, and that for matrices is not uniform. A quantum PRF with an exact sampler is assumed with no term.
* The terms of the engine sum `8192 + 262 r` advantages, as in `Statement/Joined`. A move makes at most four steps of tosses with 130 calls each on bundles, which gives `520 l`. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided (EngineWire.Desk EngineWire.Tables EngineWire.Parties EngineWire.Named EngineWire.Move EngineWire.below EngineWire.toPrf EngineWire.toHash
  EngineWire.Tosses.State EngineWire.Tosses.Call EngineWire.Tosses.Hash EngineWire.Tosses.Hash.Ans EngineWire.Op EngineWire.Op.Ans EngineWire.Prim EngineWire.Prim.Ans
  EngineWire.Attacker)
open MoulinUnaided.EngineWire (Suite Limits naming wire compiling constants earlier planted)
open MoulinUnaided.Engine.Shared (forTrapdoor solving forCk forRk forUk forSk trapdoorTerms hidingTerms)
open OnWire (limits desk)

/-! ## The channels, with `G` as oracles -/
section Channels
variable {Q Z β : Type} {RQ : Q → Type} {V : Z → Type}
/-- Code on the calls below, and code on the private oracles, as code of a layer. -/
def onLeft (p : Prog Q RQ β) : Prog (Q ⊕ Z) (Two RQ V) β := p.via fun y => .ask (.inl y) .ret
def onRight (p : Prog Z V β) : Prog (Q ⊕ Z) (Two RQ V) β := p.via fun z => .ask (.inr z) .ret
variable {G : Setup} {F : Face G} {Φ : Suite G} {α : Type} (σ : Source Φ.plan V) (L : Limits) (S : Crs (naming L G).N)
/-- `EngineWire.tossing` with the ideal host on a source. -/
def tosser : (x : EngineWire.Tosses.Call Φ.plan) → EngineWire.Tosses.State Φ.plan →
    Prog (Moulin.Engine.Move F ⊕ Z) (Two Moulin.Engine.Move.Reply V) (x.Ans × EngineWire.Tosses.State Φ.plan)
  | .reveal (s, e) i d, z => match z.vowed ((s, e), i) with
    | some (c, none) => do
      let y ← onLeft (MoulinUnaided.EngineWire.move (F := F) (.coin e d)); let l ← onLeft (MoulinUnaided.EngineWire.move (F := F) .look)
      let v ← sample Φ.plan.μ; let u ← sample Φ.plan.ν
      let a := earlier (l.take ((s.2 i).elim id id)) + 1
      onRight (opening σ (s, e) i d c (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => onRight (host σ false (.reveal (s, e) i d) z)
  | x, z => onRight (host σ false x z)
/-- `EngineWire.compiling` with these tosses. -/
def rewiring : (x : EngineWire.Op F ⊕ EngineWire.Prim Φ) → (ℕ → Option ℕ) × EngineWire.Tables Φ →
    Prog (Moulin.Engine.Move F ⊕ Z) (Two Moulin.Engine.Move.Reply V) (Two (EngineWire.Op.Ans F) (EngineWire.Prim.Ans Φ) x × (ℕ → Option ℕ) × EngineWire.Tables Φ)
  | .inr (.toss x), z => (fun r => (r.1, z.1, { z.2 with toss := r.2 })) <$> tosser σ L S x z.2.toss
  | x, z => onLeft (compiling L S x z)
/-- **The compiler**, as a layer with the oracles of the source as its private ones. -/
def rewired (ν : (z : Z) → PMF (V z)) : Layer (F.I × Crs G) (Heard F Φ) α (F.I × Crs (naming limits G).N) (Moulin.Engine.Move.Reply (F := F)) α where
  σ := Crs (naming limits G).N × EngineWire.Desk G × (ℕ → Option ℕ) × EngineWire.Tables Φ
  Z := Z
  V := V
  ν := ν
  first x := let s := (naming limits G).str x.2 ⟨.make 0⟩
    pure ((x.1, s), x.2, desk s, fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  host x u := (fun r => (r.1.1, u.1, r.1.2, r.2)) <$>
    (wire limits ((naming limits G).str u.1 ⟨.make 0⟩).W x u.2.1).serve (rewiring σ limits u.1) u.2.2
  last a _ := pure a
variable (Φ)
/-- The compiler on points and on bundles. -/
def byPoints := rewired (F := F) (α := α) (points Φ.plan) (Point.law _)
def byBundles := rewired (F := F) (α := α) (bundles Φ.plan) (Bundle.law _)
variable (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- `EngineWire.below`, where the real host reads `G` from an oracle. -/
def beneath (s : Crs G) : (x : EngineWire.Op F ⊕ EngineWire.Prim Φ) → (EngineWire.Parties G × K.σ) × EngineWire.Named Φ × EngineWire.Tosses.State Φ.plan →
    Prog (_ ⊕ EngineWire.Tosses.Hash Φ.plan) (Two (Unhashed Φ K) (EngineWire.Tosses.Hash.Ans _))
      (Two (EngineWire.Op.Ans F) (EngineWire.Prim.Ans Φ) x × (EngineWire.Parties G × K.σ) × EngineWire.Named Φ × EngineWire.Tosses.State Φ.plan)
  | .inr (.toss x), z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> onRight (host (direct _) true x z.2.2)
  | x, z => onLeft (EngineWire.below ρ s K x z)
/-- The code of `OnWire.openGame`, with `G` as its private oracle. -/
def unrolledGame : Layer (F.I × Crs G) (Heard F Φ) α Unit (Unhashed Φ K) Prop where
  σ := (opened Φ ρ K).σ
  Z := EngineWire.Tosses.Hash Φ.plan
  V := EngineWire.Tosses.Hash.Ans _
  ν := hashLaw _
  first i := onLeft ((opened Φ ρ K).first i)
  host x u := (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (wire limits u.1.W x u.2.1).serve (beneath Φ ρ K u.1) u.2.2
  last a u := onLeft ((opened Φ ρ K).last a u)
/-- The solver against the PRF, the finder of a collision of the hash, and the game. -/
def prfLayer := (unrolledGame Φ ρ K).comp (plain (hashing Φ K))
def hashLayer := (unrolledGame Φ ρ K).comp (plain (finding Φ K))
def gameLayer := (prfLayer Φ ρ K).comp (plain (keying Φ K))
end Channels

/-! ## The terms -/
/-- What the tosses cost for gains `v` and `m` messages, with four steps for a message. This is the bound of `Nearby` at a chance of at most 1. -/
def tossLoss (v : Gains) (m : ℕ) : ℝ := let x := tossRoot v 128 (4 * m) (2 ^ 512) (2 ^ 512); let e := tossPlain v 128 (4 * m) (2 ^ 512) (2 ^ 512) (2 ^ 512)
  e + 2 * x * √(1 + e) + x ^ 2
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type}
section
variable (r : ℕ) (A : OnWire.Attacker M Φ)
/-- The advantages of the lattice solvers around the compiled adversary, with the engine's factor, and those against the PRF and the hash. The last two are those of `OnWire.cost`. -/
def allAdvantages : ℝ := let K := (draw (M := M)).after layout; let K' := (rest C R M).after layout; let N := naming limits (setup Γ C R)
  let B := (byPoints Φ).run A; let D := OnWire.openGame (rules r) K' A
  (trapdoorTerms N (rules r) K B - 128 * #N.cover / 2 ^ 294) + Moulin.Engine.factor r * (hidingTerms N (rules r) K B - r * 2 ^ (-135 : ℝ)) +
    (prfMany (.random K'.ν) Φ.F (EngineWire.toPrf K' D) + collision (.random K'.ν) (fun y => pure (Φ.hash y)) (EngineWire.toHash K' D))
/-- The bound, if `x` bounds the chance over ideal coins: `OnWire.total` with the new compiler, and `tossLoss` for the guesses in tosses. -/
def allTotal (v : Gains) (m : ℕ) (x : ℝ) : ℝ := allAdvantages r A + 128 * #(naming limits (setup Γ C R)).cover / 2 ^ 294 + Moulin.Engine.soundnessError r +
  Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ) + x) + 256 * m / Fintype.card Φ.Tag + tossLoss v m
/-- At most `m` messages to honest parties, as in `Bounded`. -/
def Mailed (m : ℕ) : Prop := (∀ x, (A x).Calls (· matches .begin .. | .reply .. | .pass ..) m) ∧ m ≤ (setup Γ C R).R
end
/-- Calls of the protocol's oracles and of `G`. -/
def isHashed : EngineWire.Move (rest C R M).face Φ → Bool | .base (.inl (.oracle _)) | .G _ => true | _ => false
variable (M Φ) (r : ℕ)
/-- **The layers to the ideal coins**: the compiler in either form, the engine's simulator and the translator. -/
def afterCompiler := (MoulinUnaided.Engine.Shared.simulator (F := (rest C R M).face) (naming limits _) (rules r)).comp (plain (translation M C R))
def overPoints := (byPoints Φ).comp (afterCompiler (R := R) (C := C) M r)
def overBundles := (byBundles Φ).comp (afterCompiler (R := R) (C := C) M r)
variable {M Φ} (𝒜 : Networked M Φ V) (ν : (z : Z) → PMF (V z))
/-- `q` slots with one call each in `d` layers, `h` classical calls of the same oracles, `G` among them, and `l` moves on each branch that call no oracle. -/
def AllCounts (q d h l : ℕ) : Prop :=
  𝒜.Caps (Sum.elim isHashed fun _ => true) 1 q d h ∧ ∀ x, Law.Calls (Sum.elim OnWire.isMove fun _ => false) (𝒜.tree x).skel l
/-- **The adversary over ideal coins**, and the distributions of its oracles. -/
def raised : Quantal P.scheme ((holding' ν).comp (overBundles M Φ r)).V := 𝒜.through ((holding' ν).comp (overBundles M Φ r))
def raisedLaw := ((holding' ν).comp (overBundles M Φ r)).ν
/-- `Networked.Runs` and `Networked.Spends` with `k` calls a slot. -/
def RunsWith (k : ℕ) {ι G β : Type} {RG : G → Type} (L : Surround M Φ ι RG β) (a : G → Bool) (q d : ℕ) : Prop :=
  let L' := (holding' ν).comp L
  (∀ i, Same (L.run (𝒜.plays ν) i) (aside L'.ν ((𝒜.through L').shadow i))) ∧
  (𝒜.through L').Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0
def SpendsWith (k : ℕ) {ι G β : Type} {RG : G → Type} (L : Surround M Φ ι RG β) (a : G → Bool) (q d c : ℕ) : Prop :=
  (𝒜.through ((holding' ν).comp L)).Caps (Sum.elim a fun _ => true) k q d c
variable (M Φ)
/-- A claim on each solver in `allAdvantages`. -/
def AllEach (claim : ∀ {ι G β : Type} {RG : G → Type} (_ : Surround M Φ ι RG β) (_ : G → Bool), Prop) : Prop :=
  let K := (draw (M := M)).after layout; let K' := (rest C R M).after layout; let N := naming limits (setup Γ C R)
  let lattice {ι : Type} (L : Layer _ _ _ ι Nothing Bool) := claim ((byPoints Φ).comp L) fun _ => false
  (∀ k, lattice (forTrapdoor N (rules r) K k)) ∧ (∀ i back, lattice (solving N (rules r) K i back (forCk N)) ∧
    (∀ k, lattice (solving N (rules r) K i back (forRk N k))) ∧ lattice (solving N (rules r) K i back (forUk N)) ∧
    lattice (solving N (rules r) K i back (forSk N))) ∧
  claim (prfLayer Φ (rules r) K') Sum.isLeft ∧ claim (hashLayer Φ (rules r) K') fun _ => true

/-! ## To the ideal coins -/
/-- **A forger on real messages is a forger over ideal coins**, for each adversary with gains `v` on its calls of all oracles. -/
def GainedToCoins : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r (A : OnWire.Attacker M Φ) (v : Gains) m,
  Γ.ρ ∈ rows → #C < Γ.ρ.T → Signed v → v.Bounds isHashed A → Mailed A m →
  OnWire.forgery r A ≤ allTotal r A v m (OnEngine.advantage M C ((overPoints M Φ r).run A))
/-- A claim for all protocols over the ideal coins, all channels, and all adversaries within the counts. -/
def OnAllChannels (claim : ∀ (Γ : Setting) (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (_r : ℕ) (Z : Type) (V : Z → Type)
    (_ : (z : Z) → PMF (V z)) (_ : Networked M Φ V) (_q _d _h _l : ℕ), Prop) : Prop :=
  ∀ Γ P M C R Φ r Z V ν 𝒜 q d h l, AllCounts 𝒜 q d h l → claim Γ P M C R Φ r Z V ν 𝒜 q d h l
/-- **The layers lift.** They answer a call of an oracle with no draw and no change of state, by two calls on points, of which one at most goes below, and by one call on bundles. The
adversary over ideal coins keeps slots and layers, adds `520` classical calls for a move, and makes at most two moves for a move. -/
def AllLifted : Prop := (∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r,
    (overPoints M Φ r).Profile isHashed Move.isOracle (max · 2) ∧ (overBundles M Φ r).Profile isHashed Move.isOracle (max · 1) ∧
    ∀ A x, Same ((overPoints M Φ r).run A x) ((overBundles M Φ r).run A x)) ∧
  OnAllChannels fun _ _ M _ _ Φ r _ _ ν 𝒜 q d h l => (raised r 𝒜 ν).Counts q d (h + 520 * l) (2 * l) ∧
    ∀ x, Same ((overPoints M Φ r).run (𝒜.plays ν) x) ((raised r 𝒜 ν).plays (raisedLaw (M := M) (Φ := Φ) r ν) x)
/-- **A quantum forger on real messages is one over ideal coins.** -/
def AllToCoins : Prop := OnAllChannels fun Γ _ M C _ Φ r _ _ ν 𝒜 q d h _ => ∀ m, Γ.ρ ∈ rows → #C < Γ.ρ.T → Mailed (𝒜.plays ν) m →
  OnWire.forgery r (𝒜.plays ν) ≤ allTotal r (𝒜.plays ν) (.quantum q d h) m (OnEngine.advantage M C ((raised r 𝒜 ν).plays (raisedLaw (M := M) (Φ := Φ) r ν)))
/-- **The chance of the program is the chance by Born's rule**, on tables that are drawn whole, that of `G` among them. -/
def AllPlayed : Prop := OnAllChannels fun _ P M C R Φ r _ _ ν 𝒜 q d _ _ => let L := gameLayer Φ (rules r) ((rest C R M).after layout); let L' := (holding' ν).comp L
  (∀ A, OnWire.forgery r A = (Env.random P.ν).Pr (L.run A ())) ∧ RunsWith 𝒜 ν 1 L (fun _ => true) q d ∧ Tabled (.random (both P.ν L'.ν)) (fun _ => true) ∧
  ∀ T : Mixture (.random (both P.ν L'.ν)) fun _ => true, OnWire.forgery r (𝒜.plays ν) = byBorn T (𝒜.through L') ()
/-- **Each classical adversary is a quantum one with no query.** -/
def AllCovered : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) h l,
  (∀ x, Law.Calls isHashed (A x) h ∧ Law.Calls OnWire.isMove (A x) l) → ∃ 𝒜 : Networked M Φ Nothing, 𝒜.plays (fun _ => .pure ()) = A ∧ AllCounts 𝒜 0 0 h l
/-- **The solvers of the engine and its channels keep the adversary's slots and layers**, with two calls a slot. The first lines say that the layers act as the solvers against
the PRF and the hash. A slot never calls the PRF under a hidden key. -/
def AllSolvers : Prop :=
  (∀ (G : Setup) (F : Face G) (Φ : Suite G) (α : Type) ρ (K : After F α) A,
    Same ((prfLayer Φ ρ K).run A ()) (EngineWire.toPrf K (OnWire.openGame ρ K A)) ∧
    Same ((hashLayer Φ ρ K).run A ()) (EngineWire.toHash K (OnWire.openGame ρ K A))) ∧
  OnAllChannels fun _ _ M _ _ Φ r _ _ ν 𝒜 q d _ _ => AllEach M Φ r fun L a => RunsWith 𝒜 ν 2 L a q d

/-! ## The whole game -/
section Whole
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {Φ : Suite (setup Γ C R)} {V : Z → Type}
  (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- The adversary over ideal coins, an ideal dealer and exact draws, and the distributions of its oracles. -/
def stripped := recast (unseeded C (raised r 𝒜 ν))
def strippedLaw := both (raisedLaw (M := All.model D oneKey k n Qr) (Φ := Φ) r ν) (Ora₄.law (ρ := Γ.ρ))
end Whole
/-- A claim for all routines `P` and all adversaries within the counts, with `r` runs of the engine and `m` messages to its honest parties. -/
def OnAllOracles (claim : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) (_r : ℕ) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z)) (_ : Networked (All.model P.draws oneKey k n Qr) Φ V) (_q _d _h _l _m : ℕ), Prop) : Prop :=
  ∀ Γ P oneKey k C R n Qr Φ r U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h l m, C ⊆ U.1 → AllCounts 𝒜 q d h l → Mailed (Networked.plays 𝒜 ν) m →
    claim Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m
/-- **Unforgeability with all oracles in superposition**, down to key-only forgery, and to SelfTargetMSIS with MLWE. The last line is the premise of `WholeSolvers`. -/
def AllSecure : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l); let h' := h + 520 * l
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (keyOnly (shownDeal U) B)) ∧
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (hardness U B)) ∧
  (stripped r 𝒜 ν).Counts q d h' (2 * l)
/-- **The parts joined.** The chance of a forgery by Born's rule meets the same bounds at the advantages of the circuits that `WholeSolvers` names. All advantages are read on shadows. -/
def AllAssembled : Prop := OnAllOracles fun Γ P oneKey k C R n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (gameLayer Φ (rules r) ((rest C R (All.model P.draws oneKey k n Qr)).after layout))
  let run := wholeCircuit n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ allTotal r (𝒜.plays ν) (.quantum q d h) m (joinedBound Γ C n Qr k e q d (h + 520 * l) l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **The classical calls of the engine's solvers** are those of `EngineCalls`, with two for a call of the adversary and `2¹¹` more for a move. -/
def AllCalls : Prop := OnAllOracles fun Γ _ _ k _ _ n _ Φ r _ _ _ _ ν 𝒜 q d h l _ => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 →
  AllEach _ Φ r fun L a => SpendsWith 𝒜 ν 2 L a q d (2 * h + k * 2 ^ (Γ.ρ.N + 2) + (2 ^ 22 + 2 ^ 11) * (l + 1) + 2 ^ 17 * n.Qa)

/-! ## Figures -/
/-- **The bound in numbers**, at the figures of `Sized` with `h + 520 l` classical calls. Its separate count for `G` is not used and is set to 0. The tosses cost at most `2⁻¹¹⁹` up to `2¹²⁸` queries, so the three bounds of `InFigures` stand as they are. -/
def AllSizes : Prop := (∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 96, ∀ m ≤ 2 ^ 72, tossLoss (.quantum q d h) m ≤ 1 / 2 ^ 119) ∧
  ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) n Qr r q d h l m (x : ℝ), let h' := h + 520 * l
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h' l m 0 → 0 ≤ x → InFigures q d h' (allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h' l x))
    (allAdvantages r A) (keyRoot n x) (argumentRoot n Γ.ρ.N q d h' l)
/-- **Unforgeability in numbers.** The remainder `spill` is free, and chances are those of shadows. -/
def AllInFigures : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => k = 256 → P.Meets (2⁻¹ ^ 44) → let h' := h + 520 * l
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h' l m 0 → let A := 𝒜.plays ν
  InFigures q d h' (OnWire.forgery r A) (allAdvantages r A)
    (keyRoot n (hardness U (wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h' l)

end Glaze.Game.Quantum.Tossing
