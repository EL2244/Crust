import Glaze.Game.Quantum.Statement.Whole
import Glaze.Game.Statement.InNumbers

/-! # Glaze on the engine, with seeds and samplers, against calls in superposition, with the engine's oracle `G` classical

The game is that of `Glaze/Game/Statement/All`: coins from the lattice engine on real messages, a dealer that reads its draws from seeds, and samplers in fixed point. The
adversary calls Glaze's oracles, those of the deal and oracles of its own in superposition. Its other moves are classical, and corruption is static. The compiler, the
engine's simulator and the translator of `Glaze/Game/Statement/EngineWire` answer a call of these oracles by that one call. So they are one layer (`overCoins`), which
turns the adversary into one of `Quantum/Statement/Whole` with the same slots and layers. There `Unforgeable`, `Seeds` and `Sampled` take over.

**Limits.**
* `G` gives the engine's commitments and tosses. It is a public hash, and here it is called classically, so this is not the quantum random oracle model for the whole protocol.
  The compiler fills a table at calls of `G`, reads the pieces of cheaters off it and writes tosses into it. `Statement/ShortAnswers` lifts this limit for commitments and tosses, with
  figures up to `2⁹⁶` classical calls of all oracles together, and it is not that model for the whole protocol either. The term for
  `g` calls of `G` is a classical count of collisions. The counts of these calls and of messages (`Bounded`) are asked of the program that the adversary plays.
* All else that `Glaze/Game/Statement/All` and `Glaze/Game/Statement/Whole` list as ideal stays ideal. Among these are the trusted dealer, the uniform matrix, the engine's nonces and coins,
  the hashes that derive channel keys, the common string and the names of pools, and the streams for private values. One honest approval of a message excuses a signature on it.
  Private values from streams, calls of `G` for one part, key generation and the ends at continuous or integer errors have no form against calls in superposition.
* The PRF and the hash of the channels are fixed functions at no stated instance, and only the length of tags is fixed. The adversary computes them in superposition at no count,
  and it reaches the keys of honest pairs by classical messages alone. The term for the hash reads whole replies of the model and is 1 for the specified digest if the network fills unused fields; `Quantum/OnCalls` bounds it for moves in form.
* The end problems are those of `Quantum/Statement/Whole`, and beside them `8192 + 262 r` advantages against ring-LWE and module-LWE of the engine, one against the PRF and one against
  the hash. MLWE is not at the instance of ML-DSA-65, and the eight rows with `T < N` end at grid MLWE, which is no published problem. All are assumed hard for quantum
  solvers with private random oracles on infinite domains. The advantages are read on shadows.
* The argument is at 192 bits. It voids the bound from `d q = 2¹⁹⁰` on, and at each depth from `2¹²⁵` calls of either kind on (`JoinedVoid`), where the classical claims still have content.
  Where the terms meet, the void starts earlier: at `2¹²⁴` queries in `2⁶⁴` layers (`EarlyVoid`), and near `2^94.6` at full depth. The term for digests counts classical calls too. One
  query beside `2¹¹⁰` classical calls gives `2⁻⁴³` (computed), where `InNumbers` gives `2⁻⁶³` with no query. The set for 228 bits (`Glaze/Game/Quantum/At228`) has content at `2¹²⁸` queries in `2⁶⁴` layers.
* The figures are no level of security. The key-only term is not bounded here. Each printed sum leaves out the cross term, where the other roots multiply the root of that term, and
  `2^0.56 R Qa spill`, the remainder of the heavy draws, which stands in `keyRoot` and has no cap in `Sized`. A remainder of `2⁻⁷²` voids the figures (`SpillVoid`), and plain heavy draws
  leave over 0.4. The figures hold at `spill = 2⁻²⁷²`, where `Statement/Summed` adds this term to the sum of the third line.
* No run with a deal is shown to sign or to be won in this game, where the draws come from samplers. The run of `Glaze/Game/Witness/WireSigns` signs at exact draws. The control that
  wins has no deal, and there the bound is void (`NoDealVoid`).

**Costs of the solvers.** Gates, time, memory, draws and calls of the PRF are not counted. `EngineSolvers` holds for each layer that answers a call by one call, so it says
nothing on cost but slots and layers. `EngineCalls` adds the classical calls. `d` counts layers of oracle calls alone, so the ends cannot be priced at depth `d`. By estimate
Glaze's MLWE costs about 193 bits and SelfTargetMSIS about 199. At the caps of `Sized` the solvers cost more.
* Each solver draws about `2³³` entries for a call of `G`. That is `2²¹³` at the cap of `Sized`, so the lattice terms have content
  only at fewer calls of `G`. The form of `Glaze/Game/Statement/Parted`, with one part for a call, is not lifted.
* The terms of the engine sum `8192 + 262 r` advantages, some `2⁷²` at the cap. So `2^-29.2` shows only if their mean is under `2⁻¹⁰¹`.
* The solvers in `hardness` hold the two databases of `Whole` at `2 l` moves. At `q = h = 2⁹⁶` and `l = 2⁷²` the two terms of their time pass `2²⁰⁰` and `2²⁰⁶` steps by the proved count
  (`Stores`), and they are `2¹⁹⁴` and `2²⁰³` by `digestReads`. With no call of the adversary the second is still `2²⁰⁶`, or `2^194.8` at 20 parties. The solvers also make some `2¹⁰⁶` measurements, at a
  depth that no claim bounds, and as many classical calls. So at the caps the ends have content only if memory that is read in superposition is cheap.
* At `q = d = h = 2⁶⁴`, `l = 2⁴⁰`, `g = 2¹⁰⁰` and `r = 2³²` these prices stay under `2¹⁴³`, and the first line of `InFigures` gives `2^-60.6` beside `2⁴⁰` advantages of the engine (computed). -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided (EngineWire.Desk EngineWire.Tables EngineWire.Parties EngineWire.Named EngineWire.Handle EngineWire.Input EngineWire.Name EngineWire.Move
  EngineWire.Move.Reply EngineWire.below EngineWire.toPrf EngineWire.toHash EngineWire.Tosses.State)
open MoulinUnaided.EngineWire (Suite naming wire compiling constants Bounded)
open MoulinUnaided.Engine.Shared (forTrapdoor solving forCk forRk forUk forSk)
open OnWire (limits desk)

/-! ## The channels as code around an adversary -/
section Channels
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type}
/-- The replies to the moves on real messages. -/
abbrev Heard (F : Face G) (Φ : Suite G) := EngineWire.Move.Reply (F := F) (Γ := Φ)
/-- The code of `OnWire.compile`. -/
def compiler : _root_.Quantum.Code (F.I × Crs G) (Heard F Φ) α (F.I × Crs (naming limits G).N) (Moulin.Engine.Move.Reply (F := F)) α where
  σ := Crs (naming limits G).N × EngineWire.Desk G × (ℕ → Option ℕ) × EngineWire.Tables Φ
  first x := let s := (naming limits G).str x.2 ⟨.make 0⟩
    pure ((x.1, s), x.2, desk s, fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  host x u := (fun r => (r.1.1, u.1, r.1.2, r.2)) <$>
    (wire limits ((naming limits G).str u.1 ⟨.make 0⟩).W x u.2.1).serve (compiling limits u.1) u.2.2
  last a _ := pure a
variable (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- The oracles of the protocol, and the streams of honest pairs at inputs before the hash (`Unhashed`) or after it (`Hashed`). -/
abbrev Unhashed : K.Z ⊕ EngineWire.Handle G × EngineWire.Input G (Moulin.Engine.Digest G) (EngineWire.Name G) → Type := Two K.V fun _ => Φ.Tag × Moulin.Engine.Dealt
abbrev Hashed : K.Z ⊕ EngineWire.Handle G × EngineWire.Input G Moulin.Engine.Piece Moulin.Engine.Piece → Type := Two K.V fun _ => Φ.Tag × Moulin.Engine.Dealt
/-- The code of `OnWire.openGame`. -/
def opened : _root_.Quantum.Code (F.I × Crs G) (Heard F Φ) α Unit (Unhashed Φ K) Prop where
  σ := Crs G × EngineWire.Desk G × (EngineWire.Parties G × K.σ) × EngineWire.Named Φ × EngineWire.Tosses.State Φ.plan
  first _ := do
    let s ← constants; let y ← K.init.via fun y => .ask (.inl y) .ret
    pure ((y.1, s), s, desk s, (⟨[], [], 0⟩, y.2), fun _ _ _ => default, .init _)
  host x u := (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (wire limits u.1.W x u.2.1).serve (EngineWire.below ρ u.1 K) u.2.2
  last a u := (· = true) <$> (K.last a u.2.2.1.2).via fun y => .ask (.inl y) .ret
/-- The code of `toPrf`, of the keys of honest pairs and of `toHash`. -/
def hashing : _root_.Quantum.Code Unit (Unhashed Φ K) Prop Unit (Hashed Φ K) Prop where
  σ := Unit
  first _ := pure ((), ())
  host | .inl y, u => .ask (.inl y) fun v => .ret (v, u) | .inr y, u => .ask (.inr (y.1, Φ.hashed y.2)) fun v => .ret (v, u)
  last a _ := pure a
def keying : _root_.Quantum.Code Unit (Hashed Φ K) Prop Unit K.V Prop := ⟨_, fun _ => pure ((), fun _ => none), underKeys Φ.F, fun a _ => pure a⟩
def finding : let X := (EngineWire.Name G ⊕ Moulin.Engine.Piece × Moulin.Engine.Common G) ⊕ Moulin.Engine.Common G
    _root_.Quantum.Code Unit (Unhashed Φ K) Prop Unit K.V (X × X) where
  σ := _
  first _ := pure ((), fun _ => none)
  host := keeps fun _ => Common.unif _
  last _ T := let Met y := ∃ x, T x ≠ none ∧ Φ.Hashes y x.2; let y₀ := .inr ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
    pure (if h : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Φ.hash p.1 = Φ.hash p.2 then h.choose else (y₀, y₀))
/-- The solver against the PRF, the finder of a collision of the hash, and the game. -/
def prfSolver := (plain (opened Φ ρ K)).comp (plain (hashing Φ K))
def hashSolver := (plain (opened Φ ρ K)).comp (plain (finding Φ K))
def wireGame := (prfSolver Φ ρ K).comp (plain (keying Φ K))
end Channels

/-! ## The adversary and the layer -/
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R)) {Z : Type} (V : Z → Type)
/-- An adversary on real messages, with registers and with oracles `Z` of its own. -/
abbrev Networked := Attacker ((rest C R M).I × Crs (setup Γ C R)) (EngineWire.Move (rest C R M).face Φ ⊕ Z)
  (Two (Heard (rest C R M).face Φ) V) (Forgery (types Γ))
/-- A layer around the programs that the game on real messages takes. -/
abbrev Surround (ι : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Layer ((rest C R M).I × Crs (setup Γ C R)) (Heard (rest C R M).face Φ) (Forgery (types Γ)) ι RG β
variable {M Φ V} (𝒜 : Networked M Φ V) (ν : (z : Z) → PMF (V z))
/-- The program that the game sees. -/
def Networked.plays : OnWire.Attacker M Φ := fun x => aside ν (𝒜.shadow x)
/-- `q` slots with one call each in `d` layers, `h` classical calls of the same oracles, and `l` moves on each branch that call no oracle. Calls of `G` are classical, and
they count in none of these numbers. -/
def Networked.Counts (q d h l : ℕ) : Prop :=
  𝒜.Caps (Sum.elim OnWire.isOracle fun _ => true) 1 q d h ∧ ∀ x, Law.Calls (Sum.elim OnWire.isMove fun _ => false) (𝒜.tree x).skel l
variable (M Φ) (r : ℕ)
/-- The code of `OnEngine.translate`. -/
def translation (C : Finset (Party Γ.ρ)) (R : ℕ) : _root_.Quantum.Code (rest C R M).I (rest C R M).Reply (Forgery (types Γ))
    ((types Γ).Pub × (Party Γ.ρ → Option P.scheme.State)) (Move.Reply (S := P.scheme)) (Forgery (types Γ)) :=
  ⟨_, fun i => pure (i, []), OnEngine.translator, fun a _ => pure a⟩
/-- **The layer to the ideal coins**: the compiler, the engine's simulator and the translator. It has no oracle of its own. -/
def overCoins := (plain (compiler Φ)).comp
  ((MoulinUnaided.Engine.Shared.simulator (F := (rest C R M).face) (naming limits _) (rules r)).comp (plain (translation M C R)))
variable {M Φ}
/-- **The adversary over ideal coins**, and the distributions of its oracles. -/
def Networked.lifted : Quantal P.scheme ((holding' ν).comp (overCoins M Φ r)).V := 𝒜.through ((holding' ν).comp (overCoins M Φ r))
def liftedLaw := ((holding' ν).comp (overCoins M Φ r)).ν
/-- The layer `L` around the adversary is a circuit with its registers, operations, slots and layers. A slot makes at most one call, of a private oracle or of an oracle that
`a` marks. -/
def Networked.Runs {ι G β : Type} {RG : G → Type} (L : Surround M Φ ι RG β) (a : G → Bool) (q d : ℕ) : Prop :=
  let L' := (holding' ν).comp L
  (∀ i, Same (L.run (𝒜.plays ν) i) (aside L'.ν ((𝒜.through L').shadow i))) ∧
  (𝒜.through L').Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · 1) q d 0
/-- The same counts, with at most `c` classical calls of these oracles on each branch. -/
def Networked.Spends {ι G β : Type} {RG : G → Type} (L : Surround M Φ ι RG β) (a : G → Bool) (q d c : ℕ) : Prop :=
  (𝒜.through ((holding' ν).comp L)).Caps (Sum.elim a fun _ => true) 1 q d c
variable (M Φ)
/-- A claim on each solver in `OnWire.total`. Each is a layer, with the mark of the calls below it that a slot may make. -/
def EachSolver (claim : ∀ {ι G β : Type} {RG : G → Type} (_ : Surround M Φ ι RG β) (_ : G → Bool), Prop) : Prop :=
  let K := (draw (M := M)).after layout; let K' := (rest C R M).after layout; let N := naming limits (setup Γ C R)
  let lattice {ι : Type} (L : Layer _ _ _ ι Nothing Bool) := claim ((plain (compiler Φ)).comp L) fun _ => false
  (∀ k, lattice (forTrapdoor N (rules r) K k)) ∧ (∀ i back, lattice (solving N (rules r) K i back (forCk N)) ∧
    (∀ k, lattice (solving N (rules r) K i back (forRk N k))) ∧ lattice (solving N (rules r) K i back (forUk N)) ∧
    lattice (solving N (rules r) K i back (forSk N))) ∧
  claim (prfSolver Φ (rules r) K') Sum.isLeft ∧ claim (hashSolver Φ (rules r) K') fun _ => true

/-! ## To the ideal coins -/
/-- A claim for all protocols over the ideal coins, all channels, and all adversaries within the counts. -/
def OnChannels (claim : ∀ (Γ : Setting) (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (_r : ℕ) (Z : Type) (V : Z → Type)
    (_ : (z : Z) → PMF (V z)) (_ : Networked M Φ V) (_q _d _h _l : ℕ), Prop) : Prop :=
  ∀ Γ P M C R Φ r Z V ν 𝒜 q d h l, Networked.Counts 𝒜 q d h l → claim Γ P M C R Φ r Z V ν 𝒜 q d h l
/-- **The layer is the reduction of `Statement/EngineWire`, and it lifts.** It answers a call of an oracle by one call, with no draw and no change of state. The adversary
over ideal coins keeps slots, layers and classical calls, on dead branches too, and makes at most two moves for a move. -/
def Lifted : Prop := (∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r, (overCoins M Φ r).run = OnWire.reduce r ∧
    Law.Pointwise OnWire.isOracle (onBelow Move.isOracle) 1 (overCoins M Φ r).host) ∧
  OnChannels fun _ _ M _ _ Φ r _ _ ν 𝒜 q d h l => (𝒜.lifted ν r).Counts q d h (2 * l) ∧
    ∀ x, Same (OnWire.reduce r (𝒜.plays ν) x) ((𝒜.lifted ν r).plays (liftedLaw (M := M) (Φ := Φ) ν r) x)
/-- **A quantum forger on real messages is one over ideal coins**, but for the terms of the engine and of its channels. -/
def ToCoins : Prop := OnChannels fun Γ _ M C _ Φ r _ _ ν 𝒜 _ _ _ _ => ∀ m g, Γ.ρ ∈ rows → #C < Γ.ρ.T → Bounded (𝒜.plays ν) m g →
  OnWire.forgery r (𝒜.plays ν) ≤ OnWire.total r (𝒜.plays ν) m g (OnEngine.advantage M C ((𝒜.lifted ν r).plays (liftedLaw (M := M) (Φ := Φ) ν r)))
/-- **The chance of the program is the chance by Born's rule**, on tables that are drawn whole. -/
def WirePlayed : Prop := OnChannels fun _ P M C R Φ r _ _ ν 𝒜 q d _ _ => let L := wireGame Φ (rules r) ((rest C R M).after layout); let L' := (holding' ν).comp L
  (∀ A, OnWire.forgery r A = (Env.random P.ν).Pr (L.run A ())) ∧ 𝒜.Runs ν L (fun _ => true) q d ∧ Tabled (.random (both P.ν L'.ν)) (fun _ => true) ∧
  ∀ T : Mixture (.random (both P.ν L'.ν)) fun _ => true, OnWire.forgery r (𝒜.plays ν) = (∫⁻ ω, ∑' s, (T.part ω).start s *
    ((𝒜.through L').tree ()).form (T.part ω).answer (_root_.Quantum.value (T.part ω).answer) (fun y => if y.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **Each classical adversary is a quantum one with no query.** -/
def WireCovers : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) h l,
  OnWire.Counted A h (2 * l) → ∃ 𝒜 : Networked M Φ Nothing, 𝒜.plays (fun _ => .pure ()) = A ∧ 𝒜.Counts 0 0 h l
/-- **The solvers of the engine and its channels keep the adversary's slots and layers.** The first lines say that the layers are the solvers in `OnWire.total`. A slot never
calls the PRF under a hidden key. -/
def EngineSolvers : Prop :=
  (∀ (G : Setup) (F : Face G) (Φ : Suite G) (α : Type) ρ (K : After F α) A,
    (∀ (ι : Type) (L : Layer _ _ α ι Nothing Bool), ((plain (compiler Φ)).comp L).run A = L.run (OnWire.compile A)) ∧
    (prfSolver Φ ρ K).run A () = EngineWire.toPrf K (OnWire.openGame ρ K A) ∧
    (hashSolver Φ ρ K).run A () = EngineWire.toHash K (OnWire.openGame ρ K A)) ∧
  OnChannels fun _ _ M _ _ Φ r _ _ ν 𝒜 q d _ _ => EachSolver M Φ r fun L a => 𝒜.Runs ν L a q d

/-! ## The whole game -/
section Whole
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {Φ : Suite (setup Γ C R)} {V : Z → Type}
  (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- The adversary over ideal coins, an ideal dealer and exact draws, and the distributions of its oracles. -/
def Networked.bared := recast (unseeded C (𝒜.lifted ν r))
def baredLaw := both (liftedLaw (M := All.model D oneKey k n Qr) (Φ := Φ) ν r) (Ora₄.law (ρ := Γ.ρ))
end Whole
/-- The bound over ideal coins, for `k` deals and the bound `e` on the centres, at the advantage `x` of the key-only forger. -/
def joinedBound (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr k : ℕ) (e : ℝ) (q d h l : ℕ) (x : ℝ) : ℝ :=
  (√(redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x) + seedPlain n.R h k Γ.ρ.N) +
    seedRoot q d k) ^ 2
/-- A claim for all routines `P` and all adversaries within the counts, with `r` runs of the engine, `m` messages to its honest parties and `g` calls of `G`. -/
def OnAll (claim : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) (_r : ℕ) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z)) (_ : Networked (All.model P.draws oneKey k n Qr) Φ V) (_q _d _h _l _m _g : ℕ), Prop) : Prop :=
  ∀ Γ P oneKey k C R n Qr Φ r U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h l m g, C ⊆ U.1 → Networked.Counts 𝒜 q d h l → Bounded (𝒜.plays ν) m g →
    claim Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m g
/-- **Unforgeability with classical calls of `G`**, down to key-only forgery, and to SelfTargetMSIS with MLWE. The last line is the premise of `WholeSolvers`. -/
def Secure : Prop := OnAll fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m g => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (𝒜.bared r ν) (2 * l)
  OnWire.forgery r A ≤ OnWire.total r A m g (joinedBound Γ C n Qr k e q d h l (keyOnly (shownDeal U) B)) ∧
  OnWire.forgery r A ≤ OnWire.total r A m g (joinedBound Γ C n Qr k e q d h l (hardness U B)) ∧
  (𝒜.bared r ν).Counts q d h (2 * l)
/-- **The parts joined.** The chance of a forgery by Born's rule meets the same bounds at the advantages of the circuits that `WholeSolvers` names. All advantages are read on shadows. -/
def JoinedAssembled : Prop := OnAll fun Γ P oneKey k C R n Qr Φ r U j _ _ ν 𝒜 q d h l m g => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (wireGame Φ (rules r) ((rest C R (All.model P.draws oneKey k n Qr)).after layout))
  let run := wholeCircuit n Qr C U j (baredLaw (Φ := Φ) r ν) (𝒜.bared r ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ OnWire.total r (𝒜.plays ν) m g (joinedBound Γ C n Qr k e q d h l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **The classical calls of the engine's solvers** are those of the adversary, the dealer, the honest steps and one verification. Calls of the PRF are not counted. -/
def EngineCalls : Prop := OnAll fun Γ _ _ k _ _ n _ Φ r _ _ _ _ ν 𝒜 q d h l _ _ => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 →
  EachSolver _ Φ r fun L a => 𝒜.Spends ν L a q d (h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (l + 1) + 2 ^ 17 * n.Qa)

/-! ## Figures -/
/-- The figures of the proof, `R ≤ 3`, `2⁶⁴` layers and answered blocks, `2⁹⁶` classical calls, `2⁷²` moves, attempts and messages, `2⁶⁴` runs and first steps
of pools, `2¹⁸⁰` calls of `G` and tags of 256 bits.
The remainder `spill` has no cap. -/
structure Sized (Γ : Setting) (n : Numbers) (tags Qr r d h l m g : ℕ) : Prop where
  specified : Γ.Specified n ∧ n.R ≤ 3 ∧ tags = 2 ^ 256
  counts : Qr ≤ 2 ^ 64 ∧ r ≤ 2 ^ 64 ∧ d ≤ 2 ^ 64 ∧ h ≤ 2 ^ 96 ∧ l ≤ 2 ^ 72 ∧ m ≤ 2 ^ 72 ∧ g ≤ 2 ^ 180
/-- The root of the key-only term with its factor, the root of the argument's terms, and a bound on the sum of all roots but the first. -/
def keyRoot (n : Numbers) (x : ℝ) : ℝ := √(2 ^ (0.56 : ℝ) * n.R * (x + n.Qa * n.spill + 2⁻¹ ^ 180))
def argumentRoot (n : Numbers) (N q d h l : ℕ) : ℝ :=
  1.027 * (proofRoot q d h (2 ^ 6 * l) (N * n.Qa) + √(proofPlain q d h (2 ^ 6 * l) (N * n.Qa))) ^ (1 - 1 / 16384 : ℝ)
def otherRoots (q d h : ℕ) : ℝ := let s : ℝ := q + h + 2 ^ 89
  2.7 * √(d * q) / 2 ^ 96 + 80 * s * √s / 2 ^ 192 + s / 2 ^ 133 + 3 * √q / 2 ^ 96 + 0.42 / 2 ^ 32
/-- Three bounds on `p` in the form of `Quantum.Reading`, where `s` sums the advantages against the engine and its channels, `y` is the root of the key-only term and `a` that of the argument.
The sums below leave out the cross term with `y` and the remainder `spill` inside `y`. From `q = 2¹²⁵` on all three lines are trivial (`FiguresEmpty`), and in `2⁶⁴` layers they have content
only below `2¹²⁴` queries.
* The first follows the counts. Its terms that are no advantages come to `2^-65.1` with no query, `2^-60.6` at `q = d = 2⁶⁴` and `2^-29.1` at `2⁹⁶` queries in `2⁶⁴` layers. It is
  void from `q + h = 2¹²⁴` on.
* The second is a split. Its figure `2^-51.4` sums squares and plain terms beside the argument, and it is sized for the cap, where `a` passes 1. The cross term with `a` is larger:
  `2^-39.3` at `2⁹⁶` queries in `2⁶⁴` layers (computed), and at least `2⁻²⁵` at the cap (`SplitCross`).
* The third prints the sum of the terms beside `s` and `y` up to `2⁹⁶` queries in `2⁶⁴` layers, where the argument leads. -/
def InFigures (q d h : ℕ) (p s y a : ℝ) : Prop :=
  (q ≤ 2 ^ 128 → p ≤ s + 1.0003 * (y + otherRoots q d h) ^ 2 + 1.001 / 2 ^ 66) ∧
  (q ≤ 2 ^ 128 → p ≤ s + 1.0003 * ((y + a) ^ 2 + 2 * (77 / 2 ^ 32) * (y + a)) + 2 ^ (-51.4 : ℝ)) ∧
  (q ≤ 2 ^ 96 → p ≤ s + 1.0003 * (y ^ 2 + 2 * (1.32 / 2 ^ 15) * y) + 2 ^ (-29.2 : ℝ))
/-- **The bound in numbers**, at 256 deals and the precision of Table 9 of proofs/glaze.md. -/
def JoinedSizes : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) n Qr r q d h l m g (x : ℝ),
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h l m g → 0 ≤ x → InFigures q d h (OnWire.total r A m g (joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x))
    (engineAdvantages r A m g) (keyRoot n x) (argumentRoot n Γ.ρ.N q d h l)
/-- **Where the bound is void**: from `d q = 2¹⁹⁰` on, and at each depth from `2¹²⁵` calls of either kind on. There `Secure` holds for no reason. -/
def JoinedVoid : Prop := ∀ Γ C n Qr k e q d h l x, (2 ^ 190 ≤ d * q ∨ 2 ^ 125 ≤ q + h → 1 ≤ argumentRoot n Γ.ρ.N q d h l) ∧
  (2 ^ 190 ≤ d * q → 1 ≤ n.R → 1 ≤ joinedBound Γ C n Qr k e q d h l x) ∧
  (2 ^ 125 ≤ q + h → Γ.Fits n → 0 ≤ x → 1 ≤ joinedBound Γ C n Qr k e q d h l x)
/-- **Unforgeability in numbers.** `Sized` leaves dealer, rotation and heavy draws free within the figures. The setting of `Glaze/Game/Statement/Closed` meets it. Chances are those of shadows. -/
def SecureInFigures : Prop := OnAll fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m g => k = 256 → P.Meets (2⁻¹ ^ 44) →
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h l m g → let A := 𝒜.plays ν
  InFigures q d h (OnWire.forgery r A) (engineAdvantages r A m g)
    (keyRoot n (hardness U (wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (𝒜.bared r ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h l)

end Glaze.Game.Quantum
