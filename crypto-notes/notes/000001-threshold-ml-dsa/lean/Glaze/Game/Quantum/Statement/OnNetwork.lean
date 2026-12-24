import Glaze.Game.Quantum.Statement.Joined

/-! # Glaze on the engine's own network, with seeds and samplers, against calls in superposition

The join of `Statement/Joined`, on the network of `Glaze/Game/Statement/Engine`. There the channels, echoes, tosses and reference string of the engine are ideal, so the engine has no
hash. The random oracles of the game are Glaze's and those of the deal, and the adversary calls each of them, and oracles of its own, in superposition (`NetPlayed`). Its other moves
are classical, and corruption is static. The engine's simulator and the translator answer a call of an oracle by that one call. So they are one layer (`netLayer`), which turns the
adversary into one of `Statement/Whole` with the same counts.

**Limits.**
* No random oracle is left classical because the parts of the engine that need a hash are ideal here. That real messages give channels, echoes and tosses is shown for
  classical calls of the engine's oracle `G` in `Statement/Joined`, and for its calls in superposition in `Statement/ShortAnswers`. The hashes that derive channel keys, the reference string and the names
  of pools are in no claim. So this is not the quantum random oracle model for the whole protocol either.
  That no hash is kept classical holds by the construction of the network's host (`Moulin/Engine/Network`), which draws only in honest steps, tosses and the functionality. No clause
  states it: `IsEmpty L.Z` also holds for the game of `Statement/Joined`, which keeps `G` in its state.
* All else that `Glaze/Game/Statement/Engine`, `All` and `Whole` list as ideal stays ideal. Among them are the trusted dealer with one key, listed sets of `T` signers, one uniform escrow
  matrix for each party, the store of honest shares, names of pools that serve once, oracles that answer with exact Gaussian draws, and uniform masks and words of samplers, with no
  streams for private values. The adversary names the pad of the key step. One honest approval of a message excuses a signature on it. The caps on attempts, answered blocks, first
  steps of pools and runs are refusals by a log over all parties, which no party keeps. Private values from streams, key generation and the ends at continuous or integer errors
  have no form against calls in superposition.
* The end problems are those of `Whole`, and ring-LWE and module-LWE of the engine. MLWE is not at the instance of ML-DSA-65, and the eight rows with `T < N` end at grid MLWE, which is no
  published problem. All are assumed hard for quantum solvers with private random oracles on infinite domains. The advantages are read on shadows.
* The bound is `joinedBound`, with the argument at 192 bits. It is void from `d q = 2¹⁹⁰` on, and at each depth from `2¹²⁵` calls of either kind on (`JoinedVoid`), where the
  classical claims still have content. Where the terms meet, the void starts earlier: near `2^123.7` queries in `2⁶⁴` layers, `2^124.5` calls in one layer and `2^94.6` queries at full depth
  (computed). The set for 228 bits (`Glaze/Game/Quantum/At228`) has content at `2¹²⁸` queries in `2⁶⁴` layers. At `l` the bound is that for `2 l` moves over ideal coins, so the
  adversary of `OnNetAll` makes up to `2 l` moves.
* The figures are those of `InFigures`: `2^-65.1` with no query, `2^-60.6` at `q = d = 2⁶⁴` and `2^-29.2` up to `2⁹⁶` queries in `2⁶⁴` layers, each with up to `2⁹⁶` classical calls,
  `2⁷³` moves, `2⁷²` attempts, `2⁶⁴` answered blocks, runs and first steps of pools, and 256 deals at `R ≤ 3`.
* The figures are no level of security. The key-only term is not bounded here. Each printed sum leaves out the cross term with its root and `2^0.56 R Qa spill`, the remainder of the
  heavy draws, which has no cap in `NetSized`. A remainder of `2⁻⁷²` voids the figures. They hold at `spill = 2⁻²⁷²`, where `Statement/Summed` adds this term to the sum.
* `Witness/OnNetwork` shows an honest run that signs with exact draws in place of the samplers, with no rate and no corrupt party. This is no case of `OnNetAll`, so no run is shown
  to sign in the game of `NetSecure`. The control that wins has no deal, and there the bound is void (`NoDealVoid`).

**Costs of the solvers.** Gates, time, memory and draws are not counted. `NetSolvers` speaks of slots and layers, and `NetCalls` adds the classical calls. `d` counts layers of
oracle calls alone, and one call of a slot can ask for a whole deal. The terms of the engine sum
`32 N + 2 r (H + 3)` advantages for `H` honest parties, up to `2^69.6` at the cap, so `2^-29.2` shows only if their mean is near `2⁻⁹⁹`. Their solvers run the dealer, the samplers and the honest
parties. The solvers in `hardness` run the engine's simulator and hold the two databases of `Whole`. At the caps these cost about `2²⁰⁶` steps by the proved count (`Stores`), or
`2^194.8` and more by `digestReads` at 20 parties, with no query too. By estimate Glaze's MLWE costs about 193 bits and SelfTargetMSIS about 199. So at the caps the ends have content only if memory that
is read in superposition is cheap. `Statement/Joined` gives smaller counts at which the solvers cost less. -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open Finset hiding image
open Moulin.Engine (Crs forCk forRk forUk forSk)

/-- A game as code on its random oracles. -/
def unveiled {I Q α : Type} {R : Q → Type} (G : Common.Game I R α) : _root_.Quantum.Code I R α Unit G.V Prop :=
  ⟨G.σ, fun _ => Hop.raise (G.first ()), fun x s => Hop.raise (G.host x s), fun a s => (· = true) <$> Hop.raise (G.last a s)⟩

/-! ## The adversary and the layer -/
variable {Γ : Setting} {P : Above Γ} (C : Finset (Party Γ.ρ)) (R : ℕ) (M : Model P.scheme) {Z : Type} (V : Z → Type)
/-- An adversary on the engine's network, with registers and with oracles `Z` of its own. -/
abbrev Netted := Attacker ((rest C R M).I × Crs (setup Γ C R)) (Moulin.Engine.Move (rest C R M).face ⊕ Z)
  (Two (Moulin.Engine.Move.Reply (F := (rest C R M).face)) V) (Forgery (types Γ))
/-- A layer around the programs that the game on the network takes. -/
abbrev NetSurround (ι : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Layer ((rest C R M).I × Crs (setup Γ C R)) (Moulin.Engine.Move.Reply (F := (rest C R M).face)) (Forgery (types Γ)) ι RG β
variable (r : ℕ)
/-- **The layer to the ideal coins**: the engine's simulator and the translator. It has no oracle of its own. -/
def netLayer := (Moulin.Engine.simulator (F := (rest C R M).face) (rules r)).comp (plain (translation M C R))
/-- The real game. -/
def netGame := plain (unveiled (((rest C R M).after layout).real (rules r)))
/-- A claim on each solver in `OnEngine.total`. Each is a layer with nothing below it. -/
def EachNetSolver (claim : ∀ {ι : Type} (_ : NetSurround C R M ι Nothing Bool), Prop) : Prop := let K := (draw (M := M)).after layout
  (∀ k, claim (K.forTrapdoor (rules r) k)) ∧ ∀ i back, claim (K.solving (rules r) i back forCk) ∧ (∀ j, claim (K.solving (rules r) i back (forRk j))) ∧
    claim (K.solving (rules r) i back forUk) ∧ claim (K.solving (rules r) i back forSk)
variable {C R M V} (𝒜 : Netted C R M V) (ν : (z : Z) → PMF (V z))
/-- The program that the game sees. -/
def Netted.plays : OnEngine.Attacker C R M := fun x => aside ν (𝒜.shadow x)
/-- `q` slots with one call each in `d` layers, `h` classical calls of oracles, and `l` other moves on each branch. -/
def Netted.Counts (q d h l : ℕ) : Prop := let o := Sum.elim OnEngine.isOracle fun _ : Z => true
  𝒜.Caps o 1 q d h ∧ ∀ x, Law.Calls (!o ·) (𝒜.tree x).skel l
/-- **The adversary over ideal coins**, and the distributions of its oracles. -/
def Netted.lifted : Quantal P.scheme ((holding' ν).comp (netLayer C R M r)).V := 𝒜.through ((holding' ν).comp (netLayer C R M r))
def Netted.liftedLaw (_ : Netted C R M V) := ((holding' ν).comp (netLayer C R M r)).ν
/-- The layer `L` around the adversary is a circuit with its registers, operations, slots and layers, and a slot makes at most one call. -/
def Netted.Runs {ι G β : Type} {RG : G → Type} (L : NetSurround C R M ι RG β) (q d : ℕ) : Prop := let L' := (holding' ν).comp L
  (∀ i, Same (L.run (𝒜.plays ν) i) (aside L'.ν ((𝒜.through L').shadow i))) ∧ (𝒜.through L').Meets (fun _ => false) (Law.Plain (fun _ => true) · 1) q d 0
/-- The advantages in `OnEngine.total`. Each bracket is a term less its part that is no advantage. -/
def netAdvantages (A : OnEngine.Attacker C R M) : ℝ := let K := (draw (M := M)).after layout
  (K.trapdoorTerms (rules r) A - Γ.ρ.N / 2 ^ 294) + Moulin.Engine.factor r * (K.hidingTerms (rules r) A - r * 2 ^ (-135 : ℝ))

/-! ## To the ideal coins -/
/-- A claim for all protocols over the ideal coins and all adversaries within the counts. -/
def OnNet (claim : ∀ (Γ : Setting) (P : Above Γ) C R (M : Model P.scheme) (_r : ℕ) (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z)) (_ : Netted C R M V)
    (_q _d _h _l : ℕ), Prop) : Prop :=
  ∀ Γ P C R M r Z V ν 𝒜 q d h l, Netted.Counts 𝒜 q d h l → claim Γ P C R M r Z V ν 𝒜 q d h l
/-- **The layer is the reduction of `Glaze/Game/Statement/Engine`, and it lifts.** It answers a call of an oracle by one call, with no draw and no change of state. The adversary over
ideal coins keeps all four counts, on dead branches too. -/
def NetLifted : Prop := (∀ Γ (P : Above Γ) C R (M : Model P.scheme) r, (netLayer C R M r).run = OnEngine.reduce r ∧
    Law.Pointwise OnEngine.isOracle (onBelow Move.isOracle) 1 (netLayer C R M r).host) ∧
  OnNet fun _ _ _ _ _ r _ _ ν 𝒜 q d h l => (𝒜.lifted r ν).Counts q d h l ∧ ∀ x, Same (OnEngine.reduce r (𝒜.plays ν) x) ((𝒜.lifted r ν).plays (𝒜.liftedLaw r ν) x)
/-- **A quantum forger on the network is one over ideal coins**, but for the engine's terms and factor. -/
def NetToCoins : Prop := OnNet fun Γ _ C _ M r _ _ ν 𝒜 _ _ _ _ => Γ.ρ ∈ rows → #C < Γ.ρ.T →
  OnEngine.forgery r (𝒜.plays ν) ≤ OnEngine.total r (𝒜.plays ν) (OnEngine.advantage M C ((𝒜.lifted r ν).plays (𝒜.liftedLaw r ν)))
/-- **The game and Born's rule.** The game is code on the protocol's oracles with no private oracle, which holds for all such code, and a slot may call each of them. On tables that are drawn whole, the chance of the
program is the chance by Born's rule. -/
def NetPlayed : Prop := (∀ Γ (P : Above Γ) C R (M : Model P.scheme) r, let L := netGame C R M r
    (∀ A, OnEngine.forgery r A = (Env.random P.ν).Pr (L.run A ())) ∧ IsEmpty L.Z ∧
    ∀ (z : P.O) s, OnEngine.isOracle (M := M) (C := C) (R := R) (.base (.inl (.oracle z))) ∧
      L.host (.base (.inl (.oracle z))) s = .ask (.inl z) fun v : P.RO z => .ret (some v, s)) ∧
  OnNet fun _ P C R M r _ _ ν 𝒜 q d _ _ => let L := (holding' ν).comp (netGame C R M r)
    𝒜.Runs ν (netGame C R M r) q d ∧ Tabled (.random (both P.ν L.ν)) (fun _ => true) ∧
    ∀ T : Mixture (.random (both P.ν L.ν)) fun _ => true, OnEngine.forgery r (𝒜.plays ν) = byBorn T (𝒜.through L) ()
/-- **Each classical adversary is a quantum one with no query.** -/
def NetCovers : Prop := ∀ Γ (P : Above Γ) C R (M : Model P.scheme) (A : OnEngine.Attacker C R M) h l,
  OnEngine.Counted A h l → ∃ 𝒜 : Netted C R M Nothing, 𝒜.plays (fun _ => .pure ()) = A ∧ 𝒜.Counts 0 0 h l
/-- **The engine's solvers keep the adversary's slots and layers.** They hold the protocol's oracles as private ones. -/
def NetSolvers : Prop := OnNet fun _ _ C R M r _ _ ν 𝒜 q d _ _ => EachNetSolver C R M r fun L => 𝒜.Runs ν L q d

/-! ## The whole game -/
section Whole
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} (𝒜 : Netted C R (All.model D oneKey k n Qr) V)
/-- The adversary over ideal coins, an ideal dealer and exact draws, and the distributions of its oracles. -/
def Netted.bared := recast (unseeded C (𝒜.lifted r ν))
def Netted.baredLaw := both (𝒜.liftedLaw r ν) (Ora₄.law (ρ := Γ.ρ))
end Whole
/-- A claim for all routines `P` and all adversaries with `2 l` moves, at `k` deals and `r` runs of the engine. -/
def OnNetAll (claim : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (_r : ℕ) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ) (Z : Type) (V : Z → Type)
    (_ : (z : Z) → PMF (V z)) (_ : Netted C R (All.model P.draws oneKey k n Qr) V) (_q _d _h _l : ℕ), Prop) : Prop :=
  ∀ Γ P oneKey k C R n Qr r U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h l, C ⊆ U.1 → Netted.Counts 𝒜 q d h (2 * l) →
    claim Γ P oneKey k C R n Qr r U j Z V ν 𝒜 q d h l
/-- **Unforgeability on the network**, down to key-only forgery, and to SelfTargetMSIS with MLWE. The last line is the premise of `WholeSolvers`. -/
def NetSecure : Prop := OnNetAll fun Γ P _ k C _ n Qr r U j _ _ ν 𝒜 q d h l => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (𝒜.baredLaw r ν) (𝒜.bared r ν) (2 * l)
  OnEngine.forgery r A ≤ OnEngine.total r A (joinedBound Γ C n Qr k e q d h l (keyOnly (shownDeal U) B)) ∧
  OnEngine.forgery r A ≤ OnEngine.total r A (joinedBound Γ C n Qr k e q d h l (hardness U B)) ∧
  (𝒜.bared r ν).Counts q d h (2 * l)
/-- **The parts joined.** The chance of a forgery by Born's rule meets the same bounds at the advantages of the circuits that `WholeSolvers` names. All advantages are read on shadows. -/
def NetAssembled : Prop := OnNetAll fun Γ P oneKey k C R n Qr r U j _ _ ν 𝒜 q d h l => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (netGame C R (All.model P.draws oneKey k n Qr) r)
  let run := wholeCircuit n Qr C U j (𝒜.baredLaw r ν) (𝒜.bared r ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ OnEngine.total r (𝒜.plays ν) (joinedBound Γ C n Qr k e q d h l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **The classical calls of the engine's solvers** are those of the adversary, the dealer, the honest steps and one verification. -/
def NetCalls : Prop := OnNetAll fun Γ _ _ k C R n _ r _ _ _ _ ν 𝒜 q d h l => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 → EachNetSolver C R _ r fun L =>
  (𝒜.through ((holding' ν).comp L)).Caps (fun _ => true) 1 q d (h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (2 * l + 1) + 2 ^ 17 * n.Qa)

/-! ## Figures -/
/-- The figures and caps of `Sized`, which has no tag, message or call of `G` to count here. -/
def NetSized (Γ : Setting) (n : Numbers) (Qr r d h l : ℕ) : Prop := Sized Γ n (2 ^ 256) Qr r d h l 0 0
/-- **The bound in numbers**, at 256 deals and the precision of Table 9 of proofs/glaze.md. -/
def NetSizes : Prop := ∀ Γ (P : Above Γ) C R (M : Model P.scheme) (A : OnEngine.Attacker C R M) n Qr r q d h l (x : ℝ), NetSized Γ n Qr r d h l → 0 ≤ x →
  InFigures q d h (OnEngine.total r A (joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x)) (netAdvantages r A) (keyRoot n x) (argumentRoot n Γ.ρ.N q d h l)
/-- **Unforgeability in numbers.** `NetSized` leaves dealer, rotation and heavy draws free within the figures. Chances are those of shadows. -/
def NetInFigures : Prop := OnNetAll fun Γ P _ k C _ n Qr r U j _ _ ν 𝒜 q d h l => k = 256 → P.Meets (2⁻¹ ^ 44) → NetSized Γ n Qr r d h l → let A := 𝒜.plays ν
  InFigures q d h (OnEngine.forgery r A) (netAdvantages r A)
    (keyRoot n (hardness U (wholeForger n Qr C U j (𝒜.baredLaw r ν) (𝒜.bared r ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h l)

end Glaze.Game.Quantum
