import MoulinMajority.Adaptive.Light
import MoulinMajority.Sealed.Adaptive.OnBytes.Reduction
/-! # The sealed process on bytes, with falls: the claims for any formats

These are the claims of `Sealed/Adaptive/Statement` for the process that reads bytes, with its own kinds of points and with the same counts and terms. A win counts only if each input came as bytes. The limits
stated there hold here too. The formats are free code inside the forger. The scheme and its budget are in `Process`, and the reduction in `Reduction`. `Statement` carries the claims to Hash, XOF and PRF. Short paths name files of this folder. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Common Common.Threshold Finset Shared.Games Moulin Moulin.Proof
open MoulinMajority.Adaptive.Sessions (types Room)
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {V : Type} (D : Form G V)

/-- The moves and falls of the reduction in the game. -/
def moves (M₀ M : ℕ) : ℕ := M₀ + 2 ^ 11 * M + 2
/-- A bound on the classical calls of honest code, and on those of the reduction beside the adversary's, for M steps and falls. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 10 * G.n + 2 ^ 19) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level: pair keys and hedges, draws, secrets, run keys and seeds. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 64 * G.n + 64) * (M + 1)
/-- The root terms at c classical calls of honest code, the set-up and the reduction: searches for a secret of 64 bytes at five levels, charged six times, new
streams under seals, and a search for a sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  6 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions of hashes and nonces, and guessed tags of 32 bytes. -/
def addedTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  6 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    6 * secrets G M ^ 2 / 2 ^ 513 + v.collide 1 c (1 / 2 ^ 512) + M * G.n / 2 ^ 256
/-- The premises: the set-up makes n₀ calls and M₀ other acts, S₀ of them starts, and the adversary n calls and M steps and falls. -/
def Fits (n₀ M₀ S₀ n M : ℕ) : Prop := Room D.driver n₀ M₀ S₀ M ∧ Sized G (moves M₀ M) ∧ n + n₀ + own G M ≤ 2 ^ 258

/-! ## Forgery -/
/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  forgery D A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer D).run A)) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted n) G (n₀ + own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (forgery D A.shadow) (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer D).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- The same for any program with the gains of such an adversary behind a relay that adds one private call to each call and makes m
calls of its own. -/
def UnforgeableUnder : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h m M A,
  Fits D n₀ M₀ S₀ (2 * (n + d + h) + m) M → ((Gains.quantum n d h).under (· + 1) m).Bounds Threshold.Move.isOracle A →
  Sends Threshold.Move.isOracle A M → let N := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) m; let c := n₀ + own G M
  Near (forgery D A) (lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ ((unlayer D).run A)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M)
/-- A forgery at any level of the common game is a forgery here, so the bounds on forgery hold at each level. -/
def Levels : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (level : Fin 5) A, forgeryAt D level A ≤ forgery D A

/-! ## Keys and shares -/
/-- A place in the list of kept shares, with a secret key, or with the share modulo P or modulo q. -/
inductive Guess | key (no : ℕ) (s : Pair) | modP (no : ℕ) (x : Both Fp) | modQ (no : ℕ) (y : Vec 5 Fq)
variable {D}
/-- A party that has not fallen keeps the share at place no, and its value meets P. -/
def Holds (g : Config (layered D)) (no : ℕ) (P : Vals → Prop) : Prop :=
  ∃ i, ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).1.1[no]?, y.1 = i ∧ P y.2.2
/-- The named secret is right. -/
def found : Goal (layered D) Guess
  | .key no s, g => g.log.pub.1[no]?.elim (pure False) fun key => .ask (.inl (Ora.a key.rho)) fun A => .ret (Finds A key.t s ∧ Holds g no fun _ => True)
  | .modP no x, g => pure (Holds g no fun v => x = both fun k => (v k).1)
  | .modQ no y, g => pure (Holds g no fun v => ∀ k, y k = (v k).2)
/-- The chance of a right secret, within the budget. -/
def exposure (D : Form G V) (A : Threshold.Adversary (layered D) Guess) : ℝ := chance D (fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Fed g.log)) A
/-- The place among all stored shares l of the kept share number no. -/
def placeIn (kept : List KeyInfo) (l : List (Party G × KeyInfo)) (no : ℕ) : ℕ :=
  (l.zipIdx.filter (·.1.2 ∈ kept))[no]?.elim l.length (·.2)
def Guess.win (place : ℕ → ℕ) : Guess → Win
  | key no s => .key (place no) s | modP no x => .shareModP (place no) x | modQ no y => .shareModQ (place no) y
/-- The reduction, whose last step names the secret at its place in the game. -/
def exposing (D : Form G V) := (replayer D Guess).comp ({ bare D with last := fun a s => Prod.fst <$>
    (do pure (a.win (placeIn s.1.log.pub.1 (← move (.online .look)).2.2)) : Calls G Win).serve route s.2 } : Common.Layer _ _ Guess _ _ Win)
/-- The forger for key number κ around an adversary B in the game, which signs with a found key, and the chance that signing fails. -/
def resigned (G : Setup) (B : Attacker G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signerFalls G κ B pre) + 1 / 2 ^ 171
/-- Against a classical adversary with n calls. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M pre A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  exposure D A ≤ lossFalls G (fun κ => resigned G ((exposing D).run A) pre κ + fixedPoint c (moves M₀ M)) + addedTerm (.counted n) G (n₀ + own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def SecretQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M pre
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply Guess), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (exposure D A.shadow) (lossFalls G fun κ => resigned G ((exposing D).run A.shadow) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm v G c M) (addedTerm v G c M)
/-- The same for any program with the gains of such an adversary behind the relay. -/
def SecretUnder : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h m M pre A,
  Fits D n₀ M₀ S₀ (2 * (n + d + h) + m) M → ((Gains.quantum n d h).under (· + 1) m).Bounds Threshold.Move.isOracle A →
  Sends Threshold.Move.isOracle A M → let N := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) m; let c := n₀ + own G M
  Near (exposure D A) (lossFalls G fun κ => resigned G ((exposing D).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm v G c M) (addedTerm v G c M)

/-! ## Counts, and the budget -/
/-- The layer L makes one call for each call of the adversary beside its own, and a bounded number of other acts. It answers a call of an oracle by
at most one call, of the game or of a private oracle, with no draw and no change of state. -/
def Counts {α : Type} (L : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) α Unit (Act.Reply (G := G)) Win) : Prop :=
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Act.isOra fun _ => true) 1 L.host ∧ L.Profile Threshold.Move.isOracle Act.isOra (max · 1) ∧
  ∀ n₀ M₀ S₀ M A, G.Fit → Room D.driver n₀ M₀ S₀ M → Sends Threshold.Move.isOracle A M →
    L.Own Threshold.Move.isOracle (onBelow Act.isOra) A (n₀ + own G M) ∧ Sends Act.isOra (L.run A) (moves M₀ M) ∧
    ∀ n, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Act.isOra (L.run A i) (n + n₀ + own G M)
/-- Both reductions keep these counts. -/
def Counted : Prop := ∀ (G : Setup) (V : Type) (D : Form G V), Counts (unlayer D) ∧ Counts (exposing D)
/-- The game answers a call of an oracle by one call at the same point, with no draw and no change of state. -/
def OraclesPassed : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) x g, (model D).answer (.oracle x) g = .ask x fun y => .ret (y, g)
/-- At most f members of each committee have fallen, and in each session under which a party stepped at most e signers that never fell have steps that fork. -/
def Forked (w : Log (layered D)) (e : ℕ → ℕ) : Prop := G.Bears {j | w.Corrupt j} ∧
  ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events →
    #{j ∈ t.signers | ¬ w.Corrupt j ∧ ¬ (ages w j rid).Nodup} ≤ e t.committee
/-- A forgery or a right secret with at most f falls and e forked signers in each session, where f + e is below the threshold, lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (e : ℕ → ℕ), G.Fit → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, chance D (fun f g => do pure ((← forges f g) ∧ Forked g.log e ∧ Fed g.log)) A ≤ forgery D A) ∧
  ∀ A, chance D (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Fed g.log)) A ≤ exposure D A
/-- The reductions over the light simulator have the same advantages, so the bounds hold with them. -/
def Light : Prop := ∀ (G : Setup) κ (B : Attacker G Win) all pre, G.Fit →
  World.rom.nma65 true (forgerLight G all κ B) = World.rom.nma65 true (forgerFalls G all κ B) ∧
  World.rom.nma65 true (signerLight G κ B pre) = World.rom.nma65 true (signerFalls G κ B pre)
end MoulinMajority.Adaptive.Sealed.OnBytes
