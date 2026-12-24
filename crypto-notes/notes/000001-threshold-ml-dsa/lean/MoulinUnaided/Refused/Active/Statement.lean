import MoulinUnaided.Statement.Active
import MoulinUnaided.Statement.InUse
import MoulinUnaided.Statement.Written
import MoulinUnaided.Statement.KeysFirst
import MoulinUnaided.Refused.OneKey.Statement
/-! # Unaided Moulin with exchanged keys on an active network, for the win that commands to reshare do not void

The claims of MoulinUnaided/Active, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of the file
Statement/Active, InUse, Written or KeysFirst
with the same name, with the goal of Model.bearing in place of the goal of the model. The games on the engine end with
the last step of Refused/Engine/Last. Their moves and answers are the same. The solvers for ML-DSA-65's problems are the
same. The other solvers run the same code, and judge the run by the larger win where they read it.

The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Refused/Solvers, Blind). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). For the game of Active, Refused/Plain/Moved shows that this never excuses a message. For KeysFirst it is by reading. No control
shows that the list is needed, and no witness here reshares.

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top, but for KeysFirst.Counted.
Ties, OwnSide and Extends read the original game and have no twin here. Refused/Solvers counts the calls of the new solvers for
the KEM, the PRF and the hash in Active, InUse and Written, not those of the engine's solvers, and KeysFirst.Counted those for keys first. A read under a key that was not made, or past a cap, still voids the win, and one
message on the network can cause it.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The other counts of calls, the sizes of the added terms and the witnesses are not restated. The last claim compares the chances
with the original ones. No witness shows that a new chance is strictly larger. The comments of the definitions are the original ones. A name in
them means the definition here or in Refused/Solvers where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Early Late Stream Hashed PairKey keyFor seat closed AtCaps isWhole isSmall)
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Read naming compileParts)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}
variable (κ : Capsule K₀) (σ : Slots)
variable {Q T L n κ σ}
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
variable (A : Player Q T L n κ σ X (Forgery τ))
namespace Refused
/-- **The chance of a forgery on real messages under an active network.** -/
def forgery : ℝ := chance party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A
/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTerms : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl .go)), .inr (.inr (default, .inl .go)))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (game ((board Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash party F₀ A)
/-- The bound, if `x` bounds the chance in the scheme's game, for `s` steps, `m` messages and `q` calls of `G` in the engine. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B + x) +
    EngineWire.guesses T.engine m q + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + collisions party F₀ A + keyTerms party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  (Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))
/-- **A forger under an active network is a forger against the scheme**, but for the terms of the keys, one term for the hash, the
engine's terms and the guesses. -/
def ToScheme : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p _ => Z.Ok C → Injective party →
  forgery party F₀ Ψ A ≤ total party F₀ Ψ A s m (w + p) (MoulinUnaided.Refused.forgery Q C (reduce party F₀ A))
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduce party F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := total party F₀ Ψ A s m (w + p) (signer + Q.extra k M)
  forgery party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps of `OneKey.Figure` and `2^38` encapsulations, for a KEM that fails with a chance below `2^-174` and gives no secret with
a chance above `2^-240`. Here `ε` bounds each advantage against the KEM, and `ε'` each advantage against the PRF under one key, of solvers
with the calls of `Solvers`. The term `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := Always fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n k m w p → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ A); let rest := 2 ^ 38 * (ε + 3 * ε') + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
end Refused
end MoulinUnaided.Active
end

section
namespace MoulinUnaided.InUse
open Classical Common Common.Channels Finset Function
open KeyChain (Plan Context)
open Crossed (Reader Side Free toSession toStored faults terms Spread Makes)
variable {O K₀ K X Y Z : Type} {RO : O → Type} (κ : Capsule K₀) (σ : Slots)
variable {κ σ}
variable [AddCommGroup K] [Inhabited K₀]
variable {π : Plan} [Inhabited Y] [Fintype K] [Fintype Y] [Fintype K₀] (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO Z K Y)
namespace Refused
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey in
/-- **In numbers**, at the caps of `OneKey.Figure` and the premises of `Active.Figure` on the KEM.
- The layout has up to `2^62 + 2^55` slots to each host, as many as there are runs.
- The adversary reads `t` ciphertexts and makes parties decapsulate `t`, at most.
- `ε` bounds the solver under many keys and `ε'` each solver against the PRF under one key, at the calls of `Solvers`.
- `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := Active.Always fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ t ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n k m w p → Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → (∀ x, (A x).Calls (Sum.elim (fun _ => false) shows) t) →
  (∀ x, (A x).Calls (Sum.elim (fun _ => false) opens) t) → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) →
  Hard party F₀ Ψ.prf (flat T) (Active.game ((Active.board Q T L n).bearing.unanswered 4) A) (.random IdealSigner.Oracle.law) ε ε' →
  let D := reduction Q C (Active.reduce party F₀ A)
  let rest := ε + 4 * t * ε' + Active.Refused.lattices party F₀ A + Active.Refused.collisions party F₀ A + 1 / 2 ^ 68
  let ν := EngineWire.naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  Active.Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  Active.Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
end Refused
end MoulinUnaided.InUse
end

section
namespace MoulinUnaided.Written
open Classical Common Common.Channels Function
open KeyChain (Plan Context)
open Crossed (Reader encoded toTwins Makes Asking faults terms Spread toSession toStored)
open InUse (Uses Laid ccaMany toCcaMany)
variable {O K₀ K X Y : Type} {RO : O → Type}
variable {π : Plan} (φ : Format π) (κ : Capsule K₀) {σ : Slots}
variable {κ}
variable [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → π.Id) (G : K₀ → Input φ κ → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO (Sender φ κ) K Y)
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R))
namespace Refused
/-- **The game reads streams under rising pairs.** -/
def Rises : Prop := Active.Always fun Q _ _ _ T L n _ _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ =>
  Rising (π := plan T) (Active.game ((Active.board Q T L n).bearing.unanswered 4) A)
/-- **In numbers**, at the caps and premises of `Active.Figure` and of `InUse.Figure`, where the PRF under encapsulated secrets is `G` on these inputs.
Each bound has one more term, for a collision of the hash of tasks, and `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ Dg : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (hash : Job Z C R → Dg) number (party : Fin σ.U → Fin Z.n) G Ψ
  (A : Player Q T L n κ σ (Sender (format T hash number) κ) (Forgery τ)) k s m w p d x₀ ε ε',
  let φ := format T hash number; let F₀ := onInput φ party G; let E := Env.random IdealSigner.Oracle.law
  let V := Active.game ((Active.board Q T L n).bearing.unanswered 4) A; let N := Crossed.network party Ψ.prf (flat T) V
  Active.Bounded A k s m w p d → Z.Ok C → Injective party → (∀ u, Z.card (party u) ∉ C) → (∀ t, Injective (number t)) →
  AtCaps Q Z L n k m w p → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' → Random φ party G Ψ.prf (flat T) V E ε' →
  let D := reduction Q C (Active.reduce party F₀ A)
  let Holds (keys : ℝ) := let rest := keys + clash φ party G Ψ.prf (flat T) V E x₀ + Active.Refused.lattices party F₀ A + Active.Refused.collisions party F₀ A + 1 / 2 ^ 68
    Active.Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
    Active.Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
  let ν := EngineWire.naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  (σ.n ≤ 2 ^ 38 → (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → Holds (2 ^ 38 * (ε + 3 * ε'))) ∧
  ∀ t, Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → Uses V t → ccaMany E (toCcaMany F₀ N) ≤ ε → Holds (ε + 4 * t * ε')
end Refused
end MoulinUnaided.Written
end

section
set_option exponentiation.threshold 600
namespace MoulinUnaided.KeysFirst
open Classical Common Common.Channels Function
open KeyChain (Plan Context)
open Crossed (Reader Cutter gated judge judged apart toClash stream Asking faults terms Spread)
open InUse (Uses Laid ccaMany toCcaMany)
open Written (Format Sender Input Rising onInput toTasks)
variable {O K₀ K X Y Z Z' : Type} {RO : O → Type}
variable {κ : Capsule K₀} {σ : Slots}
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey
open Moulin.Engine (Crs Piece)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {X X' : Type} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin Z.n)
variable (T : Publics κ σ → Tools (Z.setup C R))
variable {T} (tag : Publics κ σ → X → X') (F₀ : K₀ → Half κ σ (Context (plans T).all κ σ X') → Octets 32) (Ψ : Storing T)
  (A : ∀ e, Player Q (T e) L n κ σ X (Forgery τ))
namespace Refused
def games (e : Publics κ σ) : Reader ((plans T).at e) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  Active.game ((Active.board Q (T e) L n).bearing.unanswered 4) (A e)
/-- **The chance of a forgery**, where the tools and the adversary are those of the public keys that were drawn. -/
def forgery : ℝ := chance (P := plans T) tag party F₀ Ψ.prf (fun e => flat (T e)) (games A) (.random Oracle.law)
def keyTerms : ℝ := faults κ σ + terms (π := (plans T).all) party F₀ Ψ.prf (fun x => flat (T x.1) x.2) (joint tag (games A)) (.random Oracle.law)
end Refused
end MoulinUnaided.KeysFirst
end

section
set_option exponentiation.threshold 600
namespace MoulinUnaided.KeysFirst
open Classical Common Common.Channels Function
open KeyChain (Plan Context)
open Crossed (Reader Cutter gated judge judged apart toClash stream Asking faults terms Spread)
open InUse (Uses Laid ccaMany toCcaMany)
open Written (Format Sender Input Rising onInput toTasks)
variable {O K₀ K X Y Z Z' : Type} {RO : O → Type}
variable {κ : Capsule K₀} {σ : Slots}
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey
open Moulin.Engine (Crs Piece)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {X X' : Type} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin Z.n)
variable (T : Publics κ σ → Tools (Z.setup C R))
variable {T} (tag : Publics κ σ → X → X') (F₀ : K₀ → Half κ σ (Context (plans T).all κ σ X') → Octets 32) (Ψ : Storing T)
  (A : ∀ e, Player Q (T e) L n κ σ X (Forgery τ))
variable (x₀ : (plans T).all.H)
namespace Refused
/-- The solver against the hash returns two inputs, each with its list of keys. -/
def toHash : Prog Oracle Oracle.Answer ((Publics κ σ × Hashed (Z.setup C R)) × Publics κ σ × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes (T x.1.1) y.1 x.1.2 ∧ Hashes (T x.2.1) y.2 x.2.2 ∧ y.1 ≠ y.2 ∧ (T x.1.1).hash y.1 = (T x.2.1).hash y.2 then
    ((x.1.1, h.choose.1), x.2.1, h.choose.2) else ((x.1.1, .inr (.inr (default, .inl .go))), x.1.1, .inr (.inr (default, .inl .go)))) <$>
  toTwo (P := plans T) tag party F₀ (fun e => flat (T e)) (games A) x₀
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (y.1, (T y.1).hash y.2)) (toHash party tag F₀ A x₀)
/-- The bound of `Active.total` for these solvers. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := mixed party tag F₀ A
  Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B + x) +
    EngineWire.guesses (T x₀.1).engine m q + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + collisions party tag F₀ A x₀ + keyTerms party tag F₀ Ψ A
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := mixed party tag F₀ A
  (Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))
/-- **A forger is a forger against the scheme**, as in `Active.ToScheme`. -/
def ToScheme : Prop := Each fun Q Z C _ _ _ _ _ _ _ _ _ _ _ _ party tag F₀ Ψ A x₀ _ s m w p _ => Z.Ok C → Injective party → (∀ e, Injective (tag e)) →
  forgery party tag F₀ Ψ A ≤ total party tag F₀ Ψ A x₀ s m (w + p) (MoulinUnaided.Refused.forgery Q C (reduce party tag F₀ A))
/-- **Calls of the reduction and of the solvers for the KEM, the PRF and the hash**, as in `Active`, `InUse` and `Written`. -/
def Counted : Prop := Each fun _ _ _ _ _ _ K₀ _ _ _ _ _ _ _ T party tag F₀ Ψ A x₀ k s m _ _ d =>
  (∀ i, Law.Calls Move.isOracle (reduce party tag F₀ A i) k) ∧ Sends Move.isOracle (reduce party tag F₀ A) (5 * s + 2 * m) ∧
  let V := joint tag (games A); let h (x : (plans T).all.H) := flat (T x.1) x.2; let k' := k + 39 * s + 5; let r := 1280 * (s + m)
  Crossed.Counted (π := (plans T).all) party F₀ Ψ.prf h V (.random Oracle.law) k' r d ∧ (toHash party tag F₀ A x₀).Calls (fun _ => true) k' ∧
  (∀ t, Uses V t → InUse.Makers (π := (plans T).all) party F₀ Ψ.prf h V k' r t) ∧
  ∀ (W : Type) (G : K₀ → W → Octets 32) enc, Written.Makers (π := (plans T).all) party F₀ Ψ.prf h V G enc k' r d
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Each fun Q Z C _ _ _ _ _ _ _ _ _ _ _ _ party tag F₀ Ψ A x₀ k s m w p _ => ∀ α, Z.Ok C → Injective party → (∀ e, Injective (tag e)) →
  Q.names = 1 → IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 →
  let D := reduction Q C (reduce party tag F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := total party tag F₀ Ψ A x₀ s m (w + p) (signer + Q.extra k M)
  forgery party tag F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery party tag F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, as in `Written.Figure`, where the hash of tasks reads the keys too. The term `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := ∀ Q (Z : Members) C R L n (K₀ Dg : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (T : Publics κ σ → Tools (Z.setup C R)) (hash : Publics κ σ → Job Z C R → Dg) number t₀ (party : Fin σ.U → Fin Z.n) G (Ψ : Storing T)
  (A : ∀ e, Player Q (T e) L n κ σ _ (Forgery τ)) k s m w p d x₀ y₀ ε ε',
  let φ := format (plans T) hash Prod.fst number (fun i => Z.card i ∈ C) t₀; let tag := sender (plans T) hash Prod.fst number (fun i => Z.card i ∈ C) t₀
  let F₀ := onInput φ party G; let E := Env.random Oracle.law; let V := joint tag (games A); let h (x : (plans T).all.H) := flat (T x.1) x.2
  let N := Crossed.network (π := (plans T).all) party Ψ.prf h V
  (∀ e, Active.Bounded (A e) k s m w p d) → Z.Ok C → Injective party → (∀ u, Z.card (party u) ∉ C) → (∀ t, Injective (number t)) →
  AtCaps Q Z L n k m w p → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' → Written.Random φ party G Ψ.prf h V E ε' →
  let D := reduction Q C (reduce party tag F₀ A)
  let tasks := collision E (fun t => pure (t.1, hash t.1 t.2)) (toTasks φ party G Ψ.prf h V y₀)
  let Holds (keys : ℝ) := let rest := keys + tasks + lattices party tag F₀ A + collisions party tag F₀ A x₀ + 1 / 2 ^ 68
    forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
    forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  (σ.n ≤ 2 ^ 38 → (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → Holds (2 ^ 38 * (ε + 3 * ε'))) ∧
  ∀ t, Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → (∀ e, Uses (games A e) t) → ccaMany E (toCcaMany F₀ N) ≤ ε → Holds (ε + 4 * t * ε')
end Refused
end MoulinUnaided.KeysFirst
end

namespace MoulinUnaided.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def ActiveLarger : Prop :=
  @Active.forgery ≤ @Active.Refused.forgery ∧
  @KeysFirst.forgery ≤ @KeysFirst.Refused.forgery
end MoulinUnaided.Refused
