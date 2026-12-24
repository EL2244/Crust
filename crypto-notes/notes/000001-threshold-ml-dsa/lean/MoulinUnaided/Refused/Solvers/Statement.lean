import MoulinUnaided.Statement.JoinedQuantum
import MoulinUnaided.Statement.JoinedQuantumWire
import MoulinUnaided.Statement.Active
import MoulinUnaided.Statement.InUse
import MoulinUnaided.Statement.Written
import MoulinUnaided.Refused.Active.Statement
import MoulinUnaided.Refused.QuantumWire.Statement
/-! # Unaided Moulin on the engine: the solvers of the new games, and the guard

The claims of Joined, JoinedQuantumWire and Active on the solvers, for the solvers that judge their runs by the win that commands to reshare
do not void. Each definition is that of the file Statement/JoinedQuantum, JoinedQuantumWire, Active, InUse or Written with the same name, for the games of the folders beside this
one. The last claim shows that, under the premise Members.Ok, the test of the ideal preprocessing on a task of the engine
equals the test with no corrupt party. So on the engine the fixed list of committees is the guard. No control shows
that the list is needed. -/
noncomputable section
section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {Q Z C R} (𝒜 : Forger Q Z C R)
namespace Refused
/-- **So is each solver in the engine's terms.** The claim counts calls alone. The solvers' own work is that of the written
layers, on which `Joined` and `Engine` remark. -/
def Solvers : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M → let K := Refused.drawn Q Z C R
  (∀ r, Runs 𝒜 (K.forTrapdoor (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solving (rules n) i back Engine.forCk) q d h M ∧
    (∀ j, Runs 𝒜 (K.solving (rules n) i back (Engine.forRk j)) q d h M) ∧ Runs 𝒜 (K.solving (rules n) i back Engine.forUk) q d h M ∧
    Runs 𝒜 (K.solving (rules n) i back Engine.forSk) q d h M
end Refused
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer root extra)
open MoulinUnaided.QuantumWire (added searched)
open IdealSigner (Oracle Instance Output State Table)
variable (f : Functions) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {f Q Z C R n} (𝒜 : Forger f Q Z C R n) (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ))
variable (Q Z C R n)
variable (f) {Q Z C R}
namespace Refused
/-- **The solvers below the board are quantum programs with the adversary's slots and layers**: those of the engine's terms, the
four of the ideal signer, and the two forgers against the stock signer. `Played` names the solvers against the PRF and the
hash of digests, whose classical calls have no count. -/
def Solvers : Prop := ∀ f Q Z C R n, let K := Refused.drawn Q Z C R
  ((∀ r, Solves f n (K.forTrapdoor (rules n) r) (fun _ => ()) (fun _ => True) (fun _ => cell) 980) ∧ ∀ i back,
    Solves f n (K.solving (rules n) i back Engine.forCk) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 ∧
    (∀ j, Solves f n (K.solving (rules n) i back (Engine.forRk j)) (fun _ => ()) (fun _ => True) (fun _ => cell) 980) ∧
    Solves f n (K.solving (rules n) i back Engine.forUk) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 ∧
    Solves f n (K.solving (rules n) i back Engine.forSk) (fun _ => ()) (fun _ => True) (fun _ => cell) 980) ∧
  (Signs f Q Z C R n IdealSigner.lastForgery ∧ Signs f Q Z C R n IdealSigner.lastKey ∧ Signs f Q Z C R n IdealSigner.lastVerdict ∧
    Signs f Q Z C R n IdealSigner.lastTarget) ∧
  ∀ pre S N L, Carries f Q Z C R n IdealSigner.lastForgery pre S N id 0 ∧
    Carries f Q Z C R n IdealSigner.lastKey pre S N (KeyOnly.signWith .rom pre L) (2 * L + 2)
end Refused
end MoulinUnaided.Joined.QuantumWire
end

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
/-- **Calls of the solvers for the KEM, the PRF and the hash.** They run the real game, in which a step calls the oracles 39 times, the last
test 5 times, and a step or a message in the engine reads 1,280 streams, at most. A solver against the KEM asks for `d` decapsulations. -/
def Solvers : Prop := Always fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d =>
  Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
  (toHash party F₀ A).Calls (fun _ => true) (k + 39 * s + 5)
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
/-- **The game calls the exchange only as the adversary does**, so `Unspent` holds for it on the adversary's counts, and the solvers of `Figure` are counted. -/
def Solvers : Prop := Active.Always fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ _ =>
  let D := Active.game ((Active.board Q T L n).bearing.unanswered 4) A
  (∀ o e, (∀ x, (A x).Calls (Sum.elim (fun _ => false) o) e) → D.Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) e) ∧
  ∀ t, (∀ x, (A x).Calls (Sum.elim (fun _ => false) shows) t) → (∀ x, (A x).Calls (Sum.elim (fun _ => false) opens) t) →
    Makers party F₀ Ψ.prf (flat T) D (k + 39 * s + 5) (1280 * (s + m)) t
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
/-- **Calls of the two solvers** around an adversary with the counts of `Active.Solvers`. -/
def Solvers : Prop := Active.Always fun Q _ _ _ T L n K₀ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d => ∀ (W : Type) (G : K₀ → W → Octets 32) enc,
  Makers party F₀ Ψ.prf (flat T) (Active.game ((Active.board Q T L n).bearing.unanswered 4) A) G enc (k + 39 * s + 5) (1280 * (s + m)) d
end Refused
end MoulinUnaided.Written
end

namespace MoulinUnaided.Refused
open Classical in
/-- **Under the fixed list the test does not read the corrupt set**, with one key or many. -/
def Blind : Prop := ∀ (Z : MoulinUnaided.Joined.Members) (C : Finset ℕ) (R G : ℕ) (Q : Caps) (b : Prep) sid key (t : MoulinUnaided.Joined.Job Z C R) N, Z.Ok C →
  b.name Q (· ∈ C) sid (MoulinUnaided.Joined.taskOf key t) N = b.name Q (fun _ => False) sid (MoulinUnaided.Joined.taskOf key t) N ∧
  b.nameUpTo G Q (· ∈ C) sid (MoulinUnaided.Joined.taskOf key t) N = b.nameUpTo G Q (fun _ => False) sid (MoulinUnaided.Joined.taskOf key t) N
end MoulinUnaided.Refused
