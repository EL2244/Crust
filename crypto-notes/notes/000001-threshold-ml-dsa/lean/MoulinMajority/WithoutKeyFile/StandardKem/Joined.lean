import MoulinMajority.StandardKem.Statement
import MoulinMajority.WithoutKeyFile.Algorithms.Statement
import MoulinMajority.Model.Bytes.KemQueries
import Moulin.TwoPhase.Statement
/-! # The combined claim on bytes, where only a new party needs a key file, joined down to the usual IND-CCA game on one key

`WithoutKeyFile.combined` pays for the KEM by one advantage in a game with many keys and many challenges. Here that advantage is replaced by
m H (ε + 2^38 (M + 2) s), for m ciphertexts, H hosts, M messages and the spread s of `MoulinMajority/StandardKem/Statement`, where ε bounds the
advantage of each named solver in `Common.Kem.cca`. For quantum adversaries all terms are read at named circuits, those of MLWE and
SelfTargetMSIS too.

*The price.* At the caps m H is 2^59, at 2^20 hosts (`StandardKem/OwnKeys` has a host for each party of 2^23 committees). Under a spread of 2^-255 the term for early decapsulations is 2^-85, below the floor of 2^-82 in the
bound. The factor on ε is the larger cost. We read q and d as the adversary's work and depth, and estimate the generic searches at the
circuits' 4 q calls in 4 d layers: 64 d q / 2^256 for 32 bytes of coins and 64 d q / 2^225 for a challenge. At 2^128 calls in depth 2^32 this gives
ε = 2^-90 and Y = 2^-59, and a bound near 2^-31, where the form with many keys has 2^-35.8 at the same circuits. The bound is void from about
2^159 calls on. Against 2^128 classical calls it is near 2^-68. Lattice attacks on ML-DSA-65 lead these searches. By the linear rule in security/margins.md, a
heuristic that counts gates, they give about 2^-17 over 2^23 keys at the circuits' calls, void from about 2^145 calls, and 2^-34 against classical calls, void
from about 2^162. Against classical calls they also lead for ML-KEM-1024, with about 2^-56 at m H = 2^59. The factor 2^59 passes the reserve that security/margins.md gives ML-KEM-1024 over
ML-DSA-65 (58.6 bits in gates, 52.4 and 31.1 at depths 2^40 and 2^64). With 25 hosts and one key generation m H is 2^13.9, inside all three.
The hybrid over each key's own ciphertexts (proofs/moulin-majority-channels.md, Lemma 2 and Corollary 4) needs no premise on the spread, and is not in Lean. At
2^23 key runs it loses 2^39 with a key for each committee and caps on its runs that are fixed ahead, and 2^51 for 2^20 keys where the two lists of a resharing
share no key.

*What these figures leave out.* A solver makes up to 2^111 decapsulations at 2^73 messages, and passes the usual 2^64 from 2^26 messages on.
No bound that we cite keeps ε at 2^-90, at either count. The published proof of the transform has a term for failures. Take δ = 2^-175. The
classical form (calls + decapsulations) δ would put the KEM term at 2^-5 with no hash call, and void it from 2^116 calls on. The quantum form
16 (calls + decapsulations + 1)^2 δ would void it with no hash call from 2^56 decapsulations on, which is 2^18 messages. So the figure 2^-31
assumes more than that proof gives, and fewer messages lower the term for the spread alone. The circuits against the KEM make up
to 2^161 classical calls of their own at 2^73 messages, which grow with the square of the messages and pass 2^128 from 2^57 messages on. Priced as a search, this adds 2^-95 to ε: 3 % of the quantum figure, but
2^-36 in place of 2^-68 for classical adversaries. One call may answer with 2^25 bytes, and priced by length the quantum figure is near 2^-13
at unchanged depth (by hand). Lattice attacks add to Y and ε.

*Limits.* All limits of `WithoutKeyFile/Algorithms/Statement` and `StandardKem/Statement` hold. Work is not counted, and the counted calls of the circuits
against the KEM go to private oracles alone, so no count bounds ε. Data lie in quantum-accessible memory, the codes of answers are only
shown to exist, and the private oracles assume a quantum-secure pseudorandom function, with no term. Decapsulations are counted on
programs, which the circuits act as. `AtPrograms` reads Y at the first simulator, which draws streams for all pairs of parties, and each
solver draws a KEM key for each party, with no cap on the parties. No claim bounds the spread or ε for ML-KEM. The bounds on code and on
lines are not joined. -/
open MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.StandardKem
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.StandardKem (toStandard standard spread)
open MoulinMajority.UniformRelay.Approved (Asks)
open MoulinMajority.WithoutKeyFile.UniformRelay.Approved (layer coordinated)
open Shared.Gauss (selfTarget)
open Moulin.TwoPhase (Circuit)
variable {G : Setup} (k : Kit G) (level n : ℕ)

/-- The solver for ciphertext number m at host p, as a program. -/
def solver (m : ℕ) (p : Party G) (A : CombinedAdversary G) :=
  toStandard.run ((toKem k m p).run ((safe k false).run ((probed k level).run (front k n A))))
/-- Its layers. -/
abbrev layers (m : ℕ) (p : Party G) := ((meeting k (coordinator (G := G) n) OnBytes.Aim).comp ((layer k fun o : End G => o.1).comp
  ((probed k level).comp ((safe k false).comp (toKem k m p))))).comp toStandard
/-- The term for the KEM at M messages. -/
def kemTerm (M : ℕ) (ε : ℝ) : ℝ := k.m * #{p | k.host p = p} * (ε + 2 ^ 38 * (M + 2) * spread k.K)
/-- The combined event has a chance under the bound, with Y for the lattice problems and ε for one key of the KEM. -/
def Under (A : CombinedAdversary G) (q d h M : ℕ) (Y ε : ℝ) : Prop := (whole k level).chance (met k n A) ≤
  bound q d h G.maxKeys (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y (kemTerm k M ε)

/-- **Quantum adversaries.** S, T and U are the runs of the circuits against MLWE, SelfTargetMSIS and the KEM, and U acts as the solver. -/
def AtCircuits : Prop := ∀ (G : Setup) (k : Kit G) (level n M : ℕ), k.Ok → Caps k M →
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply OnBytes.Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h → q ≤ 2 ^ 180 → d ≤ 2 ^ 32 →
    h ≤ 2 ^ 180 → Common.Sends Play.isOra A.shadow M → ∀ b, ∃ (S : ℕ → _) (T : ℕ → _) (U : ℕ → Party G → _),
    (∀ κ, Circuit (coordinated k n (LightSimulator.deciding G κ)) (fun _ => false) A 2 q d (2 ^ 52 * (M + 2) + 2 * h) false (S κ) ∧
      Circuit (coordinated k n (LightSimulator.solving G κ)) (fun _ => true) A 2 q d (2 ^ 52 * (M + 2) + 2 * h) b (T κ)) ∧
    (∀ m p, Circuit (layers k level n m p) (fun _ => false) A 2 q d (KemSolverCalls.own M + 2 * h) False (U m p) ∧
      ∀ i, Quantum.Same (solver k level n m p A.shadow i) (U m p i)) ∧
    ∀ Y ε : ℝ, (∀ κ < G.maxKeys, Chain.mlwe (S κ) + selfTarget (T κ) ≤ Y) → (∀ m < k.m, ∀ p, k.host p = p → standard k.K (U m p) ≤ ε) →
      Under k level n A.shadow q d h M Y ε
/-- **Classical adversaries** with h calls. -/
def AtPrograms : Prop := ∀ (G : Setup) (k : Kit G) (level n M : ℕ), k.Ok → Caps k M → ∀ (A : CombinedAdversary G) h,
  (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Common.Sends Play.isOra A M → ∀ Y ε : ℝ,
  (∀ κ < G.maxKeys, Clean.advantage G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) ≤ Y) →
  (∀ m < k.m, ∀ p, k.host p = p → standard k.K (solver k level n m p A) ≤ ε) → Under k level n A 0 0 h M Y ε
/-- The solver is the run of its layers, and it makes at most 2^38 (N + 2) decapsulations for N messages. -/
def Decapsulations : Prop := ∀ (G : Setup) (k : Kit G) (level n m : ℕ) p, k.Ok → solver k level n m p = (layers k level n m p).run ∧
  Asks Play.isOra (solver k level n m p) (2 ^ 38)
/-- The term at the caps, for a spread of at most 2^-255, and below 2^26 messages. Then the bound for 2^23 keys with findings aside: at 2^128 calls
of each kind in depth 2^32 with no hardness term, with Y and ε at the estimates, and for many keys at the same circuits; last at 2^128
classical calls, with two calls of a solver for each. -/
def Figures : Prop := ∀ (G : Setup) (k : Kit G) M, Caps k M → spread k.K ≤ 1 / 2 ^ 255 →
  (∀ ε : ℝ, 0 ≤ ε → kemTerm k M ε ≤ 2 ^ 59 * ε + 1.001 / 2 ^ 85 ∧ (M + 2 ≤ 2 ^ 26 → kemTerm k M ε ≤ 2 ^ 59 * ε + 1 / 2 ^ 132)) ∧
  bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 0 (kemTerm k M 0) ≤ 1 / 2 ^ 81 ∧
  bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 (1 / 2 ^ 59) (kemTerm k M (1 / 2 ^ 90)) ≤ 1.05 / 2 ^ 31 ∧
  bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 (1 / 2 ^ 59) (1 / 2 ^ 51) ≤ 1.25 / 2 ^ 36 ∧
  bound 0 0 (2 ^ 128) (2 ^ 23) 0 (1 / 2 ^ 96) (kemTerm k M (1 / 2 ^ 127)) ≤ 1.05 / 2 ^ 68
/-- How large the term is at the full caps: at a spread of 2^-174, at ε set to the solver's decapsulations times 2^-175, and at ε set to 2^161
tries for 32 bytes. -/
def Limits : Prop := ∀ (G : Setup) (k : Kit G), k.m = 2 ^ 39 → #{p | k.host p = p} = 2 ^ 20 → (1 / 2 ^ 174 ≤ spread k.K → 1 / 2 ^ 4 ≤ kemTerm k (2 ^ 73) 0) ∧
  1 / 2 ^ 5 ≤ kemTerm k (2 ^ 73) (2 ^ 111 / 2 ^ 175) ∧ 1 / 2 ^ 36 ≤ kemTerm k (2 ^ 73) (2 ^ 161 / 2 ^ 256)
/-- The premises hold together at the caps, for each count of hosts. The KEM of the proof is a stand-in that hides nothing. -/
def Met : Prop := ∀ H ≤ 2 ^ 20, ∃ (G : Setup) (k : Kit G), k.Ok ∧ Caps k (2 ^ 73) ∧ G.maxKeys = 2 ^ 23 ∧ k.m = 2 ^ 39 ∧ #{p | k.host p = p} = H ∧
  spread k.K = 1 / 2 ^ 256
end MoulinMajority.WithoutKeyFile.StandardKem
