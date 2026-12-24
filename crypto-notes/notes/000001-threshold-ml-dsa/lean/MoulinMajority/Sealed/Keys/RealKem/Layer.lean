import MoulinMajority.Sealed.Keys.Secret
import MoulinMajority.Model.Bytes.Wire
/-! # Key runs under the sealed layer with a KEM that all can run

The machines are those of `Keys/Layer`, whose header holds here but for its sentences on the KEM. Each machine makes its key from a uniform
seed and knows the public keys of all machines. In round 1 of a key run it encapsulates on coins from the secret of its draw and keeps the
secret. It decapsulates the ciphertexts that it is handed. The adversary reads the public keys from a directory, gets the seeds of corrupt
machines, and runs the KEM by itself at no counted cost, so it may search for coins and make ciphertexts offline. The goals are those of
`Keys/Layer` and `Keys/Secret`, read on the state of the game without the keys of the KEM.

Ideal or left out. The KEM is any triple of functions with seeds of 64 bytes, coins and secrets of 32 bytes, and ciphertexts of 1,568 bytes under honest
keys. Decapsulation always gives a secret, as with implicit rejection. The KEM calls no oracle, so the hashes inside ML-KEM count as apart from those of the protocol. All keys come from the honest key generation, those of corrupt machines
too, so chosen, malformed and copied keys are outside the model. The model on bytes and proofs/moulin-majority-channels.md (section 4, keys at corrupt lines)
let corrupt parties choose their keys, so they are wider on
this point, and the reduction and both solvers here read the seeds of corrupt machines. The directory stands for the approved description of a committee. No
test of form is made on a key or a ciphertext, keys are not tested to be distinct, and no label, task or context holds a key: the coins read the number of the receiver in its place. The seed and the hedge are uniform and not derived as the specification says. The set-up still deals spare pair keys, which answer only where a process has no name for a partner, and no claim excludes their use. A machine has one key for
life, which matches the rule of one key for each committee only since no machine sits in two, and keys are never erased. A pair key is formed
from the two secrets at each use, where the specification stores it. So a machine keeps its seed and each secret that it made, and batches
decapsulate too. If a machine made one ciphertext twice with two secrets, it reads the first. Hash, PRF and XOF are random oracles, messages
are field elements under a code and not the bytes of the specification, and corruption is static. -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} (K : MoulinMajority.Kem)

/-- Each ciphertext under an honest key has 1,568 bytes. -/
def Sized : Prop := ∀ x m, (K.enc (K.gen x).1 m).1.length = 1568
def asCt (b : Bytes) : Ct := fun n => b.getD n 0
/-- The ciphertext and its secret. -/
def encaps (pk : Bytes) (m : Short) : Ct × Short := (asCt (K.enc pk m).1, (K.enc pk m).2)
/-- The secret that the holder of the seed x reads. -/
def decaps (x : Dig) (c : Ct) : Short := K.dec (K.gen x).2 (List.ofFn c)
def publicKeys (x : Party G → Dig) : Party G → Bytes := fun j => (K.gen (x j)).1
/-- The seed of the machine's key, the public keys of all machines, and the ciphertexts that it made with their secrets, oldest first. -/
structure Purse (G : Setup) where (seed : Dig) (pk : Party G → Bytes) (made : List ((Party G × Ct) × Short) := [])
/-- Machine i runs the KEM. It decapsulates a ciphertext to itself, and has kept the secret of one that it made. -/
def Purse.use (i : Party G) : (x : Oracle G ⊕ Kem G) → Purse G → Prog (Oracle G) (Oracle.Ans G) (Two (Oracle.Ans G) Kem.Ans x × Purse G)
  | .inl z, b => .ask z fun y => .ret (y, b)
  | .inr (.encaps j m), b => let y := encaps K (b.pk j) m; pure (y.1, { b with made := b.made ++ [((j, y.1), y.2)] })
  | .inr (.secret j c), b => pure (if j = i then decaps K b.seed c else (b.made.lookup (j, c)).getD 0, b)
/-- The scheme. The one ideal resource is a directory of public keys. -/
@[reducible] def real (W : Wire G) : Scheme (types G Unit) (Oracle G) (Oracle.Ans G) where
  In := Order G
  Out := Said G
  State := (layered W).State × Purse G
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := do
    let y ← (layered W).setup; let x ← sample (unif (Party G → Dig))
    pure (y.1, fun i => (y.2.1 i, { seed := x i, pk := publicKeys K x }), publicKeys K x)
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles ((fun y => ((y.1.1, []), (s.1.1, y.1.2), y.2)) <$>
    ((s.1.2.step i W x).via (Wish.real i s.1.1.1 s.1.1.2)).serve (Purse.use K i) s.2)
  ideal _ _ j z := pure (z j, z)
  verify := (layered W).verify
variable {K} {W : Wire G}
/-- The state of the game without the keys of the KEM, as the goals of Keys/Layer and Keys/Secret read it. -/
def plain (g : Config (real K W)) : Config (layered W) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r x y n | .corrupt i => .corrupt i⟩, fun i => (g.state i).1, {}⟩
variable (K W)
/-- The chance of reaching a goal of the scheme with the ideal KEM. -/
def reach (win : Goal (layered W) α) (A : Threshold.Adversary (real K W) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (real K W)).adv (.random (Oracle.law G)) G.corrupt (fun a g => win a (plain g)) A
def forgery (A : Threshold.Adversary (real K W) Claim) : ℝ := reach K W forged A
/-- A right secret within the budget and the caps. -/
def exposed : Goal (layered W) (Guess G) := fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Capped g.log)
def exposure (A : Threshold.Adversary (real K W) (Guess G)) : ℝ := reach K W (exposed W) A
variable {K W}
/-- The starts of key generations and resharings. -/
def keyStart : Threshold.Move (real K W) → Bool
  | .step _ _ (.inr (.start _ t _)) => !(t matches .batch ..)
  | _ => false
end MoulinMajority.Sealed.Keys.RealKem
