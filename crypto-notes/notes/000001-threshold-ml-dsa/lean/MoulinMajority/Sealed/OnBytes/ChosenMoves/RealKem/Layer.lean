import MoulinMajority.Sealed.OnBytes.ChosenMoves.Secret
import MoulinMajority.Model.Bytes.Wire
/-! # Key runs on bytes with a KEM that all can run

The machines are those of `ChosenMoves/Process`, with the KEM of `Sealed/Keys/RealKem/Layer`. Each machine makes its key from a uniform seed and knows the public keys
of all machines. The adversary reads the public keys from a directory, gets the seeds of corrupt machines, and runs the KEM by itself at no counted cost.

Ideal or left out. The KEM is any triple of functions with seeds of 64 bytes, coins and secrets of 32 bytes, and ciphertexts of 1,568 bytes under honest keys. It calls no
oracle, and decapsulation always gives a secret. The keys of honest machines come from the honest key generation. Toward a corrupt party a machine reads the key
that its start lists and the map `wrap` of the formats, and not this KEM. The seed and the hedge are uniform. The set-up still deals spare pair keys, which answer only where a process has no name for a partner. A machine has
one key for life, and keys are never erased. A pair key is formed from the two secrets at each use, where the specification stores it. If an honest machine made one
ciphertext to an honest party twice with two secrets, it would read the first, so this event counts as a win, also outside the budget and the caps. Here halves, coins, nonces and secrets name
parties, keys are not tested to be distinct, only the points for coins and for the hash of a committee hold keys, and the formats are free. `ChosenMoves/Game` replaces these points by those of the
specification. Hash, PRF and XOF are random oracles, and corruption is static. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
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
/-- The state of the game without the keys of the KEM, as the goals of ChosenMoves/Process and ChosenMoves/Secret read it. -/
def plain (g : Config (real K W)) : Config (layered W) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r x y n | .corrupt i => .corrupt i⟩, fun i => (g.state i).1, {}⟩
variable (K W)
/-- Some honest machine made one ciphertext to an honest party with two secrets. It reads the first, where the code keeps each with its process, so this counts as a win. -/
def Twice (g : Config (real K W)) : Prop := ∃ i ∉ G.corrupt, ∃ x ∈ (g.state i).2.made, ∃ y ∈ (g.state i).2.made, x.1 = y.1 ∧ x.2 ≠ y.2
/-- The chance of reaching a goal of the scheme with the ideal KEM, or of a ciphertext with two secrets. -/
def reach (win : Goal (layered W) α) (A : Threshold.Adversary (real K W) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (real K W)).adv (.random (Oracle.law G)) G.corrupt (fun a g => (· ∨ Twice K W g) <$> win a (plain g)) A
def forgery (A : Threshold.Adversary (real K W) Claim) : ℝ := reach K W forged A
/-- A right secret within the budget and the caps. -/
def exposed : Goal (layered W) (Guess G) := fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Capped g.log)
def exposure (A : Threshold.Adversary (real K W) (Guess G)) : ℝ := reach K W (exposed W) A
variable {K W}
/-- The starts of key generations and resharings. -/
def keyStart : Threshold.Move (real K W) → Bool
  | .step _ _ (.inr (.start _ t ..)) => !(t matches .batch ..)
  | _ => false
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
