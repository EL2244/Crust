import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.CircuitBase
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.FipsSpec
import Refine.MoulinMajorityFull.Proof.GateMath
import Refine.MoulinMajorityFull.Proof.SteerMoved
import Rust.MoulinMajorityFull.Types.Signing
/-! # What the values of signing.rs stand for

A ready batch of the code holds what all its signing sessions read, and one slot for each attempt, which is empty once
the attempt is void or used. The relations hold these values against the game's ready batch p and a party's output
shares o. At the coordinator o is none, and each attempt holds the public part z of the response. -/
open Common Moulin.Proof MoulinMajority
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
open Refine.MoulinMajorityFull.Steer (TableIs)

/-- A party's shares of attempt τ. gate holds those of the nonce in the transform domain and then the cross terms, coin
those of the masked noise and then the cell bits, all mod P, and mq those of the nonce mod q. -/
structure PointsIs (tr : Attempt) (τ : ℕ) (o : OutputShares) : Prop where
  gate : Audit.Tab IsP tr.gate.val 3072 (Gate.gateOf τ o)
  coin : Audit.Tab IsP tr.coin.val 121 fun n => (o (.noise τ) n).1
  mq : Audit.Tab IsQ tr.mq.val 2816 fun n => (o (.nonce τ) n).2

/-- An attempt holds the public part img of its commitment. At the coordinator it holds z, and at a party it holds no z
and the shares of PointsIs. -/
structure AttemptIs (tr : Attempt) (τ : ℕ) (img : Vec 6 Fq) (z : ℕ → Fq) (o : Option OutputShares) : Prop where
  image : Audit.Tab IsQ tr.image.val 1536 (nth img)
  z : match o with | some _ => tr.z.val = [] | none => Audit.Tab IsQ tr.z.val 1280 z
  points : ∀ k, o = some k → PointsIs tr τ k

/-- What all sessions of a batch read: the public key, the table of offsets on its matrix, the parameter set k and the
opened masked key in the transform domain. At a party, gm and sq hold its shares of the autocorrelation mod P and of
s1 mod q. At the coordinator both are empty. -/
structure EnteredIs (e : Entered) (p : ReadyBatch) (k : Moulin.Proof.Class) (o : Option OutputShares) : Prop where
  key : PublicKeyIs e.key p.key.rho p.A p.key.t
  table : TableIs e.table p.A
  class_ : ClassReads e.params k
  slots : Audit.Tab IsP e.slots.val 2816 fun n => slot p.maskedKey (n / 256) (n % 256)
  gm : match o with | some o => Audit.Tab IsP e.gm.val 128 (fun j => (o .key (2816 + j)).1) | none => e.gm.val = []
  sq : match o with | some o => Audit.Tab IsQ e.sq.val 1280 (fun j => (o .key j).2) | none => e.sq.val = []

/-- The attempts of a ready batch stand for p. A slot holds an attempt exactly where p has an image left, and each such
attempt meets AttemptIs. -/
structure AttemptsIs (ts : Attempts) (p : ReadyBatch) (k : Moulin.Proof.Class) (o : Option OutputShares) (z : ℕ → ℕ → Fq) : Prop where
  entered : EnteredIs ts.entered.val p k o
  held : ∀ τ, (∃ tr, ts.attempts.val[τ]? = some (some tr)) ↔ (p.image τ).isSome
  attempts : ∀ τ tr img, ts.attempts.val[τ]? = some (some tr) → p.image τ = some img → AttemptIs tr τ img (z τ) o

def Pool.less (p : ReadyBatch) (ns : List ℕ) : ReadyBatch := { p with image := fun τ => if τ ∈ ns then none else p.image τ }

structure OnlineIs (w : Signing) (p : ReadyBatch) (k : Moulin.Proof.Class) (o : Option OutputShares) (z : ℕ → ℕ → Fq) (ns : List ℕ)
    (mu : Bytes) : Prop where
  entered : EnteredIs w.entered.val p k o
  mu : _root_.Rust.bytes w.mu.val = mu
  attempts : w.attempts.val.length = ns.length ∧ ∀ i (hi : i < ns.length), ∃ tr img, w.attempts.val[i]? = some (some tr) ∧
    p.image ns[i] = some img ∧ AttemptIs tr ns[i] img (z ns[i]) o

end Refine.MoulinMajorityFull.Online
