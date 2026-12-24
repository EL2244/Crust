import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Math
import Refine.MoulinHelped.Proof.Reads
import MoulinHelped.Proof.Packed.Base
open Common MoulinMajority MoulinHelped
/-! # How a ready batch and an online phase are read -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

/-- The attempt a is number τ, with the public image img and the public part pub of the response. A party holds its points. -/
structure AttemptIs (role : Role) (keep : OutputShares) (pub : ℕ → Fq) (τ : ℕ) (img : Vec 6 Fq) (a : sign.Attempt) : Prop where
  image : Rust.Below q a.image.val img
  shared : HoldsQ a.public.val 1280 (ofQ pub)
  statistic : role ≠ .follower → HoldsP a.statistic.val 3072 (ofP (Gate.gateOf τ keep))
  coin : role ≠ .follower → HoldsP a.coin.val 121 (keep (.noise τ))
  mask : role ≠ .follower → HoldsQ a.mask.val 2816 (keep (.nonce τ))
/-- The state of a finished batch, from which its channel counts rounds anew. -/
def rested (H : Here G) : Here G := { H with l := { H.l with start := H.l.n } }
/-- What the online phases read of a batch, but for its attempts. -/
structure Loaded (role : Role) (b : sign.Batch) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : Prop where
  ch : ChannelIs role false 0 b.ch (rested H)
  task : ∃ S K T, H.l.task = .batch S p.key ⟨K, 0, 0, T⟩
  past : 3 ≤ H.l.n
  keyed : role = .live → ∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.keys j ≠ []
  key : Moulin.PublicKeyIs b.key p.key.rho p.A p.key.t
  table : Steer.TableIs b.table p.A
  params : ClassReads b.params (G.params H.l.task.committee)
  difference : Rust.Below Moulin.P b.difference.val fun n : Fin 2816 => slot p.maskedKey (n / 256) (n % 256)
  gram : role ≠ .follower → HoldsP b.gram.val 128 (skip (2816, 0) (keep .key))
  s1 : role ≠ .follower → HoldsQ b.s1.val 1280 (keep .key)
/-- The batch b stands for the state H, the points keep and the attempts of p. pub holds the public parts of responses. -/
structure ReadyAs (role : Role) (pub : ℕ → ℕ → Fq) (b : sign.Batch) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : Prop
    extends Loaded role b H keep p where
  count : b.attempts.val.length = H.l.task.attempts
  beyond : ∀ τ, H.l.task.attempts ≤ τ → p.image τ = none
  attempts : ∀ τ (h : τ < b.attempts.val.length), Option.Rel (fun a img => AttemptIs role keep (pub τ) τ img a) b.attempts.val[τ] (p.image τ)
/-- A party's ready batch. -/
def Ready (b : sign.Batch) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : Prop := ∃ pub, ReadyAs .live pub b H keep p

/-- The phase holds the attempts with the numbers l. -/
def LiveIs (role : Role) (keep : OutputShares) (pub : ℕ → ℕ → Fq) (img : ℕ → Vec 6 Fq) (live : List (Option sign.Attempt)) (l : List ℕ) : Prop :=
  List.Forall₂ (fun o τ => ∃ a, o = some a ∧ AttemptIs role keep (pub τ) τ (img τ) a) live l
/-- The phase holds the offsets and challenges of these attempts, which were chosen on the digits wt. -/
def PicksAre (A : Mat) (wt : ℕ → Option Digits) (pick : ℕ → Option Pick) (picks : List (Option moulin_core.pick.Pick)) (l : List ℕ) : Prop :=
  List.Forall₂ (fun o τ => ∃ x y P, o = some x ∧ wt τ = some P ∧ pick τ = some y ∧ Steer.PickIs A P x y ∧ ∀ k, |y.c k| ≤ 1) picks l
/-- The challenges that the steps get on the digits wt. -/
def pickAt (r : Row) (A : Mat) (mu : Bytes) (wt : ℕ → Option Digits) (τ : ℕ) : Option Pick :=
  if τ < 32 then (wt τ).elim none (Steer.steerOf r X.core.H A mu) else none
end Refine.Helped.Sign
