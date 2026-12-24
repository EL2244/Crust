import Refine.MoulinMajority.Proof.Reshare.Claim
import Refine.MoulinSealedBound.Keys.Inner.Stands
open Common MoulinMajority
/-! # The inner resharing in a sealed session

The state of the model is that of an unsealed resharing, with the changes of sealed key generation: each transcript hash also covers the list that ends a sealed reply,
and the coins of the ciphertexts follow from the secret of the draw. The task has one more part, which the identifier and the context of the pair keys read. -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Reshare
open Refine.Moulin.Shut (bareCh viewCh rehash shutView)
open Refine.Moulin.ShutKey (host keyAfter greeting)
variable {G : Setup} (X : Tables) (p : Fixed G)

/-- The state with other parts of the task, and the code without the list and with another task. -/
def reparts (H : Here G) (q : List Bytes) : Here G := { H with l := { H.l with parts := q } }
def bare (t : committee.Task) (s : reshare.Reshare) : reshare.Reshare := { s with ch := bareCh s.ch, task := t }
/-- The code s stands at the position y, in the state H. The task is read at the first reply alone. -/
def InnerAt (s : reshare.Reshare) (H : Here G) (y : Pos G) : Prop := ∃ t q, At X .live p (bare t s) (reparts H q) y ∧
  (H.l.n = 0 → s.task.group = t.group ∧ owned s.task.parts.val = H.l.parts ∧ H.l.parts.length ≤ 9)
/-- What each position shows of the state. -/
structure Shown (s : reshare.Reshare) (H : Here G) (y : Pos G) : Prop where
  (task : H.l.task = p.t) (ch : ChannelIs .live (decide (H.l.n = 1)) 0 (bareCh s.ch) H) (flies : Flies .live H) (back : H.ReadsBack X)
  (plain : H.l.start = 0 ∧ H.l.attempts = 0) (spread : H.spread = false) (waits : s.ch.fields.val ≠ [])
  (named : H.l.n ≠ 0 → H.Named X ∧ H.Keyed)
  count : match y with | .early _ lock => H.l.n ≤ 2 ∧ lock = decide (H.l.n = 2) | .late .. => 3 ≤ H.l.n ∧ H.l.n ≤ 5 | .stored _ => H.l.n = 6
/-- A round past the commit point, in the state H after the reply, where the model goes on as f. An old party ends with its message of round 6.
The share of a new party is named by the hash of H. -/
def WentLate' (H : Here G) (keep : OutputShares) (f : PostCommit G Unit) (r : Reshare.Out) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Closed r.2.ch
  | .send y k => let H' := H.sending (y.body keep) y.echo y.lists y.spread y.step
      y.step = .other ∧ ∃ v, bytes v.val = H'.messageAt X (y.body keep) ∧
        if H'.IsLast then r.1 = .Ok (.Done none v) ∧ Closed r.2.ch else r.1 = .Ok (.Send v) ∧ InnerAt X p r.2 H' (.late keep k)
  | .ask (.store key share) k => let H' := H.sending {} H.l.task.receivers false false .other
      key = moved p.key p.ρ ∧ k () = .send (storing' H.l.task) (afterStore p.key p.ρ) ∧ ∃ v y, r.1 = .Ok (.Done (some y) v) ∧
        bytes v.val = H'.messageAt X {} ∧ InnerAt X p r.2 H' (.stored keep) ∧
        ShareIs X y H.l.party { p.key with committee := p.ρ } p.new (storedAt p H (share keep))
  | _ => False
/-- A round in the state H, which has taken the values c and lst. -/
def Went' (H : Here G) (c : Broadcast G) (lst : Party G → Vals) (r : Reshare.Out) : Pos G → Prop
  | .early k _ => match k c lst with
    | .send y k' => ¬ (H.sent' y).IsLast ∧ ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = (H.sent' y).messageAt X (y.body H.own) ∧
        InnerAt X p r.2 (H.sent' y) (.early k' (y.step matches .commit))
    | .done κ => κ = kept H.l.task ∧ WentLate' X p (Reshare.passed H) (Reshare.keepAt H p.share)
        (.send (summing H.l.task H.l.party) (afterSum H.l.task H.l.party p.key p.ρ)) r
    | _ => False
  | .late keep k => WentLate' X p H keep (k c lst) r
  | .stored _ => r.1 = .Err .OutOfTurn ∧ Closed r.2.ch
/-- The encapsulation keys in the bytes of the old and of the new committee. -/
def listedKey (ρ : ℕ) (old new : Bytes) (i : Party G) : Bytes := keyIn (if G.committee i = ρ then new else old) i
variable (G) in
structure MoveClaim : Prop where
  /-- The start on the sealed form c' of the task tk, with a nonce and a secret in a row, at an old party with its share and at a new party. -/
  start : letI := X.ext; ∀ (on : committee.Shared) (c : committee.Committee) S key ρ old new view (kem : Array U8 64#usize) (tk c' : committee.Task)
    (draw : Slice U8) nonce secret, SharedIs (G := G) X on view key old → CommitteeIs (G := G) c ρ new → key.committee ≠ ρ →
    let t : MoulinMajority.Task G := .reshare S key ρ; let parts := taskParts X old new view t; let pk := listedKey ρ old new; let seed := _root_.Rust.fixed 64 kem.val
    TaskIs tk t parts → c' = { tk with parts := c'.parts, sealed := true } → owned c'.parts.val = parts ++ [text "sealed"] →
    bytes draw.val = nonce ++ secret → nonce.length = 64 → secret.length = 64 →
    let opens (joins : Bool) (held : alloc.vec.Vec U8) (j : Party G) (keys : Party G → Bytes) (share : Vals) (put : reshare.Reshare → reshare.Reshare) :=
      let H := greeting X j t (parts ++ [text "sealed"]) nonce secret pk keys
      pairs.Greeting.sealed c' on.committee c joins kem held draw ⦃ r => if ∀ i ∈ greeted t j, X.K.key (pk i) then
        ∃ z, r = .Ok z ∧ z.1.me.val = placeOf t j ∧ reshare.Reshare.new c' on c z ⦃ u =>
          bytes u.2.val = nonce ++ (greeted t j).flatMap (fun i => (H.sent i).1) ∧
          InnerAt X ⟨S, key, ρ, new, seed, share⟩ (put u.1) H (.early (afterGreet t j) false) ⦄
      else r = .Err .Task ⦄
    (∀ joins held, (∀ j ∈ (if joins then t.receivers else t.parties), pk j ≠ ownKey X kem) →
      pairs.Greeting.sealed c' on.committee c joins kem held draw ⦃ r => r = .Err .Task ⦄) ∧
    (∀ j ∈ t.receivers, pk j = ownKey X kem → opens true (alloc.vec.Vec.new U8) j (fun _ => []) 0 id) ∧
    ∀ (own : committee.Share) j x held, ShareIs X own j key old x → j ∈ S → pk j = ownKey X kem → prepare.placed own c'.group = .ok held →
      opens false held j (fun i => if G.committee i = ρ then [] else x.keys (G.point i)) x.share fun s => { s with held := (own.mod_p, own.mod_q) }
  shown : ∀ (p : Fixed G) s (H : Here G) y, InnerAt X p s H y → Shown X p s H y
  /-- The list that the layer leaves with the channel changes no position. -/
  listed : ∀ (p : Fixed G) s (H : Here G) y tail, InnerAt X p s H y → InnerAt X p { s with ch := { s.ch with tail := tail } } H y
  /-- A round on any reply, with a list that is not empty. No round reads a seed. -/
  round : letI := X.ext; ∀ (p : Fixed G) s (H : Here G) y (inc : Slice U8) seed, InnerAt X p s H y → s.ch.tail.val ≠ [] → let c := unframe (bytes inc.val)
    reshare.Reshare.step s inc ⦃ r => match H.testAt X c.1 c.2 with
      | .error (a, w) => Closed r.2.ch ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => Went' X p (keyAfter X H p.kem seed x c.1 (bytes s.ch.tail.val)) (H.landingAt X x c.1).r (H.landingAt X x c.1).lst r y ⦄
  /-- The last call returns, and passes if the share is stored and the reply passes the tests. -/
  confirm : letI := X.ext; ∀ (p : Fixed G) s (H : Here G) y (inc : Slice U8), InnerAt X p s H y → s.ch.tail.val ≠ [] → let c := unframe (bytes inc.val)
    reshare.Reshare.confirm s inc ⦃ r => r = .Ok () ↔ (y matches .stored _) ∧ ∃ x, H.testAt X c.1 c.2 = .ok x ⦄
/-- The claim, for setups whose points are laid out as the code lays them, a KEM with the lengths of the code, and words of 64 bits. -/
def Moving : Prop := ∀ (G : Setup) (X : Tables), Laid G → Sized X.K → System.Platform.numBits = 64 → MoveClaim G X
end Refine.Moulin.ShutMove
