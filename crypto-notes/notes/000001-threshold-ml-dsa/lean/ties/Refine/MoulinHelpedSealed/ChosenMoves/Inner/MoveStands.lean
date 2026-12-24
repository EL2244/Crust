import Refine.MoulinHelped.Proof.Reshare.Claim
import Refine.MoulinHelpedSealed.Keys.Inner.Stands
open Common MoulinMajority MoulinHelped
/-! # The inner resharing of helped Moulin in a sealed session

The state of the model is that of an unsealed resharing, with the changes of sealed key generation: each transcript hash also covers the list that ends a sealed reply,
and the coins of the ciphertexts follow from the secret of the draw. The task has one more part, which the identifier and the context of the pair keys read.
The keys with old parties stay until the wrapper erases them after round 6. -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Reshare
open moulin_helped.reshare (Reshare)
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.ShutKey (host keyAfter greeting)
variable {G : Setup} (X : Tables) (p : Fixed G)

/-- The state with other parts of the task, and the code without the list and with another task. -/
def reparts (H : Here G) (q : List Bytes) : Here G := { H with l := { H.l with parts := q } }
def bare (t : committee.Task) (s : Reshare) : Reshare := { s with ch := bareCh s.ch, task := t }
/-- The code waits in the state H, whose keys are those of its channel, and the steps go on as the position says. -/
inductive Holding (s : Reshare) (H : Here G) : Pos G → Prop
  | greet (w : Waiting' X .live p false s H) (n : H.l.n = 0) (g : GreetingIs s.greeting p.kem H) (a : Shares p s H) :
      Holding s H (.early (afterGreet H.l.task H.l.party) false)
  | deal (w : Waiting' X .live p true s H) (n : H.l.n = 1) (N : H.Named X) (o : OwnIs .live H true s.own) (a : Shares p s H) :
      Holding s H (.early (afterDeal H.l.task) false)
  | lock (w : Waiting' X .live p false s H) (n : H.l.n = 2) (N : H.Named X) (o : OwnIs .live H true s.own) (a : Shares p s H)
      (b : H.l.party ∉ H.l.task.parties → Reshare.Masks .live s (Reshare.keepAt H p.share)) : Holding s H (.early (afterLock H.l.task) true)
  | sum {keep} (b : Reshare.Base X .live p false s H) (n : H.l.n = 3) (i : H.l.party ∈ H.l.task.receivers) (q : H.lists = false ∧ H.spread = false ∧ H.echo = ∅)
      (f : List.Forall₂ (FieldIs H.l) s.ch.fields.val (twoSums H.l.task formA formB)) (m : Reshare.Masks .live s keep) :
      Holding s H (.late keep (afterSum H.l.task H.l.party p.key p.ρ))
  | test {keep d k z tt} (w : Waiting' X .live p false s H) (n : H.l.n = 3 + k) (hk : 1 ≤ k ∧ k ≤ 4) (i : H.l.party ∈ H.l.task.receivers)
      (ec : H.echo ⊆ H.l.task.receivers) (e : s.test = some tt) (T : Tags.TagIs H.l.task (Role.live ≠ .follower) tt 7 (Reshare.heldOf d keep) (keep .tagTest) (skip (5912, 2608) d)
        (moreOf · keep) k z) : Holding s H (.late keep (afterList p H.l.task H.l.party d k z))
  | stored {keep} (w : Waiting' X .live p false s H) (n : H.l.n = 8) (i : H.l.party ∈ H.l.task.receivers) (ec : H.echo ⊆ H.l.task.receivers) (e : s.test = none) :
      Holding s H (.stored keep)
/-- The state that the channel holds: H, or from round 6 on H without the keys with old parties. -/
def Coded (H K : Here G) : Prop := K = H ∨ 5 ≤ H.l.n ∧ K = forgot H
/-- The code s stands at the position y, in the state H. The task is sealed, and its parts are read at the first reply alone. -/
def InnerAt (s : Reshare) (H : Here G) (y : Pos G) : Prop := s.task.sealed = true ∧ ∃ t q K, Coded H K ∧ Holding X p (bare t s) (reparts K q) y ∧
  (H.l.n = 0 → s.task.group = t.group ∧ owned s.task.parts.val = H.l.parts ∧ H.l.parts.length ≤ 9) ∧ (H.l.n ≠ 0 → H.Keyed)
/-- What each position shows of the state. -/
structure Shown (s : Reshare) (H : Here G) (y : Pos G) : Prop where
  (task : H.l.task = p.t) (ch : ∃ K, Coded H K ∧ ChannelIs .live (decide (H.l.n = 1)) 0 (bareCh s.ch) K) (sound : Sound H.l.task) (member : H.l.party ∈ partyList H.l.task)
  (flies : H.l.n ≠ 3 → Flies .live H) (back : H.ReadsBack X) (plain : H.l.start = 0 ∧ H.l.attempts = 0 ∧ H.l.fast = false) (spread : H.spread = false)
  (waits : s.ch.fields.val ≠ []) (keyed : H.l.n ≠ 0 → H.Keyed) (named : H.l.n = 1 ∨ H.l.n = 2 → H.Named X)
  (late : 3 ≤ H.l.n → H.l.party ∈ H.l.task.receivers ∧ H.echo ⊆ H.l.task.receivers) (quiet : H.l.n = 3 → H.lists = false ∧ H.echo = ∅)
  count : match y with | .early _ lock => H.l.n ≤ 2 ∧ lock = decide (H.l.n = 2) | .late .. => 3 ≤ H.l.n ∧ H.l.n ≤ 7 | .stored _ => H.l.n = 8
/-- A round past the commit point, in the state H after the reply, where the model goes on as f. The inner session of an old party ends with its message of round 4, and its
channel keeps the keys. The share of a new party is named by the hash of H. -/
def WentLate' (H : Here G) (keep : OutputShares) (f : PostCommit G Unit) (r : Reshare.Out) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ ∃ z, Reshare.forget r.2 = .ok z
  | .send y k => let H' := H.sending (y.body keep) y.echo y.lists y.spread y.step
      Key.Quiet y.step ∧ ∃ v, bytes v.val = H'.messageAt X (y.body keep) ∧
        if H'.IsLast then r.1 = .Ok (.Done none v) ∧ H.l.n = 3 ∧ H.l.party ∈ H.l.task.parties ∧ ChannelIs .live false 0 (bareCh r.2.ch) H'
        else r.1 = .Ok (.Send v) ∧ InnerAt X p r.2 H' (.late keep k) ∧ (H.l.n = 5 → ChannelIs .live false 0 (bareCh r.2.ch) H')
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
        (.send (summing H.l.task H.l.party p.ρ) (afterSum H.l.task H.l.party p.key p.ρ)) r
    | _ => False
  | .late keep k => WentLate' X p H keep (k c lst) r
  | .stored _ => r.1 = .Err .OutOfTurn ∧ ∃ z, Reshare.forget r.2 = .ok z
/-- The encapsulation keys in the bytes of the old and of the new committee. -/
def listedKey (ρ : ℕ) (old new : Bytes) (i : Party G) : Bytes := keyIn (if G.committee i = ρ then new else old) i
variable (G) in
structure MoveClaim : Prop where
  /-- The start on the sealed form c' of the task tk, with a nonce and a secret in a row, at an old party with its share and at a new party. -/
  start : letI := X.ext; ∀ (on : committee.Shared) (c : committee.Committee) S key ρ old new view (kem : Array U8 64#usize) (tk c' : committee.Task)
    (draw : Slice U8) nonce secret, SharedIs (G := G) X on view key old → CommitteeIs (G := G) c ρ new → key.committee ≠ ρ →
    let t : MoulinHelped.Task G := .reshare S key ρ; let parts := taskParts X old new view t; let pk := listedKey ρ old new; let seed := _root_.Rust.fixed 64 kem.val
    TaskIs tk t parts → c' = { tk with parts := c'.parts, sealed := true } → owned c'.parts.val = parts ++ [text "sealed"] →
    bytes draw.val = nonce ++ secret → nonce.length = 64 → secret.length = 64 →
    let opens (joins : Bool) (held : alloc.vec.Vec U8) (j : Party G) (keys : Party G → Bytes) (share : Vals) (put : Reshare → Reshare) :=
      let H := greeting X j t (parts ++ [text "sealed"]) nonce secret pk keys
      pairs.Greeting.sealed c' on.committee c joins kem held draw ⦃ r => if ∀ i ∈ greeted t j, X.K.key (pk i) then
        ∃ z, r = .Ok z ∧ z.1.me.val = placeOf t j ∧ Reshare.new c' on c z ⦃ u =>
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
    Reshare.round s inc ⦃ r => match H.testAt X c.1 c.2 with
      | .error (a, w) => (∃ z, Reshare.forget r.2 = .ok z) ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => Went' X p (keyAfter X H p.kem seed x c.1 (bytes s.ch.tail.val)) (H.landingAt X x c.1).r (H.landingAt X x c.1).lst r y ⦄
  /-- From round 6 on the keys with old parties may go. -/
  forget : ∀ (p : Fixed G) s (H : Here G) y, InnerAt X p s H y → 5 ≤ H.l.n → Reshare.forget s ⦃ r => InnerAt X p r H y ∧ ∃ k, r = { s with ch := { s.ch with pair_keys := k } } ⦄
  /-- The last call returns, and passes if the share is stored and the reply passes the tests. -/
  confirm : letI := X.ext; ∀ (p : Fixed G) s (H : Here G) y (inc : Slice U8), InnerAt X p s H y → s.ch.tail.val ≠ [] → let c := unframe (bytes inc.val)
    Reshare.confirm s inc ⦃ r => r = .Ok () ↔ (y matches .stored _) ∧ ∃ x, H.testAt X c.1 c.2 = .ok x ⦄
/-- The claim, for setups whose points are laid out as the code lays them, a KEM with the lengths of the code, and words of 64 bits. -/
def Moving : Prop := ∀ (G : Setup) (X : Tables), Laid G → Sized X.K → System.Platform.numBits = 64 → MoveClaim G X
end Refine.Helped.ShutMove
