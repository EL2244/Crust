import Refine.MoulinMajority.Proof.Key.Claim
import Refine.MoulinSealedBound.Inner.Frames
import Refine.MoulinSealedBound.Inner.Take
open Common MoulinMajority
/-! # The inner key generation in a sealed session

The state of the model is that of an unsealed key generation, with two changes. Each transcript hash also covers the list that ends a sealed reply, and the coins
of the ciphertexts follow from the secret of the draw. -/
noncomputable section
namespace Refine.Moulin.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Key
open Refine.Moulin.Shut (bareCh viewCh rehash shutView)
variable {G : Setup} (X : Tables)

/-! ## The model -/
/-- The caller's side of a round: the seed of the party's key, and the seed of the wide masks. -/
def host (kem seed : Dig) : Host := ⟨kem, 3, fun _ => seed⟩
/-- The state after a reply that has passed its tests, whose hash covers the list tail. -/
def keyAfter (H : Here G) (kem seed : Dig) (x : Cut G) (common tail : Bytes) : Here G :=
  rehash (H.afterAt X (host kem seed) x common) (shutView X H x common tail)
/-- The coins from j to i, where parts are those of the sealed task and key holds the encapsulation keys. -/
def coins (t : MoulinMajority.Task G) (parts : List Bytes) (secret : Bytes) (key : Party G → Bytes) (j i : Party G) : Fin 32 → Fin 256 :=
  fix 32 ((X.prfOf secret "sealed coins" [encode parts, le 2 (t.number j), le 2 (t.number i), key i]).read 0 32)
/-- The state in which the nonce and the ciphertexts have left, where keys holds the pair keys that the party had. -/
def greeting (j : Party G) (t : MoulinMajority.Task G) (parts : List Bytes) (nonce secret : Bytes) (key keys : Party G → Bytes) : Here G :=
  ({ Here.begin j t parts with
      l := { (Here.begin j t parts).l with nonce := nonce }, keys := keys
      sent := fun i => if i ∈ greeted t j then X.K.enc (key i) (coins X t parts secret key j i) else ([], 0) } : Here G).sending {} ∅ false false .other

/-! ## The code -/
/-- The task without its flag. -/
def unflag (c : committee.Task) : committee.Task := { c with sealed := false }
def bare (s : keygen.KeyGen) : keygen.KeyGen := { s with ch := bareCh s.ch, task := unflag s.task }
/-- The same with another hash. -/
def viewed (s : keygen.KeyGen) (a : Array U8 64#usize) : keygen.KeyGen := { s with ch := viewCh s.ch a, task := unflag s.task }
/-- Where a key generation waits: up to the commit point, past it, and for the last echo. -/
inductive Place (G : Setup) | early (k : EarlyRest G) | late (sid : Dig) (keep : OutputShares) (k : Key.Rest G) | stored
variable (kem : Dig) (ρ : ℕ) (y : Bytes)
/-- The code s stands at the place, in the state H. y holds the bytes of committee ρ. -/
def InnerAt (s : keygen.KeyGen) (H : Here G) : Place G → Prop
  | .early k => Waiting' X .live (bare s) H ∧ ChannelIs .live (keyed H.l.n) 0 (bareCh s.ch) H ∧
      ∃ C a, Checks X .live C ∧ EarlyAt X .live kem C ρ y (viewed s a) (rehash H (bytes a.val)) k
  | .late sid keep k => Waiting' X .live (bare s) H ∧ LateAt X .live ρ y sid keep (bare s) H k
  | .stored => Waiting' X .live (bare s) H ∧ ChannelIs .live false 0 (bareCh s.ch) H ∧ H.l.n = 27 ∧ H.l.task = .keygen ρ ∧ H.l.attempts = 0

/-! ## The claims -/
/-- What each place shows of the state. -/
structure Shown (s : keygen.KeyGen) (H : Here G) (pl : Place G) : Prop where
  (task : H.l.task = .keygen ρ) (ch : ∃ early, ChannelIs .live early 0 (bareCh s.ch) H)
  (flies : Flies .live H) (back : H.ReadsBack X) (start : H.l.start = 0) (attempts : H.l.attempts = 0)
  (waits : s.ch.fields.val ≠ [])
  count : match pl with
    | .early _ => H.l.n ≤ 22 ∧ H.past.length = H.l.n ∧ H.spread = false ∧ (H.l.n ≠ 0 → H.Named X ∧ H.Keyed ∧ H.l.sid = List.ofFn (H.reply 1).sid)
    | .late sid .. => 23 ≤ H.l.n ∧ H.l.n ≤ 26 ∧ H.l.sid = List.ofFn sid ∧ H.spread = decide (H.l.n = 25) ∧ H.Keyed
    | .stored => H.l.n = 27
/-- The message of the body b has left in H, and the code stands at the place. -/
def Sends' (H : Here G) (b : MoulinMajority.Message G) (pl : Place G) (r : Turned) : Prop :=
  ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = H.messageAt X b ∧ H.Sized X ∧ InnerAt X kem ρ y r.2 H pl
/-- A round up to the commit point, in the state H after the reply, where the model goes on as f. -/
def EarlyGoes' (H : Here G) (f : PreCommit G (PrepResult G)) (r : Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Ended r.2
  | .send S k => (S.step = if H.l.n = 22 then .commit else .other) ∧ Sends' X kem ρ y (H.sent' S) (S.body H.own) (.early k) r
  | .done κ => let b := (moveSent H).body (keepAt κ H)
    Sends' X kem ρ y ((passed H).sending b ∅ false false .other) b (.late (H.reply 1).sid (keepAt κ H) (after24 H.l.task H.l.party (H.reply 1).sid)) r
  | _ => False
/-- The same past the commit point. The share is named by the hash of H. -/
def LateGoes' (sid : Dig) (keep : OutputShares) (H : Here G) (f : PostCommit G Unit) (r : Turned) : Prop := match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ Ended r.2
  | .send S k => S.step = .other ∧ Sends' X kem ρ y (H.sending (S.body keep) S.echo S.lists S.spread S.step) (S.body keep) (.late sid keep k) r
  | .ask (.store key share) k => let H' := H.sending {} H.l.task.parties false false .other
    k () = .send { echo := H.l.task.parties } (after28 key) ∧ key = ⟨0, 0, ρ, key.rho, key.t⟩ ∧ ∃ x v, r.1 = .Ok (.Done x v) ∧
      ShareIs X x H.l.party key y (storedAt H key (share keep)) ∧ bytes v.val = H'.messageAt X {} ∧ H'.Sized X ∧ InnerAt X kem ρ y r.2 H' .stored
  | _ => False
/-- A round on a reply with the pieces x that has passed the tests on form, own entry and tags. -/
def Goes' (H : Here G) (seed : Dig) (x : Cut G) (common tail : Bytes) (r : Turned) : Place G → Prop
  | .early k => EarlyGoes' X kem ρ y (keyAfter X H kem seed x common tail) (k (H.landingAt X x common).r (H.landingAt X x common).lst) r
  | .late sid keep k => LateGoes' X kem ρ y sid keep (keyAfter X H kem seed x common tail) (answered X (k (H.landingAt X x common).r (H.landingAt X x common).lst)) r
  | .stored => r.1 = .Err .OutOfTurn ∧ Ended r.2
variable (G) in
structure InnerClaim : Prop where
  /-- The start on the sealed form c' of the task, with a nonce and a secret in a row, at the member j whose key comes from kem. -/
  start : letI := X.ext; ∀ (c : committee.Committee) ρ y (kem : Array U8 64#usize) (tk c' : committee.Task) (draw : Slice U8) nonce secret,
    CommitteeIs (G := G) c ρ y → let t : MoulinMajority.Task G := .keygen ρ; let parts := taskParts X y [] [] t ++ [text "sealed"]
    committee.Task.keygen c = .ok tk → c' = { tk with parts := c'.parts, sealed := true } → owned c'.parts.val = parts →
    bytes draw.val = nonce ++ secret → nonce.length = 64 → secret.length = 64 →
    ((∀ j ∈ G.members ρ, keyIn y j ≠ ownKey X kem) → pairs.Greeting.sealed c' c c false kem (alloc.vec.Vec.new U8) draw ⦃ r => r = .Err .Task ⦄) ∧
    ∀ j ∈ G.members ρ, keyIn y j = ownKey X kem → let H := greeting X j t parts nonce secret (keyIn y) fun _ => []
      pairs.Greeting.sealed c' c c false kem (alloc.vec.Vec.new U8) draw ⦃ r => if ∀ i ∈ greeted t j, X.K.key (keyIn y i) then
        ∃ ch g m, r = .Ok (ch, g, m) ∧ keygen.KeyGen.new c ch g m ⦃ z =>
          bytes z.2.val = nonce ++ (greeted t j).flatMap (fun i => (H.sent i).1) ∧
          InnerAt X (_root_.Rust.fixed 64 kem.val) ρ y { z.1 with task := c' } H (.early fun _ _ => afterFirst t j) ⦄
      else r = .Err .Task ⦄
  shown : ∀ kem ρ y s (H : Here G) pl, InnerAt X kem ρ y s H pl → Shown X ρ s H pl
  /-- The list that the layer leaves with the channel changes no place. -/
  listed : ∀ kem ρ y s (H : Here G) pl tail, InnerAt X kem ρ y s H pl → InnerAt X kem ρ y { s with ch := { s.ch with tail := tail } } H pl
  /-- A round on any reply and any seed, with a list that is not empty. -/
  round : letI := X.ext; ∀ kem ρ y s (H : Here G) pl (inc : Slice U8) (seed : Array U8 64#usize), InnerAt X kem ρ y s H pl → s.ch.tail.val ≠ [] →
    let c := unframe (bytes inc.val)
    keygen.KeyGen.round s inc seed ⦃ r => match H.testAt X c.1 c.2 with
      | .error (a, w) => Ended r.2 ∧ ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => Goes' X kem ρ y H (_root_.Rust.fixed 64 seed.val) x c.1 (bytes s.ch.tail.val) r pl ⦄
  /-- The last call returns, and passes if the share is stored and the reply passes the tests. -/
  confirm : letI := X.ext; ∀ kem ρ y s (H : Here G) pl (inc : Slice U8), InnerAt X kem ρ y s H pl → s.ch.tail.val ≠ [] → let c := unframe (bytes inc.val)
    keygen.KeyGen.confirm s inc ⦃ r => r = .Ok () ↔ pl = .stored ∧ ∃ x, H.testAt X c.1 c.2 = .ok x ⦄
/-- The claim, for setups whose points are laid out as the code lays them, a KEM with the lengths of the code, and words of 64 bits. -/
def Inner : Prop := ∀ (G : Setup) (X : Tables), Laid G → Sized X.K → System.Platform.numBits = 64 → InnerClaim G X
end Refine.Moulin.ShutKey
