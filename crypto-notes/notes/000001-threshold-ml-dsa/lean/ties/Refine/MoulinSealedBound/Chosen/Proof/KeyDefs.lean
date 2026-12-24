import Refine.MoulinSealedBound.Chosen.Proof.Plan
import Refine.MoulinSealedBound.Keys.Inner.Stands
/-! # Key generation: the process beside the state of the inner claims -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Key (keepAt moveSent passed after24 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe)
variable {G : Setup} {α : Type}

abbrev Held (G : Setup) := Sealed.OnBytes.Chosen.Seat G
/-- The public part under the number of the run. -/
def renamed (rid : Dig) (key : KeyInfo) : KeyInfo := { key with runNo := code rid, keyNo := code rid }
/-- The parts of the task of key generation, where cx is the hash of the committee. -/
def making (T : Site) (G : Setup) (cx : Bytes) : List Bytes :=
  [text "moulin-m-1", [1], [0], cx, counted (((G.members T.home).sort (· ≤ ·)).map G.point), [], text "sealed"]
namespace Machine
variable (M : Machine G) (b : Purse G)
/-- The machine under the names of the process a. -/
abbrev beneath (a : Held G) : Fixed G Unit := M.under b a.ring [] []
/-- The process ends in silence. -/
def Drops (a : Held G) (o : Result G) : Prop := ∃ c, o = some (.nothing, c, none) ∧ c.proc.live = false ∧ c.proc.t = a.proc.t ∧
  (c.proc.depth = 0 ↔ a.proc.depth = 0) ∧ (a.proc.depth ≠ 0 → c.proc.rid = a.proc.rid)
/-- The process goes to c, stores r and sends the inner message m: in the clear after the first reply, and sealed later. -/
def Sends (a c : Held G) (m : Bytes) (r : Option (Record G)) (o : Result G) : Prop :=
  c.proc.depth = a.proc.depth + 1 ∧ c.proc.source = a.proc.source ∧ c.about = a.about ∧ (a.proc.depth ≠ 0 → c.proc.rid = a.proc.rid ∧ c.ring = a.ring ∧ 48 + m.length ≤ 2 ^ 25) ∧
    ∃ w, o = some (w, c, r) ∧ printed M.i (formOf M.W) (faceOf c.proc.memory 0) w = if a.proc.depth = 0 then .octets m else
      printed M.i (formOf M.W) {} (.sealed ((M.beneath b c).asks (.close .view c.proc.th (taggers c.proc.t c.proc.depth) false m)))
/-- What the wrapper reads of a process beside the state H. -/
structure Standing (a : Held G) (H : Here G) : Prop where
  (task : a.proc.t = .keygen M.T.home) (member : M.i ∈ G.members M.T.home) (live : a.proc.live = true) (depth : a.proc.depth = H.l.n)
  (waits : a.proc.depth ≠ 0 → a.proc.waits = true) (party : H.l.party = M.i) (owns : M.Owns b a.ring) (self : H.keys M.i = [])
  (lists : M.Lists a.about) (parts : a.proc.parts = making M.T G (M.cx a.about))
  begun : a.proc.depth ≠ 0 → H.l.sid = List.ofFn a.proc.rid ∧ H.l.digest = List.ofFn a.proc.th ∧
    ∀ j ∈ G.members M.T.home, j ≠ M.i → H.keys j = List.ofFn (M.keyAt b j (a.ring j))
/-- The answer c to the call of send for j stands for the ciphertext and the secret x: the name will hold the secret, or the purse does. -/
def Made (y : Bytes) (j : Party G) (c : Ct) (x : Bytes × (Fin 32 → Fin 256)) : Prop :=
  List.ofFn (M.W.sealed y j c).1 = x.1 ∧ if j ∈ G.corrupt then (M.W.sealed y j c).2 = x.2 else ((j, c), x.2) ∈ b.made
variable (Beside : Purse G → Held G → Here G → Place G → Prop)
/-- What the process does where the state goes to H, which has taken a reply with the common part r and the listed entries l. -/
def Goes (a : Held G) (H : Here G) (r : Broadcast G) (l : Party G → Vals) (o : Result G) : Place G → Prop
  | .early k => match k r l with
    | .fail => Drops a o
    | .send S k' => (S.step = if H.l.n = 22 then .commit else .other) →
        ∃ c, M.Sends b a c ((H.sent' S).messageAt M.X (S.body H.own)) none o ∧ Beside b c (H.sent' S) (.early k')
    | .done κ => let m := (moveSent H).body (keepAt κ H); let H' := (passed H).sending m ∅ false false .other
        ∃ c, M.Sends b a c (H'.messageAt M.X m) none o ∧ Beside b c H' (.late (H.reply 1).sid (keepAt κ H) (after24 H.l.task H.l.party (H.reply 1).sid))
    | _ => True
  | .late sid keep k => match Refine.Moulin.Key.answered M.X (k r l) with
    | .fail => Drops a o
    | .send S k' => S.step = .other → let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
        ∃ c, M.Sends b a c (H'.messageAt M.X (S.body keep)) none o ∧ Beside b c H' (.late sid keep k')
    | .ask (.store key share) k' => k' () = .send { echo := H.l.task.parties } (after28 key) → let H' := H.sending {} H.l.task.parties false false .other
        share keep = cut (2944, 1280) (share keep) ∧ ∃ c, M.Sends b a c (H'.messageAt M.X {})
          (some (renamed a.proc.rid key, share keep, fun j => if j ∈ G.members key.committee then a.ring j else none)) o ∧ Beside b c H' .stored
    | _ => True
  | .stored => Drops a o
/-- The claims on the side of the process. -/
structure Besides : Prop where
  standing : ∀ b a H pl, Beside b a H pl → M.Standing b a H
  aged : ∀ b a H pl n, Beside b a H pl → Beside b { a with proc.age := n } H pl
  lasts : ∀ (b b' : Purse G) a H pl, b'.seed = b.seed → b.made <+: b'.made → Beside b a H pl → Beside b' a H pl
  /-- The start on the draw u, where the purse holds the secret of each ciphertext. -/
  first : ∀ b (period : Fin (2 ^ 64)) seed (sent : Party G → Ct) y, M.Lists y →
    let t : MoulinMajority.Task G := .keygen M.T.home; let u : Source := (period + 2 ^ 64, seed); let F := M.under b (fun _ => none) [] []
    let parts := making M.T G (M.cx y)
    let H := greeting M.X M.i t parts (List.ofFn (F.asks (.nonce u))) (List.ofFn (F.secret u)) (keyIn y) fun _ => []
    (∀ j ∈ mates M.i t, M.Made b y j (sent j) (H.sent j)) →
    Beside b ⟨{ t := t, source := u, nonce := F.asks (.nonce u), parts := parts }, fun _ => none, 0, sent, y⟩ H (.early fun _ _ => afterFirst t M.i)
  /-- A reply that passes the outer tests has the effect on the process that it has on the state beside it. The seed counts after round 23 alone. -/
  replies : ∀ b a H pl s armed y inner row seed, M.Keeps b → Once b → Beside b a H pl → Shown M.X M.T.home s H pl → y.length < 2 ^ 60 →
    (M.beneath b a).Passes a.proc y inner row → let c := unframe inner; let o := M.takes b armed a (.reply y)
    (a.proc.depth = 22 → seed = (M.beneath b a).asks (.seeds a.proc.source ((M.beneath b a).point (.hash (.view a.proc.th c.1 row)))) 0) →
    match H.testAt M.X c.1 c.2 with
    | .error _ => Drops a o
    | .ok x => M.Goes b Beside a (keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)) (H.landingAt M.X x c.1).r (H.landingAt M.X x c.1).lst o pl
end Machine
/-- The values of the further wishes: the hash of ciphertexts, streams with their late pad, wide integers, and a ciphertext. -/
def FurtherPart : Prop := ∀ (G : Setup) (M : Machine G) (b : Purse G), let F (κ : Ring G) := M.under b κ [] []
  (∀ c, M.asks b (.cts c) = (F fun _ => none).point (.hash (.part c.bytes))) ∧
  (∀ j h rid out, M.asks b (.flow j h rid out) = let x := if out then (M.i, j) else (j, M.i)
    update ((F fun _ => h).point (.streams ((F fun _ => h).runKey j rid) x.1 x.2)) .online (M.more (.pad (M.keyAt b j h) rid x.1 x.2))) ∧
  (∀ s th, M.asks b (.wide s th) = Sealed.OnBytes.Chosen.wideOf (M.more (.wide (M.more (.source ((F fun _ => none).asks (.seeds s th) 0)))))) ∧
  ∀ s t j, M.runs b (wish (.send s t j)) = let m := M.more (.coins ((F fun _ => none).secret s) t M.i j); let y := encaps M.X.K (b.pk j) m
    if j ∈ G.corrupt then (pad m, b) else (y.1, { b with made := b.made ++ [((j, y.1), y.2)] })
def RepliesPart : Prop := ∀ (G : Setup) (M : Machine G), Suits M.T G M.X.K → ∃ Beside, M.Besides Beside
end Refine.MoulinSealedBound.Chosen
