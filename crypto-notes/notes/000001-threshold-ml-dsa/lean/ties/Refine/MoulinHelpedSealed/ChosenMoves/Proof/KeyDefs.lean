import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Known
import Refine.MoulinHelpedSealed.Keys.Inner.Stands
/-! # Key generation: the process beside the state of the inner claims -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe)
variable {G : Setup} {α : Type}

/-- The names of a party that has no key yet, outside a resharing. -/
def bare' : Ring G := ⟨fun _ => none, ∅⟩
/-- The parts of the task of key generation in committee ρ, where cx is its hash. -/
def making (ρ : ℕ) (cx : Bytes) : List Bytes := [text "moulin-h-1", [1], [0], cx, counted (((G.members ρ).sort (· ≤ ·)).map G.point), [], text "sealed"]
/-- The public part under the number of the run. -/
def renamed (rid : Dig) (key : KeyInfo) : KeyInfo := { key with runNo := code rid, keyNo := code rid }
namespace Machine
variable (M : Machine G) (b : Wallet G)
/-- The machine under the names of the process a. -/
abbrev beneath (a : Held G) : Fixed G Unit := M.under b a.about.1 a.ring [] []
/-- The process ends with the word w, or in silence. -/
def Ends (w : Word G) (a : Held G) (o : Result G) : Prop := ∃ c, o = some (w, c, none) ∧ c.proc.live = false ∧ c.proc.t = a.proc.t ∧
  (c.proc.depth = 0 ↔ a.proc.depth = 0) ∧ (a.proc.depth ≠ 0 → c.proc.rid = a.proc.rid)
abbrev Drops (a : Held G) (o : Result G) : Prop := Ends .nothing a o
/-- The process goes to c, stores r and sends the inner message m: in the clear after the first reply, and sealed later. -/
def Sends (a c : Held G) (m : Bytes) (r : Option (Record G)) (o : Result G) : Prop :=
  c.proc.depth = a.proc.depth + 1 ∧ c.proc.source = a.proc.source ∧ c.about = a.about ∧ (a.proc.depth ≠ 0 → c.proc.rid = a.proc.rid ∧ c.ring = a.ring ∧ 48 + m.length ≤ 2 ^ 25) ∧
    ∃ w, o = some (w, c, r) ∧ printed M.i (formOf M.W) (faceOf c.proc.memory 0) w = if a.proc.depth = 0 then .octets m else
      printed M.i (formOf M.W) {} (.sealed ((M.beneath b c).asks (.close .view c.proc.th (taggers c.proc.t c.proc.depth) false m)))
/-- What the wrapper reads of a process beside the state H. -/
structure Standing (a : Held G) (H : Here G) : Prop where
  (suits : M.Ok) (task : a.proc.t = .keygen M.home) (member : M.i ∈ G.members M.home) (live : a.proc.live = true) (depth : a.proc.depth = H.l.n)
  (waits : a.proc.depth ≠ 0 → a.proc.waits = true) (party : H.l.party = M.i) (owns : M.Owns b a.ring) (plain : a.ring.new = ∅) (self : H.keys M.i = [])
  (listed : M.Listed a.about.1 M.home) (parts : a.proc.parts = making (G := G) M.home (M.cx a.about.1))
  (knows : M.Knows b a.about.1 M.home)
  begun : a.proc.depth ≠ 0 → H.l.sid = List.ofFn a.proc.rid ∧ H.l.digest = List.ofFn a.proc.th ∧
    ∀ j ∈ G.members M.home, j ≠ M.i → H.keys j = List.ofFn (M.keyAt b j (a.ring j))
variable (Beside : Wallet G → Held G → Here G → Place G → Prop)
/-- What the process does where the state goes to H, which has taken a reply with the common part r and the listed entries l. -/
def Goes (a : Held G) (H : Here G) (r : Broadcast G) (l : Party G → Vals) (o : Result G) : Place G → Prop
  | .early k => match k r l with
    | .fail => Drops a o
    | .send S k' => (S.step = if H.l.n = 22 then .commit else .other) →
        ∃ c, M.Sends b a c ((H.sent' S).messageAt M.X (S.body H.own)) none o ∧ Beside b c (H.sent' S) (.early k')
    | .done κ => let m := (moveSent H).body (keepAt κ H); let H' := (passed H).sending m ∅ false false .other
        ∃ c, M.Sends b a c (H'.messageAt M.X m) none o ∧ Beside b c H' (.late (H.reply 1).sid (keepAt κ H) (after24 H.l.task H.l.party (H.reply 1).sid))
    | _ => True
  | .late sid keep k => match Refine.Helped.Key.answered M.X (k r l) with
    | .fail => Drops a o
    | .send S k' => Refine.Helped.Key.Quiet S.step → let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
        ∃ c, M.Sends b a c (H'.messageAt M.X (S.body keep)) none o ∧ Beside b c H' (.late sid keep k')
    | .ask (.store key share) k' => k' () = .send { echo := H.l.task.parties } (after28 key) → let H' := H.sending {} H.l.task.parties false false .other
        share keep = cut (5912, 2608) (share keep) ∧ ∃ c, M.Sends b a c (H'.messageAt M.X {})
          (some (renamed a.proc.rid key, share keep, ⟨fun j => if j ∈ G.members key.committee then a.ring j else none, ∅⟩)) o ∧ Beside b c H' .stored
    | _ => True
  | .stored => Ends (.octets [1]) a o
/-- The claims on the side of the process. -/
structure Besides : Prop where
  standing : ∀ b a H pl, Beside b a H pl → M.Standing b a H
  aged : ∀ b a H pl n, Beside b a H pl → Beside b { a with proc.age := n } H pl
  lasts : ∀ (b b' : Wallet G) a H pl, Grows b b' → Beside b a H pl → Beside b' a H pl
  /-- The start on the draw u, where the purse holds the secret of each ciphertext. -/
  first : ∀ b (period : Fin (2 ^ 64)) seed (sent : Party G → Ct) y y', M.Listed y M.home → M.Knows b y M.home →
    let t : MoulinHelped.Task G := .keygen M.home; let u : Source := (period + 2 ^ 64, seed); let F := M.under b y bare' [] []
    let parts := making (G := G) M.home (M.cx y)
    let H := greeting M.X M.i t parts (List.ofFn (F.asks (.nonce u))) (List.ofFn (F.secret u)) (keyIn y) fun _ => []
    (∀ j ∈ mates M.i t, M.Made b y j (sent j) (H.sent j)) →
    Beside b ⟨{ t := t, source := u, nonce := F.asks (.nonce u), parts := parts }, bare', 0, sent, (y, y')⟩ H (.early fun _ _ => afterFirst t M.i)
  /-- A reply that passes the outer tests has the effect on the process that it has on the state beside it. The seed counts after round 23 alone. -/
  replies : ∀ b a H pl s armed y inner row seed, M.Keeps b → Once b → Beside b a H pl → Shown M.X M.home s H pl → y.length < 2 ^ 60 →
    (M.beneath b a).Passes a.proc y inner row → let c := unframe inner; let o := M.takes b armed a (.reply y)
    (a.proc.depth = 22 → seed = (M.beneath b a).asks (.seeds a.proc.source ((M.beneath b a).point (.hash (.view a.proc.th c.1 row)))) 0) →
    match H.testAt M.X c.1 c.2 with
    | .error _ => Drops a o
    | .ok x => M.Goes b Beside a (keyAfter M.X H (M.seeds M.i) seed x c.1 (row.flatMap List.ofFn)) (H.landingAt M.X x c.1).r (H.landingAt M.X x c.1).lst o pl
end Machine
/-- The values of the further wishes: the hash of ciphertexts, streams with their late pad, wide integers, a ciphertext, and the hash of a task. -/
def FurtherPart : Prop := ∀ (G : Setup) (M : Machine G) (b : Wallet G),
  (∀ c, M.asks b (.cts c) = M.spot (.hash (.part c.bytes))) ∧
  (∀ j h rid out R, M.asks b (.flow j h rid out R) = let x := if out then (M.i, j) else (j, M.i); let k := M.keyAt b j h
    update (M.spot (.streams (M.spot (.keyed k (.run rid (rising h R (Sessions.pairOf M.i j))))) (nums h R x.1 x.2))) .online (M.spot (.keyed k (.pad rid (marks h R x.1 x.2))))) ∧
  (∀ s th, M.asks b (.wide s th) = Sealed.OnBytes.ChosenMoves.wideOf (M.more b.tops (.wide (M.more b.tops (.source (M.spot (.seeds (Machine.Move.secretOf M s) th (G.point M.i)) 0)))))) ∧
  (∀ s t j, M.runs b (wish (.send s t j)) = let m := M.more b.tops (.coins (Machine.Move.secretOf M s) t M.i j); let y := encaps M.X.K (b.pk j) m
    if j ∈ G.corrupt then (pad m, b) else (y.1, { b with made := b.made ++ [((j, y.1), y.2)] })) ∧
  ∀ (κ : Ring G) x, M.asks b (.old κ x) = Hop.eval (fun | .inl z => M.X.ora z | .inr y => unspot M.i κ y (M.spot (Sealed.OnBytes.ChosenMoves.spot M.i κ y)) :
    (z : Sealed.OnBytes.Oracle G) → Sealed.OnBytes.Oracle.Ans G z) (Want.real M.i (fun j => M.keyAt b j (κ j)) M.hedge x)
def RepliesPart : Prop := ∀ (G : Setup) (M : Machine G), M.Ok → ∃ Beside, M.Besides Beside
end Refine.MoulinHelpedSealed.ChosenMoves
