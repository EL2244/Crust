import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Known
import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveStands
/-! # Resharing: the process beside the state of the inner claims -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark)
open Refine.HelpedLayer (first)
variable {G : Setup} {α : Type}
namespace Machine.Move
variable (M : Machine G) (b : Wallet G)
/-- The number of a party of the run of a in two bytes, and the other parties that tag its present round, by place. -/
def num (a : Held G) (j : Party G) : Bytes := le 2 (number a.proc.t.receivers j)
def row (a : Held G) : List (Party G) := placed a.proc.t (everyone a.proc.t)
def peers (a : Held G) : List (Party G) := (placed a.proc.t (tagging a.proc.t a.proc.depth)).filter (· ≠ M.i)
/-- The view tags to and from j on the present hash, and the sum that is due. -/
def markTo (a : Held G) (j : Party G) : Mark := first 48 (M.X.prfOf (List.ofFn (M.keyAt b j (a.ring j))) "view tag" [num a M.i, num a j, List.ofFn a.proc.th])
def markFrom (a : Held G) (j : Party G) : Mark := first 48 (M.X.prfOf (List.ofFn (M.keyAt b j (a.ring j))) "view tag" [num a j, num a M.i, List.ofFn a.proc.th])
def dueAt (a : Held G) : Option Mark := if a.proc.depth ≤ 1 then none else some (total ((peers M a).map (markFrom M b a)))
/-- The sealed form of the inner message m of the process c. -/
def sealedOf (c : Held G) (last : Bool) (m : Bytes) : Bytes :=
  (peers M c).flatMap (fun j => List.ofFn (markTo M b c j)) ++
    (if last then (peers M c).flatMap fun j => List.ofFn (first 64 (M.X.gOf "sealed tag hash" [List.ofFn c.proc.th, num c j, num c M.i, List.ofFn (markFrom M b c j)])) else []) ++
    Sealed.OnBytes.under (M.X.gOf "view stream" [List.ofFn (total ((peers M c).map (markFrom M b c))), List.ofFn c.proc.th, num c M.i]) (List.replicate 48 0 ++ m)
/-- The bytes y hold the inner reply, the sum that is due and a row of hashes, in which the own hash is right. -/
structure Passes (a : Held G) (y inner : Bytes) (l : List Dig) : Prop where
  whole : y = inner ++ (dueAt M b a).elim [] List.ofFn ++ l.flatMap List.ofFn
  count : l.length = (row a).length
  own : l.getD ((row a).idxOf M.i) 0 = first 64 (M.X.gOf "private" [(unframe inner).2 ++ (dueAt M b a).elim [] List.ofFn])
/-- The process ends with the word w, or in silence. -/
def Ends (w : Word G) (a : Held G) (o : Result G) : Prop := ∃ c, o = some (w, c, none) ∧ c.proc.live = false ∧ c.proc.t = a.proc.t ∧
  (c.proc.depth = 0 ↔ a.proc.depth = 0) ∧ (a.proc.depth ≠ 0 → c.proc.rid = a.proc.rid)
abbrev Drops (a : Held G) (o : Result G) : Prop := Ends .nothing a o
/-- The process goes to c, stores r and sends the inner message m: in the clear after the first reply, and sealed later. -/
def Sends (a c : Held G) (last : Bool) (m : Bytes) (r : Option (Record G)) (o : Result G) : Prop :=
  c.proc.t = a.proc.t ∧ c.proc.depth = a.proc.depth + 1 ∧ c.proc.live = !last ∧ c.about = a.about ∧
    (a.proc.depth ≠ 0 → c.proc.rid = a.proc.rid ∧ c.ring = a.ring ∧ 48 + m.length ≤ 2 ^ 25) ∧ ∃ w, o = some (w, c, r) ∧
      printed M.i (formOf M.W) (faceOf c.proc.memory 0) (M.placing c w) = .octets (if a.proc.depth = 0 then m else sealedOf M b c last m)
/-- What the wrapper reads of a process beside the state H. -/
structure Standing (p : Refine.Helped.Reshare.Fixed G) (a : Held G) (H : Here G) : Prop where
  (task : a.proc.t = p.t) (ok : p.t.Ok) (member : M.i ∈ everyone p.t) (fixed : p.new = a.about.2 ∧ p.kem = M.seeds M.i ∧ p.share = a.share)
  (listed : M.Listed p.new p.ρ) (live : a.proc.live = true) (depth : a.proc.depth = H.l.n)
  (waits : a.proc.depth ≠ 0 → a.proc.waits = true) (party : H.l.party = M.i) (owns : M.Owns b a.ring) (new : a.ring.new = p.t.receivers)
  (self : M.i ∈ p.t.receivers → H.keys M.i = [])
  begun : a.proc.depth ≠ 0 → H.l.sid = List.ofFn a.proc.rid ∧ H.l.digest = List.ofFn a.proc.th ∧
    ∀ j ∈ everyone p.t, j ≠ M.i → H.keys j = List.ofFn (M.keyAt b j (a.ring j))
/-- Each pair of the run has labels that bytes name. -/
def Paired (a : Held G) : Prop := ∀ j ∈ everyone a.proc.t, j ≠ M.i → Proper (a.ring j) a.proc.t.receivers M.i j ∧ Proper (a.ring j) a.proc.t.receivers j M.i
/-- An old party has sent its term, and only tags. -/
structure Resting (p : Refine.Helped.Reshare.Fixed G) (a : Held G) : Prop where
  (task : a.proc.t = p.t) (ok : p.t.Ok) (old : M.i ∈ p.t.parties) (sound : Refine.Helped.Sound p.t) (live : a.proc.live = true) (depth : a.proc.depth = 3 ∨ a.proc.depth = 4)
  (owns : M.Owns b a.ring) (new : a.ring.new = p.t.receivers) (paired : Paired M a) (batch : a.proc.memory.batch.isSome)
  run : ∃ c k s m l, a.proc.memory.phases 0 = some c ∧ c.party = M.i ∧ c.wait = some k ∧ c.log = (s, m) :: l ∧ s.echo = ∅ ∧ s.lists = false ∧
    c.transcript.past.length = a.proc.depth
variable (Beside : Wallet G → Refine.Helped.Reshare.Fixed G → Held G → Here G → Pos G → Prop) (p : Refine.Helped.Reshare.Fixed G)
/-- Past the commit point, where the state H has taken the reply and the steps go on as f. An old party rests after its message of round 4. -/
def GoesLate (a : Held G) (H : Here G) (keep : OutputShares) (f : PostCommit G Unit) (o : Result G) : Prop := match f with
  | .fail => Drops a o
  | .send y k => let H' := H.sending (y.body keep) y.echo y.lists y.spread y.step
      ∃ c, Sends M b a c false (H'.messageAt M.X (y.body keep)) none o ∧ H.l.digest = List.ofFn c.proc.th ∧
        if H'.IsLast then Resting M b p c ∧ c.proc.depth = 3 else Beside b p c H' (.late keep k)
  | .ask (.store key share) k => key = moved p.key p.ρ → k () = .send (storing' H.l.task) (afterStore p.key p.ρ) → let H' := H.sending {} H.l.task.receivers false false .other
      share keep = cut (5912, 2608) (share keep) ∧ M.i ∈ p.t.receivers ∧ ∃ c, Sends M b a c false (H'.messageAt M.X {})
        (some ({ key with runNo := code a.proc.rid }, share keep, ⟨fun j => if j ∈ G.members p.ρ then a.ring j else none, ∅⟩)) o ∧ Beside b p c H' (.stored keep)
  | _ => True
def Goes (a : Held G) (H : Here G) (r : Broadcast G) (l : Party G → Vals) (o : Result G) : Pos G → Prop
  | .early k _ => match k r l with
    | .send y k' => ∃ c, Sends M b a c false ((H.sent' y).messageAt M.X (y.body H.own)) none o ∧ Beside b p c (H.sent' y) (.early k' (y.step matches .commit))
    | .done κ => κ = kept H.l.task → GoesLate M b Beside p a (Refine.Helped.Reshare.passed H) (Refine.Helped.Reshare.keepAt H p.share)
        (.send (summing H.l.task H.l.party p.ρ) (afterSum H.l.task H.l.party p.key p.ρ)) o
    | _ => True
  | .late keep k => GoesLate M b Beside p a H keep (k r l) o
  | .stored _ => Ends (.octets [1]) a o
/-- The claims on the side of the process. -/
structure Besides : Prop where
  standing : ∀ b p a H y, Beside b p a H y → Standing M b p a H
  aged : ∀ b p a H y n, Beside b p a H y → Beside b p { a with proc.age := n } H y
  lasts : ∀ b b' p a H y, Grows b b' → Beside b p a H y → Beside b' p a H y
  /-- The start on the draw u, with the names κ and the keys that the party had, where the wallet holds the secret of each ciphertext. -/
  first : ∀ b S key ρ view share (κ : Ring G) (keys : Party G → Bytes) (u : Source) (sent : Party G → Ct) (old new : Bytes),
    let t : MoulinHelped.Task G := .reshare S key ρ
    let parts := taskParts M.X old new view t ++ [text "sealed"]; let nonce := M.asks b (.old κ (.nonce u))
    let H := greeting M.X M.i t parts (List.ofFn nonce) (List.ofFn (secretOf M u)) (listedKey ρ old new) keys
    t.Ok → M.i ∈ everyone t → view.length = 64 → M.Listed old key.committee → M.Listed new ρ → M.Knows b old key.committee → M.Knows b new ρ → key.committee ≠ ρ →
    M.Owns b κ → κ.new = t.receivers → (∀ j ∉ G.members key.committee, κ j = none) → (M.i ∈ t.receivers → (∀ j, κ j = none) ∧ ∀ j, keys j = []) →
    (M.i ∈ S → ∀ j ∈ S, j ≠ M.i → keys j = List.ofFn (M.keyAt b j (κ j))) →
    (∀ j ∈ mates M.i t, M.Made b (listing t (old, new) j) j (sent j) (H.sent j)) →
    Beside b ⟨S, key, ρ, new, M.seeds M.i, share⟩ ⟨{ t := t, source := u, nonce := nonce, parts := parts }, κ, share, sent, (old, new)⟩ H (.early (afterGreet t M.i) false)
  /-- Only replies are taken, and a reply that fails the outer tests ends the run. -/
  others : ∀ b p a H pos armed y, Beside b p a H pos → ¬ (y matches .reply _) → M.steps b armed a y = (none, b)
  fails : ∀ b p a H pos armed y, Beside b p a H pos → y.length < 2 ^ 60 → (∀ inner l, ¬ Passes M b a y inner l) →
    M.steps b armed a (.reply y) = (some (.nothing, { a with proc.live := false }, none), b)
  /-- A reply that passes the outer tests has the effect on the process that it has on the state beside it. -/
  replies : ∀ b p a H pos s armed y inner l seed, M.Keeps b → Beside b p a H pos → Shown M.X p s H pos → y.length < 2 ^ 60 → Passes M b a y inner l →
    let c := unframe inner; let z := M.steps b armed a (.reply y); Once z.2 → match H.testAt M.X c.1 c.2 with
    | .error _ => Drops a z.1
    | .ok x => Goes M z.2 Beside p a (keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)) (H.landingAt M.X x c.1).r (H.landingAt M.X x c.1).lst z.1 pos
  /-- An old party that rests makes the outer tests, moves its hash and sends an empty message, the last one after five replies. -/
  rests : ∀ b p a armed y, Resting M b p a → (∀ n, Resting M b p { a with proc.age := n }) ∧ (∀ b', Grows b b' → Resting M b' p a) ∧
    (¬ (y matches .reply _) → M.steps b armed a y = (none, b)) ∧ ∀ z, y = .reply z → z.length < 2 ^ 60 →
      ((∀ inner l, ¬ Passes M b a z inner l) → M.steps b armed a y = (some (.nothing, { a with proc.live := false }, none), b)) ∧
      ∀ inner l, Passes M b a z inner l → (M.steps b armed a y).2 = b ∧ ∃ c, Sends M b a c (a.proc.depth = 4) [] none (M.steps b armed a y).1 ∧
        List.ofFn c.proc.th = Refine.Helped.hashed M.X "view" [List.ofFn a.proc.th, (unframe inner).1, l.flatMap List.ofFn] ∧ (a.proc.depth = 3 → Resting M b p c)
end Machine.Move
def MoveReplies : Prop := ∀ (G : Setup) (M : Machine G), M.Ok → ∃ Beside, Machine.Move.Besides M Beside
end Refine.MoulinHelpedSealed.ChosenMoves
