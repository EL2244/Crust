import Refine.MoulinHelped.Proof.Wire.Cuts
import Refine.MoulinHelped.Proof.Wire.Field
import MoulinHelped.Model.Bytes.Coordinator
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # How the coordinator's cuts of messages are read -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
variable {G : Setup}

/-- The form of a message and the reply where each field of the model is one field of the code, which holds in each round
but the fourth of resharing. -/
def formH (l : Link G) (j : Party G) (f : MoulinHelped.Field G) : List (Form × ℕ) := match f with
  | .ciphertexts .. => if j ∈ f.senders l.task then (f.targets l.task j).map fun _ => ([], 1568) else [] | f => sentForm l j f
def partsH (l : Link G) (j : Party G) (d : Bytes) : Option (ByteBlame.Parts G) := (cutBy (l.fields.flatMap (formH l j)) d).map fun p =>
  (l.fields.foldl (fun (o, p) f => let n := (formH l j f).length; (o ++ [(f, p.take n)], p.drop n)) ([], p)).1
def formedH (l : Link G) (m : Party G → ByteBlame.Parts G) : ByteBlame.View G := if l.n ≠ 0 then ByteBlame.formReply l m [] else
  { ByteBlame.formReply l m [] with own := fun j => l.fields.zipIdx.flatMap fun (f, n) => (f.sources l.task j).flatMap fun i =>
      ((m i)[n]?.elim [] (·.2)).getD ((f.targets l.task i).idxOf j) [] }
/-- The pieces of a field that hold its entry, and those that hold its tags. -/
def entryPart {α : Type} (f : MoulinHelped.Field G) (y : List α) : List α := if isTagged f then y.take 1 else y
def tagPart {α : Type} (f : MoulinHelped.Field G) (y : List α) : List α := if isTagged f then y.drop 1 else []
/-- p is a message of party j in the round of l, cut into fields and pieces of their forms. -/
def Parted (l : Link G) (j : Party G) (p : ByteBlame.Parts G) : Prop :=
  List.Forall₂ (fun (x : MoulinHelped.Field G × List Bytes) f => x.1 = f ∧ List.Forall₂ FitsPiece (formH l j f) x.2) p l.fields
def whole (p : ByteBlame.Parts G) : Bytes := p.flatMap (·.2.flatten)
/-- The bytes of the entry and of the tags in field number n. -/
def entryOf (p : ByteBlame.Parts G) (n : ℕ) : Bytes := p[n]?.elim [] fun x => (entryPart x.1 x.2).flatten
def tagsOf (p : ByteBlame.Parts G) (n : ℕ) : Bytes := p[n]?.elim [] fun x => (tagPart x.1 x.2).flatten
def messageSizes (l : Link G) (j : Party G) : List ℕ :=
  l.fields.flatMap fun f => [sizeOf' (entryPart f (formH l j f)), sizeOf' (tagPart f (formH l j f))]
/-- The cut c holds the message p of party j. -/
def MsgIs (l : Link G) (j : Party G) (c : wire.Cut) (p : ByteBlame.Parts G) : Prop := Parted l j p ∧ CutIs c (messageSizes l j) (whole p)
/-- The cuts hold the messages m of all parties, by place. -/
def CutsAre (l : Link G) (cuts : List wire.Cut) (m : Party G → ByteBlame.Parts G) : Prop :=
  List.Forall₂ (fun c j => MsgIs l j c (m j)) cuts (partyList l.task)
/-- The link of the follower is the coordinator's in all that the rounds read. -/
structure Alike (l l' : Link G) : Prop where
  (party : l'.party = l.party) (t : l'.task = l.task) (parts : l'.parts = l.parts) (n : l'.n = l.n) (start : l'.start = l.start)
  (attempts : l'.attempts = l.attempts) (rid : l'.sid = l.sid) (dg : l'.digest = l.digest) (nu : l'.ditherSalt = l.ditherSalt) (audited : l'.audited = l.audited)
  (fields : l'.fields = l.fields)
/-- What the coordinator writes into a reply: the word, and the piece of each party in a packed field. -/
def givenTo (l : Link G) (given : Bool → Party G → Vals) (j : Party G) (e : ℕ) : Bytes :=
  (vectors l.task e).flatMap fun x => let g := gotAt l.task j e x; MoulinHelped.pack [(x.2.1, g.length)] fun y => given x.1 j (g.getD y 0)
/-- The reply to the messages m, in each kind of session. -/
def formedAll (l : Link G) (m : Party G → ByteBlame.Parts G) (word : Bytes) (given : Bool → Party G → Vals) : ByteBlame.View G :=
  let t := l.task; let at' (j : Party G) (n : ℕ) := (m j)[n]?.elim [] (·.2)
  { common := (ByteBlame.formReply l m word given).common
    own := fun j => l.fields.zipIdx.flatMap fun (f, n) => (f.sources t j).flatMap fun i =>
      let k := (f.targets t i).idxOf j
      match f with
      | .deal _ | .ciphertexts .. => (at' i n).getD k [] | .echo .. => (at' i n).getD (k + 1) [] | .packed e => givenTo l given j e
      | .batched .. => MoulinHelped.pack (f.piece t).1 (codeword t.f (m i).toCoordinator (G.point j)) ++ (at' i n).getD (k + 1) [] | _ => [] }
/-- The word has the form of the round's field for it. -/
def WordFits (l : Link G) (word : Bytes) : Prop := ∀ f ∈ l.fields, routeOf f = .Word → ∀ x ∈ f.common l.task, FitsPiece x word
end Refine.Helped.Coordinator
