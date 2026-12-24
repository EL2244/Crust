import MoulinHelped.Witness.PackedOnBytes.ReachZPlan
import MoulinHelped.Witness.PackedOnBytes.Spec
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit sumSet commonOf privateOf listed sumOf listOf at' ridOf)
open MoulinHelped.Approvals (hashOf)

abbrev tP (key : KeyInfo) : Task Tri := .batch univ key ⟨4, 2, 3, {1, 2, 3}⟩

variable (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (x : Vals)
  (given : Bool → Sit → Vals)
def commonP : Bytes := F.flatMap fun | .clear n => pack [(false, n)] x | f => commonOf t [f] b ν
def privateP (i : Sit) : Bytes := F.flatMap fun | .packed n => hubPiece t i n given | f => privateOf t [f] b ct i
def clearOf : Vals := (F.findSome? fun | .image _ => some 0 | .clear n => some (cut (Form.span [(false, n)]) x) | _ => none).getD 0
def heardP (rid : Bytes) (first : Option (Sit → ℕ)) : Broadcast Tri where
  sum := sumOf t F b
  word := clearOf F x
  list := listOf t F b
  nonces j := first.elim (.inr (integer ((listed t F j).elim [] fun f => pack (f.entry t j) ((b j).entry j)))) fun f => .inl (f j)
  sid n := rid.getD n 0
  audited := range t.audits
  aux := (commonP t F b ν x).map (·.val)
def gotAll (i : Sit) : Bool → Sit → Vals := fun d _ =>
  (F.findSome? fun | .packed n => some (placed t i n (hubPiece t i n given) d) | _ => none).getD 0

variable (B : ℕ → Sit → Message Tri) (X : ℕ → Vals) (h : Bytes → Dig) (parts : List Bytes)
def dgP : ℕ → Bytes | 0 => ridOf ν h parts | n + 1 => hashOf h "view" [dgP n, commonP t (at' t n) (B n) ν (X n)]
def WaitsP (j : Sit) (n : ℕ) (l : Link Tri) : Prop := l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.n = n ∧ l.attempts = 0 ∧
  l.start = 0 ∧ l.nonce = ν j ∧ (1 ≤ n → l.sid = ridOf ν h parts ∧ l.digest = dgP t ν B X h parts n ∧ l.apart = [])
end MoulinHelped.ByteMove.PkWit.Pass
