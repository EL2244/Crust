import Refine.GlazeNamed.Statement.Carried
/-! # A written byte form of proofs

Form in Statement/Carried is any pair of functions. Here one pair is written out. Fields follow one another: elements have 6
bytes, a number has 7 bits in each byte, a list follows its length, and each position has a flag. Many strings decode to one proof. It is
not the crate's form, and the reduction still parses requests and replies by choice. -/
namespace Refine.Glaze.Play
open Rust
open Common (Bytes)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

/-- How values are written and read. -/
structure Coder (α : Type) where (put : α → Bytes) (get : Parse α)
namespace Coder
variable {α β : Type}
def byte : Coder (Fin 256) := ⟨([·]), fun | [] => none | b :: s => some (b, s)⟩
def score : Coder Score := ⟨(le 6 ·.val), (fun n : ℕ => (n : Score)) <$> Parse.num 6⟩
def putNat (n : ℕ) : Bytes := if n < 128 then [.ofNat _ n] else .ofNat _ (128 + n % 128) :: putNat (n / 128)
def getNat : Parse ℕ
  | [] => none
  | b :: s => if b.val < 128 then some (b.val, s) else (getNat s).map fun r => (b.val - 128 + 128 * r.1, r.2)
def nat : Coder ℕ := ⟨putNat, getNat⟩
def pair (a : Coder α) (b : Coder β) : Coder (α × β) := ⟨fun x => a.put x.1 ++ b.put x.2, do pure (← a.get, ← b.get)⟩
def option (a : Coder α) : Coder (Option α) := ⟨(·.elim [0] (1 :: a.put ·)), do if (← byte.get) = 0 then pure none else some <$> a.get⟩
def times (a : Coder α) : ℕ → Parse (List α)
  | 0 => pure []
  | n + 1 => do pure ((← a.get) :: (← a.times n))
def list (a : Coder α) : Coder (List α) := ⟨fun l => putNat l.length ++ l.flatMap a.put, do a.times (← nat.get)⟩
def vec (n : ℕ) [Inhabited α] (a : Coder α) : Coder (Fin n → α) := ⟨fun v => (List.ofFn v).flatMap a.put, (fun l j => l[j.val]!) <$> a.times n⟩
/-- A value is written as its image under f, and read back by g. -/
def under (a : Coder α) (f : β → α) (g : α → β) : Coder β := ⟨(a.put <| f ·), g <$> a.get⟩
instance : DecidablePred IsLater := fun _ => inferInstanceAs (Decidable (_ ∨ _))
/-- The later entries, as a matrix with zero at all other places. -/
def later : Coder Later := (vec 146 (vec 16 score)).under (fun y r c => if h : IsLater (r, c) then y ⟨_, h⟩ else 0) fun m c => m c.1.1 c.1.2
def column : Coder Column := (vec 4 (vec 16 score)).pair ((vec 24 byte).pair (vec 48 byte).list)
def proof : Coder Proof :=
  ((vec 48 byte).pair <| (vec 20 (vec 83 score)).pair <| later.pair <| ((vec 5 (vec 174 score)).pair (vec 5 (vec 57 score))).pair <|
    ((vec 6 (vec 221 score)).pair (vec 6 (vec 4 (vec 27 score)))).pair <| nat.pair (vec 8192 column.option)).under
    (fun π => (π.root, π.test, π.later, π.q, π.v, π.nonce, π.shown)) fun (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩
end Coder
def writeProof : Proof → Bytes := Coder.proof.put
def readProof (b : Bytes) : Option Proof := (Coder.proof.get.all b).toOption

/-- Witness: this pair is a Form, and for each class and list on rows of the table some functions with this form read all tables. -/
def Written : Prop := ∀ Y : Setup, Y.ρ ∈ rows → Y.Δ.OnRows → ∃ K : Calls Y, K.φ.enc = writeProof ∧ K.φ.dec = readProof

end Refine.Glaze.Play
