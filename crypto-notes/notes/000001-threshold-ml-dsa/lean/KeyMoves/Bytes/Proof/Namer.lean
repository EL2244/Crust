import KeyMoves.Bytes.Proof.Parse

/-! # The oracles on bytes, answered from a table whose places are terms -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (G : Scene F)

variable (T) in
/-- The places of the table of the game, and terms. -/
abbrev Spot := Pos (On T) ⊕ Term T
abbrev Spot.Val (F : Frame T) : Spot T → Type := Two (fun _ => KeyMoves.Val (On T)) fun _ => Raw F
def Scene.laws : (z : Spot T) → PMF (Spot.Val F z) | .inl _ => unif _ | .inr σ => G.law σ
abbrev Deck (F : Frame T) := Prog (Spot T) (Spot.Val F)
def readTerm (σ : Term T) : Deck F (Raw F) := call (R := Spot.Val F) (.inr σ)
def readPos (z : Pos (On T)) : Deck F (Val (On T)) := call (R := Spot.Val F) (.inl z)

/-- What a move tells the namer: whether its hashes of cells are honest, which keys go under which streams, and toward which lines its slots go. -/
structure Mode (F : Frame T) where
  sealing : Bool := false
  plain : Key (On T) → ℕ → Option (Key (On T)) := fun _ _ => none
  toward : F.Slot → Key (On T) := fun _ => .common
structure Store (F : Frame T) where
  book : Book F := {}
  mode : Mode F := {}
  strs : Ora T → Option (Fin (2 ^ F.bits)) := fun _ => none
  vals : Pos (On T) → Option (Val (On T)) := fun _ => none
  coins : Place × Com (On T) × ℕ × ℕ → Option F.suite.Coins := fun _ => none
  links : F.Slot → Option (ℕ × GyreHelped.Links.Key) := fun _ => none
  seen : List (Pos (On T)) := []
  signed : List (Place × ℕ) := []
  /-- The terms in the order in which they were read. -/
  named : List (Term T) := []
def flip (a : Fin (2 ^ F.bits)) (n : ℕ) : Fin (2 ^ F.bits) := ⟨a ^^^ n % 2 ^ F.bits, Nat.xor_lt_two_pow a.2 (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
/-- A signature is valid, and an honest owner of the key has signed this digest. -/
def Scene.strict (signed : List (Place × ℕ)) (vk d σ : ℕ) : Bool :=
  F.suite.verify vk (F.suite.message d) σ && decide (∀ p < F.n, G.P.vk p = vk → (p, d) ∈ signed)

namespace Store
variable (u : Store F)
/-- Reads a term that was not read before, or else a spare one. -/
def fresh (σ : Term T) : Deck F (Raw F × Store F) := let σ := if u.book.Has σ then .spare u.named.length else σ
  (fun r => (r, { u with book.got := update u.book.got σ (some r), named := σ :: u.named })) <$> readTerm σ
/-- The term of a new call, and the string that is added to its entry. -/
def term : Ora T → Term T × ℕ
  | o@(.cell s _) => (if u.mode.sealing then .seal (u.book.key G s) else u.book.term G o, 0)
  | o@(.pad s i) => match u.mode.plain (u.book.key G s) i with
    | some x => (.cover (u.book.key G s) i x, u.book.bitsOf G x)
    | none => (u.book.term G o, 0)
  | o => (u.book.term G o, 0)
def seals : Ora T → List (Key (On T) × Cell (On T)) | .cell s c => if u.mode.sealing then [(u.book.key G s, c)] else [] | _ => []
def answer : (c : Call F) → Store F → Deck F (c.Ans × Store F)
  | .str o, u => match u.strs o with
    | some a => pure (a, u)
    | none => (fun r => let a := flip r.1.str (u.term G o).2
        (a, { r.2 with strs := update u.strs o (some a), book.sealed := u.book.sealed ++ u.seals G o })) <$> u.fresh (u.term G o).1
  | .val z, u => match u.vals z with
    | some a => pure (a, u)
    | none => match u.book.spot G z with
      | .inl y => if y ∈ u.seen then (fun r => (r.1.val, { r.2 with vals := update u.vals z (some r.1.val) })) <$> u.fresh (.spare u.named.length)
        else (fun a => (a, { u with vals := update u.vals z (some a), seen := y :: u.seen })) <$> readPos y
      | .inr σ => (fun r => (r.1.val, { r.2 with vals := update u.vals z (some r.1.val) })) <$> u.fresh σ
  | .coins p K j n, u => match u.coins (p, K, j, n) with
    | some a => pure (a, u)
    | none => (fun r => (r.1.coins, { r.2 with coins := update u.coins (p, K, j, n) (some r.1.coins) })) <$> u.fresh (.cap (.kept p (G.com K) j n))
  | .kem (.link x), u => match u.links x with
    | some a => pure (a, u)
    | none => do
      let r ← u.fresh (.cap (u.mode.toward x)); let s ← r.2.fresh (.sec (u.mode.toward x))
      let a := ((F.suite.enc (G.keys x.host).1 r.1.coins).1, s.1.secret)
      pure (a, { s.2 with links := update u.links x (some a) })
  | .kem (.open p c), u => pure (if h : ∃ x a, x.host = p ∧ u.links x = some (c, a) then h.choose_spec.choose else F.suite.dec (G.keys p).2 c, u)
  | .opens _, u => pure (none, u)
  | .sign p d, u => (fun r => (r.sig, { u with signed := (p, d) :: u.signed })) <$> readTerm (.sig u.signed.length p d)
  | .check vk d σ, u => pure (G.strict u.signed vk d σ, u)
end Store

/-- Calls of honest code, and the news of a mode. -/
abbrev Told (F : Frame T) := Call F ⊕ (Book F → Mode F)
abbrev Told.Ans : Told F → Type := Two Call.Ans fun _ => Unit
def namer : (c : Told F) → Store F → Deck F (c.Ans × Store F)
  | .inl c, u => Store.answer G c u
  | .inr f, u => pure ((), { u with mode := f u.book })
def lift {α : Type} (p : Prog (Call F) Call.Ans α) : Prog (Told F) Told.Ans α := p.via fun c => call (R := Told.Ans) (.inl c)
def tell (f : Book F → Mode F) : Prog (Told F) Told.Ans Unit := call (R := Told.Ans) (.inr f)

end KeyMoves.Bytes
