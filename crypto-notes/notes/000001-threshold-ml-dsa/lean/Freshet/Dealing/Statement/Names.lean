import Common.MLDSA
/-! # Freshet: blocks under the name of a session

Sessions of the preparation may serve the same views of the chain, while the views game
(`Freshet.Statement.Views`) has one lock for each of its views. So the reduction to that game gives session `κ` the
keys `κ K, …, κ K + K - 1` with their views, and puts the number of the session in front of each block. This file says how
the views game reads such a block. The names belong to the reduction. No party of the preparation's game puts a name in
front of a block. At a vote the reduction knows the session, and at the end it finds the session from the card. At a call of
a block's digest it reads the session off the table behind `tab`, whose entries carry the numbers of their keys in this
game, and not in the specification or the code (`Dealing.Statement.Game`, smaller changes, and `Dealing.Statement.Unnumbered`).

All sessions share one grid. A session starts at a multiple of `L`, so a block has one place modulo `L` in each session that
serves it. So sessions that serve a common block have first views that agree modulo `L`, which the specification does not ask.

The setting of the views game holds `Recovers` as a field, so `Dealing.Statement.Game` imports its proof
(`Dealing.Proof.Names`). That claim holds for any rule of naming. `ReadsBack` says that these names keep sessions apart. -/
namespace Freshet.Dealing.Names
open Common

/-- Block `M` under the name of session `κ`: the digits of `κ` in base 255, lowest first (session 0 has none), a byte 255, and
the block. -/
def named (κ : ℕ) (M : Bytes) : Bytes := (Nat.digits 255 κ).map (Fin.ofNat 256) ++ 255 :: M
/-- The block with body `M` under key `j`, for `U` sessions of `K` keys with `L` views each. No reduction runs this function. It
serves the field `block_body` of the views game's setting alone, and it tests no view. -/
def block (U K L j : ℕ) (M : Bytes) : Bytes := if j < U * K ∧ 0 < L then named (j / K) M else M
/-- The number that the bytes before the first byte 255 give, and the bytes after it. -/
def number (b : Bytes) : ℕ := Nat.ofDigits 255 ((b.takeWhile (· ≠ 255)).map Fin.val)
def rest (b : Bytes) : Bytes := (b.dropWhile (· ≠ 255)).tail

variable {U : ℕ} (K L : ℕ) (first : Fin U → ℕ) (view : Bytes → ℕ)
/-- The session that the bytes `b` name, if they pass three tests: the number is that of a session, the bytes are the rest under
this name (so the last digit is not 0), and the rest is a block of one of the session's `K L` views, which start at view
`first κ * L` of the chain. This takes one pass over the bytes, one value of `first` and one run of `view`. -/
def session (b : Bytes) : Option (Fin U) :=
  if h : number b < U then
    if b = named (number b) (rest b) ∧ first ⟨_, h⟩ * L ≤ view (rest b) ∧ view (rest b) < first ⟨_, h⟩ * L + K * L then
      some ⟨_, h⟩
    else none
  else none
/-- The view of the views game that `b` names, or a number beyond the views of all keys. -/
def place (b : Bytes) : ℕ := match session K L first view b with
  | some κ => κ * K * L + (view (rest b) - first κ * L)
  | none => U * K * L
/-- The block behind the name. -/
def body (b : Bytes) : Bytes := if (session K L first view b).isSome then rest b else b

/-- A named block follows from its key and its body, as the views game asks of its setting. -/
def Recovers : Prop := ∀ (U K L : ℕ) (first : Fin U → ℕ) (view : Bytes → ℕ) (b : Bytes),
  block U K L (place K L first view b / L) (body K L first view b) = b
/-- **Names keep sessions apart.** A named block gives its name and block back. A block of view `v` of session `κ`, under the name
of `κ`, has the view `κ K L + v` in the views game and the block as its body. All other bytes lie beyond the views of all keys. -/
def ReadsBack : Prop := (∀ κ κ' M M', named κ M = named κ' M' → κ = κ' ∧ M = M') ∧
  ∀ (U K L : ℕ) (first : Fin U → ℕ) (view : Bytes → ℕ),
  (∀ (κ : Fin U) (v : Fin (K * L)) (M : Bytes), view M = first κ * L + v →
    place K L first view (named κ M) = κ * K * L + v ∧ body K L first view (named κ M) = M) ∧
  ∀ b, (¬ ∃ (κ : Fin U) (v : Fin (K * L)) (M : Bytes), b = named κ M ∧ view M = first κ * L + v) →
    place K L first view b = U * K * L
end Freshet.Dealing.Names
