import Cost.Statement.Sponge
/-! # Kept states of a sponge: terms that the designs share

An adversary may keep a sponge's state after whole blocks of a query. It then pays for each block that it takes in, and for the
end of each query. A reduction must follow at a like price, by a code `step` for a block and a code `fin` for an end, joined
by a carry. `Cost.Statement.Kept` states this for one hash function. Each design states its own clause, with several sponges
and private oracles, over the terms below. Such a clause says something only with six duties. Each design shows them in its own folder.
1. The form of the state holds the state (`Wired`, at the same form and state).
2. The blocks are those of the true strings of each query, and a step reads no state.
3. The carry has a cap, and each lane pays a permutation, a copy and any fee of its oracle for each block.
4. The codes count in the length of the reduction, and one chain is fixed before the state.
5. The tables are all that `Truly` allows, and the lent shapes hold their answers (`Cost.Circuit.Lent.Fits`).
6. The value of `ans` exists under each true table that answers every call below, so that the clause does not hold as
   `none = none` alone. `Valued` gives this from `Quick` and `Pointwise`, and `Tables` gives such tables.

Premises: the oracle is a sponge whose state can be kept; the count of blocks, the lengths and the part that is read are
classical; a private key is laid with its blocks first; kept wires cost memory alone; copies, moves and
picks of kept states by an index in wires are priced by each design in words; a private last part from 1,083 bits on may take
one permutation that no number holds. -/
noncomputable section
namespace Cost.Kept
open Classical Common Val Circuit Shape
open Data (code)

/-- Answers to calls. A run has no value if it draws, or calls where the table is empty. -/
abbrev Table := Val ⊕ ℕ × Val → Option Val
def fixed {β : Type} (w : Table) : Run β → Option β
  | .ret b => some b | .draw .. => none | .ask x k => (w x).bind fun r => fixed w (k r)
/-- The value of code under a table. -/
def value (E : Library) (w : Table) (c : Code) (v : Val) : Option Val := (fixed w (run E c v)).map (·.1)
/-- Changes the last number of a key. -/
def tip (f : ℕ → ℕ) : Val → Val | num n => num (f n) | pair a b => pair a (tip f b)
/-- The polynomial at a row and a column of a matrix. -/
def poly (i A : Val) : Val := (snd^[min i.snd.nat 4] (snd^[min i.fst.nat 5] A).fst).fst
/-- Oracles 14 and 15 give one polynomial of a matrix, from below or private. After m blocks, oracle 16 calls below and oracle
17 + j calls the private oracle j, with the bits Λ of the named lane under the last number of the key, unless it is 0. For oracle 1 the key is the first
part, and the number of bits that it gives stays as it is. -/
def through (m : ℕ) (Λ : ℕ → ℕ) (w : Table) : Table
  | .inr (14, v) => (w (.inl v.snd)).map (poly v.fst) | .inr (15, v) => (w (.inr (2, v.snd))).map (poly v.fst)
  | .inr (j + 16, v) => let f (z : ℕ) := if z = 0 then 0 else Λ v.fst.nat + 2 ^ (1088 * m) * z
    match j with | 0 => w (.inl (tip f v.snd)) | 2 => w (.inr (1, pair (tip f v.snd.fst) v.snd.snd)) | j + 1 => w (.inr (j, tip f v.snd))
  | u => w u
/-- The permutations that give what is read of one polynomial. -/
def perms (d : Need) : ℕ := (d.span 24 256 + 1343) / 1344
/-- The two codes, the lanes for calls below, and all lanes. -/
structure Chain where (step fin : Code) (b r : ℕ)
variable (E : Library) (C : Chain)
/-- The carry and the lanes after m blocks of the number y. The designs take the empty table for w and 0 for s. -/
def Chain.kept (w : Table) (y : ℕ) (s : Val) : ℕ → Option (Val × (ℕ → ℕ))
  | 0 => some (num 0, 0)
  | m + 1 => (Chain.kept w y s m).bind fun u =>
    (value E (through m u.2 w) C.step (pair (pair (num m) (num (y / 2 ^ (1088 * m) % 2 ^ 1088))) (pair u.1 s))).map fun v =>
      (v.fst, fun i => u.2 i + 2 ^ (1088 * m) * ((snd^[i] v.snd).fst.nat % 2 ^ 1088))
/-- w answers each private call inside its distribution, and a call below only at a code, by a reply of at most ρ bits. -/
def Truly {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (ρ : ℕ) (w : Table) : Prop :=
  (∀ j v, ∃ r ∈ w (.inr (j, v)), r ∈ (E.law j v).support) ∧ ∀ v, ∀ r ∈ w (.inl v), ∃ x, ∃ u : R' x, code x = v ∧ code u = r ∧ r.size ≤ ρ
/-- **The value exists.** Let `ans` answer a query within its price and with no draw. Then it has a value under each true table
that answers every call below. -/
def Valued : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (E : Library) (M : Reduction)
  o o' k ρ b τ s w, Function.Injective (code : Q' → Val) → Law.Pointwise o o' k (M.layer E o : Layer I R α I' R' α').host →
  M.Quick R R' E o ρ b τ s → Truly E R' ρ w → (∀ x : Q', w (.inl (code x)) ≠ none) → ∀ x, o x → value E w M.ans (pair (code x) s) ≠ none
/-- Such tables exist, where each call has a reply that fits. -/
def Tables : Prop := ∀ (Q' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (E : Library) ρ,
  (∀ x, ∃ u : R' x, (code u).size ≤ ρ) → ∃ w, Truly E R' ρ w ∧ ∀ x : Q', w (.inl (code x)) ≠ none
/-- A control: code that draws has no value, so duty 6 is needed. -/
def Drawing : Prop := ∀ (E : Library) w j v, value E w (.draw j) v = none
end Cost.Kept
