import ExactSeeds.Statement.Values
/-! # The arithmetic before the message

All circuits of a batch start from a *line*: an integer whose bits are held in secret and whose residue modulo a prime is
hidden. Dealers enter numbers in bits, each tied to a residue, and a chain of adders forms the rows of a *code* over the
integers. A *fold* takes a line to a number near its residue. From folds come a uniform nonce, the exact rounding of the
commitment, uniform digits modulo `p`, the masks of slots and the two sharings of the key.

This file and `Statement.Circuits` hold these circuits as forms on bits, where a sum is exclusive or and a product is and,
with the claims on their values and on the distribution of what opens. They are Lemmas A1 to A4, A6 and A7 and section 7 of
proofs/yedoma.md, and `Statement.Sorting` holds Lemma A5.

A *tie* says that a number entered in bits is congruent to a residue held in secret, plus a public value. A *name* of a
residue is a number congruent to it. A *place* is a position in a vector of coefficients. A line or a place is *kept* if its
opened top digits are not zero, and *dropped* otherwise.

The claims are for true ties and true gates. Dealers may enter any bits, and no claim asks that a number be below its
modulus. Products, bits and rounds are not counted, so remarks such as "one product" or "linear" describe a form and are not
claims. Each distribution is for one kind of opening, on residues that serve once. `Statement.Batch` joins the circuits of a
batch to the wires that the games assume. It opens a difference in each attempt and takes the hidden summand of a gate as
given, and key generation stays ideal in the games of this folder. No game uses `NoDifference`, `GateHidden` or `KeyLaw`. The games that run key generation on
the engine, as in `Joined`, reach `KeyDigits` through `Statement.KeyBatch` and `Prep`. Nothing here is about shares, messages or checks. -/
noncomputable section
namespace ExactSeeds.Lines
open Classical Finset Common Matrix
open scoped BigOperators

/-! ## Bits and adders -/

abbrev Bit := ZMod 2
/-- Digit `i` of a number. -/
def bit (x i : ℕ) : Bit := (x / 2 ^ i : ℕ)
/-- The number with the digits `x 0, .., x (n - 1)`. -/
def num (n : ℕ) (x : ℕ → Bit) : ℕ := ∑ i ∈ range n, (x i).val * 2 ^ i
/-- The first `n` digits, and zeros above. -/
def below (n : ℕ) (x : ℕ → Bit) (i : ℕ) : Bit := if i < n then x i else 0
/-- The carry of a full adder, with one product. -/
def carryOut (a b c : Bit) : Bit := (a + c) * (b + c) + c
/-- The carries of a ripple of adders on two operands, with the carry `c` into digit 0. -/
def carry (x y : ℕ → Bit) (c : Bit) : ℕ → Bit
  | 0 => c
  | i + 1 => carryOut (x i) (y i) (carry x y c i)
/-- The digits that the ripple gives. -/
def add (x y : ℕ → Bit) (c : Bit) (i : ℕ) : Bit := x i + y i + carry x y c i
/-- The bit that says that digits `a` to `b` agree. -/
def agree (x : ℕ → Bit) (a b : ℕ) : Bit := ∏ i ∈ Ico a b, (1 + x i + x (i + 1))
/-- Bits in columns: `(i, a)` is the bit `a` at weight `2^i`. -/
abbrev Columns := Multiset (ℕ × Bit)
def Columns.value (s : Columns) : ℕ := (s.map fun x => x.2.val * 2 ^ x.1).sum
def Columns.at (s : Columns) (i : ℕ) : Multiset Bit := (s.filter (·.1 = i)).map (·.2)
/-- One step of an addition of many operands: a full adder on three bits of a column, or a new constant zero, which gives
half adders. No step reads the value of a bit. -/
inductive Step : Columns → Columns → Prop
  | full (s i a b c) : Step (s + {(i, a), (i, b), (i, c)}) (s + {(i, a + b + c), (i + 1, carryOut a b c)})
  | pad (s i) : Step s (s + {(i, 0)})

/-- The sum and the carry of three bits are the two digits of their count. -/
def FullAdder : Prop := ∀ a b c : Bit, a.val + b.val + c.val = (a + b + c).val + 2 * (carryOut a b c).val
/-- A ripple gives the digits of the sum, and its last carry is the top digit. -/
def Ripple : Prop :=
  (∀ (x y : ℕ) (c : Bit), add (bit x) (bit y) c = bit (x + y + c.val)) ∧
  ∀ (n : ℕ) (x y : ℕ → Bit) (c : Bit), num n x + num n y + c.val = num n (add x y c) + 2 ^ n * (carry x y c n).val
/-- Full adders in any order keep the sum. Once each column under `i` holds one bit at most, digit `i` is the sum of its
column, and the carry into the next digit is the sum of the products of two bits of this column. -/
def ManyOperands : Prop := ∀ s s' : Columns, Relation.ReflTransGen Step s s' → s'.value = s.value ∧
  ∀ i, (∀ j < i, (s'.at j).card ≤ 1) →
    bit s.value i = (s'.at i).sum ∧ bit s.value (i + 1) = (s'.at (i + 1)).sum + (s'.at i).esymm 2

/-! ## Lines -/

/-- A chain of adders on the numbers of columns `ι`. -/
inductive Chain (ι : Type) | col (d : ι) | add (a b : Chain ι) | neg (a : Chain ι) | two (a : Chain ι)
namespace Chain
variable {ι : Type} (n : ℕ)
/-- A bound on the result, for all numbers of `n` bits. -/
def most : Chain ι → ℕ
  | col _ => 2 ^ n - 1 | add a b => a.most + b.most | neg a => 2 ^ a.most.size - 1 | two a => 2 * a.most
/-- The digits of the result. All carries are kept, and a minus sign complements its operand. -/
def bits (v : ι → ℕ → Bit) : Chain ι → ℕ → Bit
  | col d => below n (v d)
  | add a b => Lines.add (a.bits v) (b.bits v) 0
  | neg a => below (a.most n).size fun i => 1 + a.bits v i
  | two a => fun i => if i = 0 then 0 else a.bits v (i - 1)
/-- The row of the code that the chain forms. -/
def row : Chain ι → ι → ℤ
  | col d => fun e => if e = d then 1 else 0 | add a b => a.row + b.row | neg a => -a.row | two a => 2 • a.row
/-- The constant that the complements leave. -/
def off : Chain ι → ℤ
  | col _ => 0 | add a b => a.off + b.off | neg a => 2 ^ (a.most n).size - 1 - a.off | two a => 2 * a.off
end Chain
/-- For all bits that dealers enter, a chain gives the digits of `T = (E V)ᵢ + offᵢ`, within its bound. -/
def Rows : Prop := ∀ (n : ℕ) (ι : Type) [Fintype ι] (c : Chain ι) (v : ι → ℕ → Bit),
  ∃ T : ℕ, c.bits n v = bit T ∧ T ≤ c.most n ∧ (T : ℤ) = ∑ d, c.row d * num n (v d) + c.off n

/-- A code: an integer matrix with rows `κ` and columns `ι`, each of which belongs to a dealer. -/
structure Code (P κ ι : Type) where (E : Matrix κ ι ℤ) (dealer : ι → P)
def Code.mod {P κ ι : Type} (c : Code P κ ι) (m : ℕ) : Matrix κ ι (ZMod m) := c.E.map (↑)
/-- The columns of the dealers outside any set of `f` parties have full rank modulo `m`. -/
def Code.Hides {P κ ι : Type} [Fintype κ] [Fintype ι] (c : Code P κ ι) (m f : ℕ) : Prop := ∀ C : Finset P, #C ≤ f →
  ((c.mod m).submatrix id (Subtype.val : {d // c.dealer d ∉ C} → ι)).rank = Fintype.card κ
/-- **Hidden lines** (Lemma A1). Each column of a dealer outside `C` holds a uniform piece of its own. Then the residues of all rows of
all groups `γ` of lines are uniform and independent, whatever the known parts of the columns are. -/
def HiddenLines : Prop := ∀ (m : ℕ) [Fact m.Prime] (P κ ι γ : Type) [Fintype κ] [Fintype ι] [Fintype γ] (c : Code P κ ι)
    (f : ℕ) (C : Finset P) (known : γ → ι → ZMod m), c.Hides m f → #C ≤ f →
  (unif (γ → ι → ZMod m)).map (fun r g => c.mod m *ᵥ fun d => known g d + if c.dealer d ∈ C then 0 else r g d) =
    unif (γ → κ → ZMod m)
/-- The summand of leader `d`: the values `r T` of the sets `T` of `f` parties in its group. -/
def summand {P R : Type} [Fintype P] [AddCommMonoid R] (f : ℕ) (L : Finset P) (group : Finset P → P) (r : Finset P → R)
    (d : P) : R := ∑ T ∈ powersetCard f univ with T ≠ L ∧ group T = d, r T
/-- **Leaders** (Lemma A1). Each set `T` of `f` parties has a value that all parties outside `T` know, so the `f` parties of `C` lack the
value of `C` alone. A line has `f` leaders `L`. Each other set goes to a leader that it lacks, and the line sums the value of
`L` and the leaders' summands. Then the lines are uniform and independent, one summand alone reads the hidden value, and
no member of `C` holds it. -/
def Leaders : Prop := ∀ (m : ℕ) [NeZero m] (P γ : Type) [Fintype P] [Fintype γ] (f : ℕ) (L : γ → Finset P) (C : Finset P),
  (∀ g, #(L g) = f) → #C = f → (∀ g T, #T = f → T ≠ L g → ∃ d ∈ L g, d ∉ T) ∧
  ∀ (group : γ → Finset P → P) (known : γ → Finset P → ZMod m),
    (∀ g T, #T = f → T ≠ L g → group g T ∈ L g ∧ group g T ∉ T) →
    let r (g : γ) (x : ZMod m) := Function.update (known g) C x
    (unif (γ → ZMod m)).map (fun x g => r g (x g) (L g) + ∑ d ∈ L g, summand f (L g) (group g) (r g (x g)) d) =
      unif (γ → ZMod m) ∧
    ∀ g x x' d, d ∈ C ∨ C = L g ∨ d ≠ group g C → summand f (L g) (group g) (r g x) d = summand f (L g) (group g) (r g x') d
/-- **A line absorbs a public value.** The columns `S` form an invertible matrix and take `Δ = E_S⁻¹ (D - off)` in their
ties, and the others take 0. Then `T ≡ E ξ + D`. -/
def Absorb : Prop := ∀ (m : ℕ) (P κ ι : Type) [Fintype κ] [Fintype ι] (c : Code P κ ι) (S : κ ↪ ι) (off : κ → ℤ)
    (D : κ → ZMod m) (ξ : ι → ZMod m) (V : ι → ℕ) (T : κ → ℕ), IsUnit ((c.mod m).submatrix id S).det →
  (∀ d, (V d : ZMod m) = ξ d + Function.extend S (((c.mod m).submatrix id S)⁻¹ *ᵥ (D - fun i => (off i : ZMod m))) 0 d) →
  (∀ i, (T i : ℤ) = ∑ d, c.E i d * V d + off i) → ∀ i, (T i : ZMod m) = (c.mod m *ᵥ ξ) i + D i
/-- A value less a hidden line is uniform and independent of the value. -/
def Difference : Prop := ∀ (A : Type) [AddCommGroup A] [Fintype A] (p : PMF A),
  (do let x ← p; let ξ ← unif A; pure (x, x - ξ)) = do let x ← p; let D ← unif A; pure (x, D)
/-- The coefficients of `X^s ∏ (1 + a X^e)` modulo `X^M - 1`. -/
def factors {M : ℕ} (s : ZMod M) : List (ZMod M × ℤ) → ZMod M → ℤ
  | [] => fun j => if j = s then 1 else 0
  | (e, a) :: l => fun j => factors s l j + a * factors s l (j - e)
/-- A circulant code. Its rows are the coefficients of `x₁ + X^s ∏ (1 + a X^e) (∑ X^r x_r)`, and party `i` holds entry `i` of
each vector. -/
def circulant {M t : ℕ} (s : ZMod M) (l : List (ZMod M × ℤ)) (r : Fin t → ZMod M) :
    Code (ZMod M) (ZMod M) (Option (Fin t) × ZMod M) where
  E i d := d.1.elim (if i = d.2 then 1 else 0) fun u => factors s l (i - d.2 - r u)
  dealer d := d.2
/-- `x₁ + X^8 (1 + X^6) (1 + X^2) x₂` for nine parties. -/
def code9 := circulant (M := 9) 8 [(6, 1), (2, 1)] ![0]
/-- `x₁ + X^15 (1 - X^4) (1 - X^6) (x₂ + X^16 x₃)` for seventeen parties. -/
def code17 := circulant (M := 17) 15 [(4, -1), (6, -1)] ![0, 16]
/-- `x₁ + X^23 (1 + X^5) (1 - X^18) (1 - X^6) x₂` for twenty-five parties with eight corrupt. -/
def code25 := circulant (M := 25) 23 [(5, 1), (18, -1), (6, -1)] ![0]
/-- `x₁ + X^15 (1 + X^23) (1 + X^16) (1 + X^22) (x₂ + X^10 x₃)` for twenty-five parties with twelve corrupt. -/
def code25' := circulant (M := 25) 15 [(23, 1), (16, 1), (22, 1)] ![0, 10]
/-- The matrix for cores: four rows for thirteen parties, each with one column. The specification takes a circulant code at 13. -/
def code13 : Code (Fin 13) (Fin 4) (Fin 13) := ⟨!![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1; 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1;
  0, 1, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 0; 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, 0, 0], id⟩
/-- The codes hide their rows from 4 of 9, 6 of 13, 8 of 17, and 8 or 12 of 25 parties, modulo `q` and modulo `p`. -/
def Rank9 : Prop := code9.Hides q 4 ∧ code9.Hides 1021 4
@[inherit_doc Rank9] def Rank13 : Prop := code13.Hides q 6 ∧ code13.Hides 1021 6
@[inherit_doc Rank9] def Rank17 : Prop := code17.Hides q 8 ∧ code17.Hides 1021 8
@[inherit_doc Rank9] def Rank25 : Prop :=
  (code25.Hides q 8 ∧ code25.Hides 1021 8) ∧ code25'.Hides q 12 ∧ code25'.Hides 1021 12

/-! ## The fold -/

/-- `L + δ (Q + 1)`, for `T = 2^n Q + L`. -/
def fold (n δ T : ℕ) : ℕ := T % 2 ^ n + δ * (T / 2 ^ n + 1)
/-- **Two names** (Lemma A2). The fold is `s + δ` or `s + 2^n` for the residue `s`, and the second name needs a small `s`. -/
def TwoNames : Prop := ∀ n m δ B T : ℕ, 2 ^ n = m + δ → T / 2 ^ n ≤ B → δ * (B + 1) < m →
  fold n δ T = T % m + δ ∨ (fold n δ T = T % m + 2 ^ n ∧ T % m < δ * (B + 1))
/-- The summand of the fold modulo `q`: the digits of `Q` from digit 13 up, and their complements below. -/
def summandQ (t : ℕ → Bit) (i : ℕ) : Bit := if i < 13 then 1 + t (23 + i) else t (23 + (i - 13))
/-- The digits of the fold modulo `q`. -/
def foldQ (t : ℕ → Bit) : ℕ → Bit := add (below 23 t) (summandQ t) 0
/-- The columns of the fold modulo `p`: `L + Q + 2 Q + 3`. -/
def foldP (t : ℕ → Bit) : Columns := ((range 10).val.map fun i => (i, t i)) + ((range 5).val.map fun i => (i, t (10 + i))) +
  ((range 5).val.map fun i => (i + 1, t (10 + i))) + {(0, 1), (1, 1)}
/-- The forms on bits give the fold: digit by digit modulo `q`, and as the sum of its columns modulo `p`. -/
def FoldBits : Prop :=
  (∀ T, T / 2 ^ 23 < 2 ^ 13 → summandQ (bit T) = bit (8191 * (T / 2 ^ 23 + 1)) ∧ foldQ (bit T) = bit (fold 23 8191 T)) ∧
  ∀ T, T / 2 ^ 10 < 2 ^ 5 → (foldP (bit T)).value = fold 10 3 T
end ExactSeeds.Lines
