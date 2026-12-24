import Aggregate.Statement.QuantumKeys
import Aggregate.Statement.QuantumLattices
import Aggregate.Outer.Statement.Cells
import Aggregate.Proof.Moduli
/-! # Keyed functions for the points and values of the built schemes

`Statement.QuantumKeys` gives keyed functions for all finite sets, with numberings that it does not name. Here each step is
written out. A field is the ring of polynomials modulo a prime `p` and a named irreducible polynomial of degree `d`. A point
has a number below `p ^ d`, and its code has the digits of that number as coefficients. A value of `L` digits reads the
coefficients of `⌈L / d⌉` field elements in a row. So a key for `N` points has `N ⌈L / d⌉` elements of `d` digits, and a read
costs as many products in the field.

Limits. Lean counts no work. A field must hold the longest point, so its elements have 162 bits, or two or three
residues, for places, 9,565,938 bits for the salt functions of registered lists, and 28,697,814 bits for that of unregistered
keys and for the outer hash. At `2^64` queries the keyed
outer hash has a key of 2^89.8 bits and takes 2^129 products, about 2^158 steps on bits with fast products, which is
more than the counted comparisons of the database. The hash of the inner proof alone, whose inputs reach 2^30 bits, has no numbering here. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function Polynomial Moduli Digest.Family Iop.Compile
variable {Z V V' I T : Type} {p p' a b : ℕ} [Fact p.Prime] [Fact p'.Prime]

/-! ## Fields -/
variable (p) in
/-- A monic irreducible polynomial modulo `p`. -/
structure Modulus where (f : (ZMod p)[X]) (monic : f.Monic) (irreducible : Irreducible f)
/-- The moduli for bits, for the two primes of `Digest.P` and for the prime of the flat ring. -/
def binary (k : ℕ) : Modulus 2 := ⟨X ^ (2 * 3 ^ k) + X ^ 3 ^ k + 1, trinomial_monic k, trinomial_irreducible k⟩
@[inherit_doc binary] def cubic : Modulus 8380417 := ⟨X ^ 3 - C 2, monic_X_pow_sub_C _ three_ne_zero, cubic_first⟩
@[inherit_doc binary] def cubic' : Modulus 8257537 := ⟨X ^ 3 - C 2, monic_X_pow_sub_C _ three_ne_zero, cubic_second⟩
@[inherit_doc binary] def square : Modulus (2 ^ 41 - 1318911) := ⟨X ^ 2 - C 3, monic_X_pow_sub_C _ two_ne_zero, square_flat⟩
/-- Vectors of `L` residues modulo `p`, at points with the numbers `num`. -/
def Modulus.fields (M : Modulus p) (num : Z → ℕ) (L : ℕ) : Fields Z (Fin L → ZMod p) :=
  haveI := Fact.mk M.irreducible
  let d := M.f.natDegree
  { ι := Fin ((L + d - 1) / d), F _ := AdjoinRoot M.f
    size _ := .ofEquiv _ (AdjoinRoot.powerBasisAux' M.monic).equivFun.toEquiv.symm
    code _ z := .mk _ (∑ i ∈ Finset.range d, monomial i (num z / p ^ i : ℕ))
    out x n := if h : n / d < (L + d - 1) / d then (AdjoinRoot.modByMonicHom M.monic (x ⟨n / d, h⟩)).coeff (n % d) else 0 }
/-- The same fields, with the value read through `g`. -/
def Fields.map (F : Fields Z V) (g : V → V') : Fields Z V' := { F with out := g ∘ F.out }
/-- The fields of both, for pairs of values. -/
def Fields.pair (F : Fields Z V) (F' : Fields Z V') : Fields Z (V × V') where
  ι := F.ι ⊕ F'.ι
  F := Two F.F F'.F
  field | .inl i => F.field i | .inr i => F'.field i
  code | .inl i => F.code i | .inr i => F'.code i
  out x := (F.out fun i => x (.inl i), F'.out fun i => x (.inr i))

/-! ## Values -/
/-- A vector, cut into `a` rows of `b` places. -/
def rows (v : Fin (a * b) → T) (i : Fin a) (j : Fin b) : T := v (finProdFinEquiv (i, j))
/-- **Strings of bits,** as `m` words of `w` bits: hash values, streams and salts. -/
def bits (k : ℕ) (num : Z → ℕ) (m w : ℕ) : Fields Z (Fin m → Fin (2 ^ w)) :=
  ((binary k).fields num (m * w)).map fun v j => finFunctionFinEquiv (m := 2) (rows v j)
/-- **Vectors modulo a product of two primes,** by the Chinese remainder theorem. -/
def Modulus.both (M : Modulus p) (M' : Modulus p') (h : p.Coprime p') (num : Z → ℕ) (L : ℕ) : Fields Z (Fin L → ZMod (p * p')) :=
  ((M.fields num L).pair (M'.fields num L)).map fun v i => (ZMod.chineseRemainder h).symm (v.1 i, v.2 i)
section Coins
variable (q : Params) (B : Fields Z (Fin (q.width * (q.width * (q.n * (q.ηE * 2)))) → ZMod 2))
/-- The coins of an error, from bits. -/
def noise (v : Fin (q.n * (q.ηE * 2)) → ZMod 2) : Coins q q.ηE := fun u i => (rows (rows v u) i 0 = 1, rows (rows v u) i 1 = 1)
/-- The coins of a planted entry, and those of a reduction to Module-LWE, from residues and bits. -/
def entryCoins (Place : Type) [Fintype Place] (R : Fields Z (Fin (q.width * (q.rank * q.n)) → ZMod q.P)) :
    Fields Z (Lazy.family q Place).Coins :=
  (R.pair B).map fun v j => (fun t => .of (rows (rows v.1 j) t), fun r => noise q (rows (rows v.2 j) r))
@[inherit_doc entryCoins] def ownCoins (R : Fields Z (Fin (q.width * (q.width * q.n)) → ZMod q.P)) : Fields Z (Own q) :=
  (R.pair B).map fun v r c => (noise q (rows (rows v.2 r) c), .of (rows (rows v.1 r) c))
end Coins

/-! ## Points -/
/-- The number with the digits `l` in base `B`, lowest first, below a leading 1 that fixes the length. -/
def number (B : ℕ) (l : List ℕ) : ℕ := Nat.ofDigits B (l ++ [1])
/-- The numbers of an address of 8 bytes and of a string of bytes. -/
def address (x : Fin 8 → Fin 256) : ℕ := finFunctionFinEquiv x
@[inherit_doc address] def text (s : {s : Bytes // s.length ≤ a}) : ℕ := number 256 (s.1.map Fin.val)
/-- The sorts of an outer hash on at most `N` words, with digests of `h` words. -/
abbrev onWords (N h : ℕ) (Val Y Wit : Type) : Sorts := let W := Fin (2 ^ 64); let L := {l : List W // l.length ≤ N}
  { Row := L, Msg := L, Keys := L, Dig := Fin h → W, CV := Fin 8 → W, Val := Val, Y := Y, Wit := Wit, zero := 0 }
/-- An input as words: a tag, the fields of fixed length, and then the list. -/
def cellWords {N h : ℕ} {Val Y Wit : Type} : Cell (onWords N h Val Y Wit) → List ℕ
  | .leaf t x row => 0 :: t :: x :: row.1.map Fin.val
  | .node s l r => 1 :: s.tree :: s.height :: s.index :: (List.ofFn l ++ List.ofFn r).map Fin.val
  | .keys l => 2 :: l.1.map Fin.val
  | .round c i cv m => 3 :: c :: i :: (List.ofFn cv ++ m.1).map Fin.val
/-- The number of an input, with no identifier or with one that `id` writes as words. -/
def input {N h : ℕ} {Val Y Wit : Type} (id : I → Fin a → Fin (2 ^ 64)) (c : Option I × Cell (onWords N h Val Y Wit)) : ℕ :=
  number (2 ^ 64) (c.1.elim [0] (fun k => 1 :: (List.ofFn (id k)).map Fin.val) ++ cellWords c.2)

/-- **The written fields fit** each numbering of points below the size of the field. Maps and pairs keep this. -/
def Written : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (M : Modulus p) (Z : Type) (num : Z → ℕ) L, Injective num → (∀ z, num z < p ^ M.f.natDegree) →
    (M.fields num L).Fits ∧ ∀ i, Fintype.card ((M.fields num L).F i) = p ^ M.f.natDegree) ∧
  (∀ k, (binary k).f.natDegree = 2 * 3 ^ k) ∧
  ∀ (Z V V' : Type) [Fintype V] [Nonempty V] [Fintype V'] [Nonempty V'] (F : Fields Z V), F.Fits →
    (∀ g : V → V', Bijective g → (F.map g).Fits) ∧ ∀ F' : Fields Z V', F'.Fits → (F.pair F').Fits
/-- **The built types.** At places: streams, bits, residues for both moduli, and the coins made of them. Then the salt
function on strings of at most `64 · 16320` bytes, and the outer hash on at most `2 ^ 18` words. -/
def Fitted : Prop :=
  (∀ m w, (bits 4 address m w).Fits) ∧ (∀ L, ((binary 4).fields address L).Fits ∧
    Fields.Fits (V := Fin L → ZMod Digest.P) (cubic.both cubic' (by norm_num) address L) ∧ (square.fields address L).Fits) ∧
  (∀ (Z Place : Type) [Fintype Place] q (B : Fields Z _), B.Fits →
    (∀ R, R.Fits → (entryCoins q B Place R).Fits) ∧ ∀ R, R.Fits → (ownCoins q B R).Fits) ∧
  (bits 14 (text (a := 64 * 16320)) 56 8).Fits ∧
  ∀ (I Val Y Wit : Type) a (id : I → Fin a → Fin (2 ^ 64)) h m, Injective id → a ≤ 16 → h ≤ 16 →
    (bits 15 (input (N := 2 ^ 18) (h := h) (Val := Val) (Y := Y) (Wit := Wit) id) m 64).Fits
end Aggregate.Quantum.Tables
