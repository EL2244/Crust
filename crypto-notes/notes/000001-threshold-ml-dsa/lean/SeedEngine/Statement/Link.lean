import SeedEngine.Statement.Sharing
import SeedEngine.Statement.Chain

/-! # The engine on seeds: the link in the exponent

A *tie* says that a sum of numbers in bits equals a residue modulo `q`. The link tests all ties at once. A first coin gives
weights `λ`, each dealer notes a residue and inputs a quotient for each of `n_ρ` sums, a second coin gives exponents `χ`, and the
dealer proves that a product of *leaves* in a field `K` of characteristic 2 equals a power of a generator. The proof runs down
a tree of products, by a sumcheck in each layer. This file holds the integer forms, the tree and the claims on values, from sections 3 and
5 of `proofs/seed-engine.md`. An *own claim* is a form on values that the dealer knows.

`FirstCoin` and `SecondCoin` are counts on fixed values. `Statement.Ties` puts the two coins in order and gives the step from the sum
of `χ_t ε_t` to the exponents of the leaves. A call on an opened coin before it shows is not claimed. The tree has the order of
variables of `proofs/seed-engine.md`, where the new coin of a layer joins the point `u` at its end. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-! ## Sums and quotients -/

/-- A number from bits and weights. -/
def number {B : Type} [Fintype B] (w : B → ℕ) (β : B → Bool) : ℕ := ∑ i, w i * (β i).toNat

/-- `ε = Z - e - N - q (k - 1)`, for the sum `Z`, the note `e`, the number `N` and the quotient `k`. -/
def slack (q Z e N k : ℕ) : ℤ := Z - e - N - q * ((k : ℤ) - 1)

/-- The factor `â_l` in `[0, q)` of a number: the sum of `λ_ι a` over the ties, where `a ι` is its factor in tie `ι`, or zero. -/
def hat {q : ℕ} {T : Type} [Fintype T] (lam a : T → ZMod q) : ℕ := (∑ ι, lam ι * a ι).val

/-- **The tested residue** (the last display of Lemma 3). For dealers `p` with numbers `V p l`, factors `a p l ι` and sides `B ι`,
`Δ = Σ_ι λ_ι gap_ι + Σ_p (ν_p - N_p) - Σ_p ε_p` modulo `q`. -/
def TieError : Prop := ∀ (q : ℕ) [NeZero q] (D L T : Type) [Fintype D] [Fintype L] [Fintype T] (V : D → L → ℕ)
  (a : D → L → T → ZMod q) (B lam : T → ZMod q) (ν e : D → ZMod q) (N k : D → ℕ),
  ∑ p, (ν p + e p) - ∑ ι, lam ι * B ι =
    ∑ ι, lam ι * (∑ p, ∑ l, a p l ι * V p l - B ι) + ∑ p, (ν p - N p) -
      ∑ p, (slack q (∑ l, hat lam (a p l) * V p l) (e p).val (N p) (k p) : ZMod q)

/-- **The first coin.** If a gap is not zero, uniform weights cancel it against fixed values in all `n` sums with chance `q⁻ⁿ`. -/
def FirstCoin : Prop := ∀ (q n : ℕ) [Fact q.Prime] (T : Type) [Fintype T] (gap : T → ZMod q) (c : Fin n → ZMod q), gap ≠ 0 →
  mean (unif (Fin n → T → ZMod q)) (fun lam => ind (∀ t, ∑ ι, lam t ι * gap ι + c t = 0)) = 1 / (q : ℝ≥0∞) ^ n

/-- **Sizes.** A dealer has at most `2²⁰` numbers below `2²³`. For `q = 8380417`, any factors and note below `q`, any number
`N < q` and any 43 bits of a quotient give `|ε| < (q + 1) 2⁴³`. If `Z ≡ e + N`, the true quotient has 43 bits and gives `ε = 0`. -/
def Sizes : Prop := ∀ (L : Type) [Fintype L] (a V : L → ℕ) (e N : ℕ), Fintype.card L ≤ 2 ^ 20 → (∀ l, a l < 8380417) →
  (∀ l, V l < 2 ^ 23) → e < 8380417 → N < 8380417 →
    (∀ k < 2 ^ 43, |slack 8380417 (∑ l, a l * V l) e N k| < (8380417 + 1) * 2 ^ 43) ∧
    ((∑ l, a l * V l) ≡ e + N [MOD 8380417] →
      let k := (((∑ l, a l * V l : ℕ) - e - N : ℤ) / 8380417 + 1).toNat
      k < 2 ^ 43 ∧ slack 8380417 (∑ l, a l * V l) e N k = 0)

/-- **The second coin.** If the integers `ε_t` are not all zero and lie below `b` in size, uniform exponents modulo `n` cancel
them with chance at most `b / n`. -/
def SecondCoin : Prop := ∀ (n b : ℕ) [NeZero n] (T : Type) [Fintype T] (ε : T → ℤ), ε ≠ 0 → (∀ t, |ε t| < b) →
  mean (unif (T → ZMod n)) (fun χ => ind (∑ t, χ t * (ε t : ZMod n) = 0)) ≤ b / n

/-- The leaf `1 + β (w^η + 1)` of a bit `β`, or of a point of it. -/
def leaf {K : Type} [CommRing K] {n : ℕ} (w : K) (η : ZMod n) (β : K) : K := 1 + β * (w ^ η.val + 1)

/-- **Leaves.** If `w` has order `n`, the leaves of bits multiply to `w^y` exactly if `Σ η_i β_i = y` modulo `n`. -/
def Leaves : Prop := ∀ (K B : Type) [Field K] [CharP K 2] [Fintype B] (n : ℕ) [NeZero n] (w : K), orderOf w = n →
  ∀ (η : B → ZMod n) (β : B → Bool) (y : ZMod n),
    ∏ i, leaf w (η i) (β i).toNat = w ^ y.val ↔ ∑ i, η i * (β i).toNat = y

/-! ## The tree -/
section Tree
variable {K : Type} [CommRing K]

/-- The product of the `2^h` leaves below the node `x`. For `d` layers, `V_k` is `below V (d - k)` on lists of `k` bits. -/
def below (V : List Bool → K) : ℕ → List Bool → K
  | 0, x => V x
  | h + 1, x => below V h (x ++ [false]) * below V h (x ++ [true])

/-- The multilinear extension `Σ_x eq(u, x) V(x)`, over the lists `x` with the length of `u`, in characteristic 2. -/
def extend : List K → (List Bool → K) → K
  | [], V => V []
  | a :: u, V => (1 + a) * extend u (fun x => V (false :: x)) + a * extend u (fun x => V (true :: x))

/-- Bits as elements. -/
def elements (x : List Bool) : List K := x.map fun b => (b.toNat : K)

/-- The state of the proof: the point `u` of the layer, the coins `s` of its sumcheck so far, and the claimed value `c`. -/
structure Stage (K : Type) where
  u : List K
  s : List K
  c : K

namespace Stage

/-- The step ends a layer. -/
def Ends (t : Stage K) : Prop := t.u.length ≤ t.s.length

/-- The state after a part and its coin `z`. Inside a layer the part is `(t₁, t₂)`, and `c` becomes `t₀ + z t₁ + z² t₂` for
`t₀ = c + u_i (t₁ + t₂)`. At the end of a layer the part is `(A, B)`, `c` becomes `A + z (A + B)`, and `u` becomes `(s, z)`. -/
def step (t : Stage K) (part : K × K) (z : K) : Stage K :=
  if t.Ends then ⟨t.s ++ [z], [], part.1 + z * (part.1 + part.2)⟩
  else ⟨t.u, t.s ++ [z], t.c + t.u.getD t.s.length 0 * (part.1 + part.2) + z * part.1 + z ^ 2 * part.2⟩

/-- `Ṽ_{k+1}(s, y, b)`, for the layer `k` of the state, in a tree of `d` layers. -/
def child (t : Stage K) (V : List Bool → K) (d : ℕ) (y : List K) (b : K) : K :=
  extend (t.s ++ y ++ [b]) (below V (d - t.u.length - 1))

/-- The value that `c` should have. After the last layer it is the extension of the leaves at `u`. -/
def truth (t : Stage K) (V : List Bool → K) (d : ℕ) : K :=
  if t.u.length < d then
    extend (t.u.drop t.s.length) fun x => t.child V d (elements x) 0 * t.child V d (elements x) 1
  else extend t.u V

/-- The part that an honest dealer inputs. -/
def part (t : Stage K) (V : List Bool → K) (d : ℕ) : K × K :=
  if t.Ends then (t.child V d [] 0, t.child V d [] 1) else
    let a (X b : K) (x : List Bool) : K := t.child V d (X :: elements x) b
    (extend (t.u.drop (t.s.length + 1)) fun x => a 0 0 x * (a 0 1 x + a 1 1 x) + a 0 1 x * (a 0 0 x + a 1 0 x),
      extend (t.u.drop (t.s.length + 1)) fun x => (a 0 0 x + a 1 0 x) * (a 0 1 x + a 1 1 x))

/-- The state after `i` parts from the claim `c₀`. -/
def after (c₀ : K) (part : ℕ → K × K) (z : ℕ → K) : ℕ → Stage K
  | 0 => ⟨[], [], c₀⟩
  | i + 1 => (after c₀ part z i).step (part i) (z i)
end Stage

/-- The number of parts for `d` layers. -/
def parts (d : ℕ) : ℕ := d * (d + 1) / 2

/-- All own claims of a list hold: `A B = c` at the end of each layer, and `c` equals the extension of the leaves at the end. -/
def Accepts (V : List Bool → K) (d : ℕ) (c₀ : K) (part : ℕ → K × K) (z : ℕ → K) : Prop :=
  (∀ i < parts d, (Stage.after c₀ part z i).Ends → (part i).1 * (part i).2 = (Stage.after c₀ part z i).c) ∧
  (Stage.after c₀ part z (parts d)).c = extend (Stage.after c₀ part z (parts d)).u V
end Tree

/-- **The shape of the proof.** The points `u` and `s` read the coins only, `d` layers take `d (d + 1) / 2` parts, the first true
value is the product of all leaves, and the extension of leaves `1 + β a` is 1 plus the extension of `a β`. -/
def TreeShape : Prop := ∀ (K : Type) [CommRing K] [CharP K 2] (V : List Bool → K) (d : ℕ) (c₀ c₀' : K)
  (part part' : ℕ → K × K) (z : ℕ → K),
  (∀ i, (Stage.after c₀ part z i).u = (Stage.after c₀' part' z i).u ∧
    (Stage.after c₀ part z i).s = (Stage.after c₀' part' z i).s) ∧
  (∀ i < parts d, (Stage.after c₀ part z i).u.length < d ∧
    (Stage.after c₀ part z i).s.length ≤ (Stage.after c₀ part z i).u.length) ∧
  ((Stage.after c₀ part z (parts d)).u.length = d ∧ (Stage.after c₀ part z (parts d)).s = []) ∧
  (Stage.after c₀ part z 0).truth V d = ∏ x : List.Vector Bool d, V x.toList ∧
  ∀ (u : List K) (a β : List Bool → K), extend u (fun x => 1 + β x * a x) = 1 + extend u fun x => a x * β x

/-- **An honest dealer passes.** If `c` is true, the honest part meets `A B = c` at the end of a layer, and the next `c` is true
for each coin. -/
def TreeComplete : Prop := ∀ (K : Type) [CommRing K] [CharP K 2] (V : List Bool → K) (d : ℕ) (t : Stage K),
  t.u.length < d → t.s.length ≤ t.u.length → t.c = t.truth V d →
    (t.Ends → (t.part V d).1 * (t.part V d).2 = t.c) ∧
    ∀ z, (t.step (t.part V d) z).c = (t.step (t.part V d) z).truth V d

/-- **A step of the tree is sound.** If `c` is false, and the part meets `A B = c` at the end of a layer, a uniform coin makes
the next `c` true with chance at most `2 / |K|`. -/
def TreeSound : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] (V : List Bool → K) (d : ℕ) (t : Stage K) (part : K × K),
  t.u.length < d → t.s.length ≤ t.u.length → t.c ≠ t.truth V d → (t.Ends → part.1 * part.2 = t.c) →
    mean (unif K) (fun z => ind ((t.step part z).c = (t.step part z).truth V d)) ≤ 2 / Fintype.card K

/-- The list of one dealer, on values, with one depth for all names. Under each name there are leaves, a first claim and a mask
for each part. `Proving` in `Statement.Branches` has all dealers, earlier rounds and the calls of the engine. -/
structure Listing (Name Dg Str K : Type) where
  depth : ℕ
  leaves : Name → Dg → List Bool → K
  first : Name → Dg → K
  mask : Name → Dg → ℕ → K × K
  read : Str → K × K

/-- The leaves do not multiply to the first claim, and all own claims of the list hold. -/
def Listing.Fooled {Name Dg Str K : Type} [CommRing K] (L : Listing Name Dg Str K) (x : Name) (g : Dg) (t : List (Str × K)) : Prop :=
  t.length = parts L.depth ∧ ∏ y : List.Vector Bool L.depth, L.leaves x g y.toList ≠ L.first x g ∧
    Accepts (L.leaves x g) L.depth (L.first x g) (fun i => L.mask x g i + (t[i]?.map fun r => L.read r.1).getD 0)
      fun i => (t[i]?.map Prod.snd).getD 0

/-- **The tree under hashed coins.** With a classical oracle, and leaves and first claim fixed before the first call, a program with
at most `Q` calls in all proves a false product with chance at most `2 Q / |K| + 2 Q² / |Dg|`. -/
def TreeHashed : Prop := ∀ (Name Dg Str K : Type) [Fintype Dg] [Nonempty Dg] [Field K] [CharP K 2] [Fintype K]
  (L : Listing Name Dg Str K) (P : Prog _ (Hashing.Ans K) (Name × List Str)) (Q : ℕ),
    (Hashing.cheats _ (fun x g t => ¬ L.Fooled x g t) P).Calls (fun _ => true) Q →
      (Hashing.oracle _).law (Hashing.cheats _ (fun x g t => ¬ L.Fooled x g t) P) True ≤
        2 * Q / Fintype.card K + 2 * Q ^ 2 / Fintype.card Dg

end SeedEngine
