import Moulin.Engine.Reductions
/-! # The lattice commitment and its keys

This module defines the lattice commitment: its keys, its values, its openings, keys with a trapdoor and their
decoding, and the claims of hiding and binding. In the ideal setting each key is a uniform value, and each party of
each committee has a key of its own. A list holds a commitment value as its 1,792 numbers and an opening as the 36,352
bits of its randomness. The bound on the error of a key with a trapdoor costs 2^-431 per party. -/
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
open _root_.Common (each)
open _root_.Common (Closed odds)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {n : ℕ}

/-- The modulus p = 1,048,573 of the numbers in a commitment value. -/
abbrev p : ℕ := 1048573
/-- A commitment key has two parts. The first is a matrix A, given as 142 columns of 6 elements of O. The second is a
vector t of 142 elements of O. -/
abbrev ComKey := (Fin 142 → Fin 6 → O) × (Fin 142 → O)
/-- The committed message: 256 digits in base 4. -/
abbrev Digits := Fin 256 → Fin 4
/-- The randomness of a commitment: 142 rows of 256 bits. -/
abbrev Bits := Fin 142 → Fin 256 → Fin 2
/-- A commitment value: 7 rows of 256 numbers modulo p. -/
abbrev Value := Fin 7 → Fin 256 → ZMod p
/-- The element of O that `poly 64` builds from the entries of `v`, read as integers. -/
def small (v : Fin 256 → Fin n) : O := poly 64 (nth fun k => ((v k).val : ℤ))
/-- The lattice commitment to the digits `x` with randomness `r` under the key `K`. Its first six rows come from A applied
to `r`, and its last row is t applied to `r` plus 2^18 times `x`. Each row keeps the coefficient at degree 64·k for
each k, taken modulo p. -/
def com (K : ComKey) (x : Digits) (r : Bits) : Value := fun g k => (co (Fin.snoc (α := fun _ => O)
  (fun g => ∑ i, K.1 i g * small (r i)) (∑ i, K.2 i * small (r i) + 2 ^ 18 • small x) g) (64 * k) : ℤ)
/-- The table `v` as a list of numbers, row by row. -/
def flat {a b : ℕ} (v : Fin a → Fin b → ℕ) : List ℕ := (List.ofFn v).flatMap List.ofFn
/-- The commitment value `u` as a list of 1,792 numbers, row by row. -/
def Value.list (u : Value) : List ℕ := flat fun g k => (u g k).val
/-- The randomness `r` as a list of 36,352 bits, row by row. -/
def Bits.list (r : Bits) : List ℕ := flat fun i k => (r i k).val
/-- The digits `x` as a list of 256 numbers. -/
def Digits.list (x : Digits) : List ℕ := List.ofFn fun k => (x k).val
/-- The test of an opening (C5). It holds when `l` lists the bits of some randomness whose commitment to `x` under `K`
lists as `u`. -/
def Opens (K : ComKey) (u : List ℕ) (x : Digits) (l : List ℕ) : Prop := ∃ r : Bits, l = r.list ∧ u = (com K x r).list
/-- The 256 base-4 digits of `a`, lowest first. -/
def digits (a : ℕ) : Digits := fun k => .ofNat 4 (a / 4 ^ k.val)
/-- A party's piece of a toss. The piece is the number whose base-4 digits are the first 256 entries of `l`. -/
def piece (l : List ℕ) : Piece := (Nat.ofDigits 4 (l.take 256) : ℕ)
/-- The digits that commit to a check share `σ`. They are the base-4 digits of the sum over l of `σ` l · 2^(44·l). -/
def sigma (σ : Fin 3 → Moulin.Fp) : Digits := digits (∑ l, (σ l).val * 2 ^ (44 * l.val))

/-- A commitment key for each party of the setup `G`. -/
abbrev ComKeys (G : Setup) := Party G → ComKey
/-- The secret s of each party's key, as six elements of O. The secret is 0 for a uniform key. -/
abbrev Trap (G : Setup) := Party G → Fin 6 → O
/-- Draws a key with its secret. A uniform key has a uniform A and t, and its secret is 0. A key with a trapdoor has t =
A·s + e, with s and e drawn from the discrete Gaussian of width 3.2. The error e is replaced by 0 when the sizes of
its coefficients sum to more than 131,070. -/
def comKey (plant : Prop) : M (ComKey × (Fin 6 → O)) := do
  let u : M O := elt 64 (below p); let g : M O := elt 64 (Coin.call (Ask.gauss 3.2 0))
  let A ← each 142 fun _ => each 6 fun _ => u
  if plant then
    let s ← each 6 fun _ => g; let e ← each 142 fun _ => g
    let e := if ∑ i, ∑ k ∈ range 256, (co (e i) (64 * k)).natAbs ≤ 131070 then e else 0
    pure ((A, fun i => pos p (∑ j, A i j * s j + e i)), s)
  else pure ((A, ← each 142 fun _ => u), 0)
/-- Draws the keys of all parties with their secrets. Corrupt parties with index below `n` get keys with a trapdoor, and
all other parties get uniform keys. With `n` = 0, all keys are uniform. -/
def comKeys (n : ℕ) : M (ComKeys G × Trap G) :=
  (fun k => ((k · |>.1), (k · |>.2))) <$> family fun j => comKey (j ∈ G.C ∧ j.val < n)
/-- Decoding with the secret s of a key with a trapdoor. It reads the listed value l as six rows u and one row v. For each
k, it takes the coefficient at degree 64·k of v - s·u, adds 131,070, and reduces the result modulo p. It divides that
by 2^18, rounds down, and returns the result as digit k in base 4. -/
def read (s : Fin 6 → O) (l : List ℕ) : Digits := let row (g : ℕ) : O := poly 64 fun k => l.getD (256 * g + k) 0
  fun k => .ofNat 4 ((co (row 6 - ∑ g, s g * row g) (64 * k) + 131070) % p / 2 ^ 18).toNat
/-- Draws the keys for the reduction against party `c`. Party `c` gets the challenge key `x`, and corrupt parties with
index below `c` get keys with a trapdoor. -/
def challenged (c : Party G) (x : ComKey) : M (ComKeys G × Trap G) := (fun k => (Function.update k.1 c x, k.2)) <$> comKeys c

abbrev face (F : Face G) : Face G := ⟨F.Q, F.W, (ComKeys G × Trap G) × F.I, F.T, F.R, F.outer, F.box⟩
structure Keyed (F : Face G) (α : Type) where (K : After F α) (give : ComKeys G → K.σ → K.σ)
abbrev Keyed.on (V : Keyed F α) (k : M (ComKeys G × Trap G)) : After (face F) α :=
  ⟨V.K.σ, V.K.Z, V.K.V, V.K.ν, do let k ← draws k; let y ← V.K.init; pure ((k, y.1), V.give k.1 y.2), V.K.answer, V.K.enter,
    V.K.last⟩

def gap (K : ComKey) : ℝ := (∑ u : Value, |#{r : Bits | com K 0 r = u} / Fintype.card Bits - (1 : ℝ) / Fintype.card Value|) / 2
def gaps (K : ComKeys G) : ℝ≥0∞ := ∑ j ∈ univ \ G.C, .ofReal (gap (K j))
def Hiding : Prop := mean (distM 0 (comKey False)) (fun k => .ofReal (gap k.1)) ≤ 1 / 2 ^ 257
def Binding : Prop := ∀ k ∈ (distM 0 (comKey True)).support, ∀ u x l, Opens k.1 u x l → x = read k.2 u
def fit (K : ComKey) (x : Digits) (u : Value) : PMF Bits := given (unif Bits) fun r => com K x r = u
def Swaps : Prop := ∀ K x (g : Value → Bits → ℝ≥0∞), (∀ u r, g u r ≤ 1) →
  let a := mean (unif Bits) fun r => g (com K x r) r
  let b := mean (unif Value) fun u => mean (fit K x u) (g u)
  a ≤ b + .ofReal (gap K) ∧ b ≤ a + .ofReal (gap K)
def Bound (k : ComKeys G × Trap G) : Prop := ∀ j ∈ G.C, ∀ u x l, Opens (k.1 j) u x l → x = read (k.2 j) u
def Planted : Prop := ∀ G : Setup, (∀ k ∈ (distM 0 (comKeys (G := G) G.n)).support, Bound k) ∧
  mean (distM 0 (comKeys (G := G) G.n)) (fun k => gaps k.1) ≤ G.n / 2 ^ 257
def Plants : Prop := ∀ (G : Setup) (Φ : ComKeys G → Closed Bool), odds (draws (comKeys 0) >>= fun k => Φ k.1) ≤
  ∑ c ∈ G.C, learning 64 p 6 142 (fun x => draws (challenged c x) >>= fun k => Φ k.1) + G.n / 2 ^ 431 +
    odds (draws (comKeys G.n) >>= fun k => Φ k.1)
def Lemma4 : Prop := Hiding ∧ Binding ∧ Swaps ∧ Planted ∧ Plants ∧ Function.Injective sigma
end MoulinUnaided.Whole.LatticeCommit
