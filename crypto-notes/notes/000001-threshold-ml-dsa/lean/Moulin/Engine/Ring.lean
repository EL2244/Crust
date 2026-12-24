import Common.Regularity.Proof.Ring
import Moulin.Engine.Base
import Moulin.Proof.Circuit.Base1
import Moulin.Statement.Field
import Moulin.Statement.Sampler
/-! # The engine's ring, distributions and programs

Elements lie in `O = ℤ[Z]/(Z^16384 + 1)`, and a step reduces them where it names a modulus. Modulo `P` the ring splits
into 16,384 cells, so one element carries that many shared values, and cells multiply as the ring does. Two subrings
occur, those of the powers of `Z^16` (degree 1,024) and of `Z^128` (degree 128). -/
open Common Common.Coin Moulin.Sampler
noncomputable section
namespace Moulin.Engine
open Classical Finset Polynomial
open Common (each gauss)
variable {Q' α ι : Type} {R : Q' → Type}

instance : Fact P.Prime := ⟨prime_P⟩

/-- The polynomial `X^n + 1`. -/
def cyc (n : ℕ) : ℤ[X] := X ^ n + C 1
theorem cyc_monic {n : ℕ} (h : n ≠ 0) : (cyc n).Monic := monic_X_pow_add_C 1 h
/-- The ring `ℤ[Z]/(Z^16384 + 1)`. -/
abbrev O := AdjoinRoot (cyc 16384)
/-- Its generator. -/
def Z : O := AdjoinRoot.root _
/-- The coefficient of `Z^i`. -/
def co (x : O) (i : ℕ) : ℤ := (AdjoinRoot.modByMonicHom (cyc_monic (by omega)) x).coeff i
/-- The element with the coefficient `v i` at `Z^(d i)`. -/
def poly (d : ℕ) (v : ℕ → ℤ) : O := ∑ i ∈ range (16384 / d), v i • Z ^ (d * i)
/-- `x` is the sum of `Z^j strand d j x` over `j < d`. -/
def strand (d j : ℕ) (x : O) : O := poly d fun i => co x (d * i + j)
/-- `x` lies in the subring of powers of `Z^d`. -/
def In (d : ℕ) (x : O) : Prop := strand d 0 x = x
/-- Applies `f` to each coefficient. -/
def onCo (f : ℤ → ℤ) (x : O) : O := poly 1 fun i => f (co x i)
/-- The infinity norm. -/
def size (x : O) : ℕ := (range 16384).sup fun i => (co x i).natAbs
/-- The squared length of a list of elements. -/
def len2 [Fintype ι] (v : ι → O) : ℤ := ∑ s, ∑ i ∈ range 16384, co (v s) i ^ 2
/-- The first 42 of the 128 strands of `x`. -/
def low (x : O) (j : Fin 42) : O := strand 128 j x
/-- The strand that holds the constant coefficient. -/
def fold (x : O) : O := strand 128 0 x
/-- The four primes of the ciphertext modulus. The first is dropped when a ciphertext is sent. -/
abbrev π0 : ℕ := 1125899906842033
/-- The second prime. -/
abbrev π1 : ℕ := 17179869041
/-- The third prime. -/
abbrev π2 : ℕ := 17179868977
/-- The fourth prime. -/
abbrev π3 : ℕ := 70368744176561
/-- The modulus of the fields Ua, Ub, Ca and Cb. The field Cm is modulo `Q`. -/
abbrev Q0 : ℕ := π1 * π2
/-- The modulus of the key for products. -/
abbrev QK : ℕ := π0 * π1 * π2
/-- The modulus of ciphertexts, of 164 bits. -/
abbrev Q : ℕ := π0 * π1 * π2 * π3
/-- The scale of the key for products. -/
abbrev Γ : ℤ := 29 * 2 ^ 54
/-- The scale of committed messages. -/
abbrev Θ : ℤ := 2 ^ 40
/-- `x` modulo `N`, centred. -/
def cen (N : ℕ) : O → O := onCo fun c => (c : ZMod N).valMinAbs
/-- `x` modulo `N`, in `[0, N)`. -/
def pos (N : ℕ) : O → O := onCo (· % N)
/-- The inverse of `a` modulo `Q`. -/
def invQ (a : ℤ) : ℤ := ((a : ZMod Q)⁻¹).val
/-- `a/b`, rounded with halves up. -/
def rnd (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)
/-- Each coefficient divided by `b` and rounded. -/
def rounded (b : ℤ) : O → O := onCo (rnd · b)
/-- Reduces modulo `QK` and rounds to the nearest multiple of `2^k`. -/
def cut (k : ℕ) : O → O := onCo fun c => rnd (c % QK) (2 ^ k) * 2 ^ k
/-- The element nearest to `x` that is `y` modulo `P`. -/
def near (x y : O) : O := x + cen P (y - x)
/-- The 16,384 cells of an element. -/
abbrev Cell := Fin 16384
/-- Cell `c` is the value at the root `ζ^(2c + 1)` of `Z^16384 + 1` modulo `P`. -/
def cell (x : O) (c : Cell) : Fp := ∑ e ∈ range 16384, co x e * 15719429494184 ^ ((2 * c.val + 1) * e)
/-- The element with these cells, centred modulo `P`. -/
def uncell (v : Cell → Fp) : O := poly 1 fun j =>
  (16384⁻¹ * ∑ c : Cell, v c * 15719429494184⁻¹ ^ ((2 * c.val + 1) * j)).valMinAbs

/-- `small` is the discrete Gaussian of deviation 4.2. `wide i last` is a wide Gaussian, made as a weighted sum of draws
of deviation 13.2. `around s c` is the discrete Gaussian of deviation `s` around `c`, which only proofs draw. -/
inductive Dist | small | wide (i last : ℕ) | around (s c : ℝ)
/-- The deviation and the centre of the ideal distribution. -/
def Dist.aim : Dist → ℝ × ℝ
  | small => (4.2, 0) | wide i last => (spread 13.2 (weights i last), 0) | around s c => (s, c)
/-- A draw from a cumulative table of deviation `s`, with `K` entries and `n` bytes. -/
def table (s : ℝ) (K n : ℕ) : Coin.Prog Q' R ℤ := (fun v : Fin n → Fin 256 =>
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < Sampler.c s K n k}
  if x % 2 = 1 then -size else size) <$> Coin.unif _
/-- The samplers that parties run. -/
def Dist.built : Dist → Coin.Prog Q' R ℤ
  | small => table 4.2 48 16
  | wide i last => (weights i last).foldl (fun acc (k : ℕ) => do pure ((← acc) + k * (← table 13.2 155 16))) (pure 0)
  | around .. => pure 0
/-- Uniform on `[0, N)`. -/
def below (N : ℕ) : Coin.Prog Q' R ℤ := .coin (N - 1) fun i => .ret i.val
/-- An element of the subring with a draw of `p` for each coefficient. -/
def elt (d : ℕ) (p : Coin.Prog Q' R ℤ) : Coin.Prog Q' R O := (fun v => poly d (nth v)) <$> each (16384 / d) fun _ => p
/-- One run of `p i` for each index `i`. -/
def family [Fintype ι] (p : ι → Coin.Prog Q' R α) : Coin.Prog Q' R (ι → α) :=
  (· ∘ Fintype.equivFin ι) <$> each _ fun i => p ((Fintype.equivFin ι).symm i)

/-- A call of the hash, a Gaussian draw, or a draw from any distribution on the natural numbers. -/
inductive Ask | hash (x : Bytes) | gauss (s c : ℝ) | pick (μ : PMF ℕ)
/-- An answer of the hash, an integer or a natural number. -/
abbrev Ask.Reply : Ask → Type | hash _ => Out | gauss .. => ℤ | pick _ => ℕ
/-- The programs of the engine. -/
abbrev M := Coin.Prog Ask Ask.Reply
/-- The distribution of the result when the hash is the function `H`. -/
def distM (H : Bytes → Out) : M α → PMF α
  | .ret a => .pure a
  | .coin n k => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => distM H (k i)
  | .ask (.hash x) k => distM H (k (H x))
  | .ask (.gauss s c) k => (gauss s c).bind fun z => distM H (k z)
  | .ask (.pick μ) k => μ.bind fun z => distM H (k z)
/-- The probability that the program returns true. -/
def PrM (H : Bytes → Out) (p : M Bool) : ℝ := (distM H p true).toReal
/-- The advantage of `D` against decision LWE of rank `k` over the subring of powers of `Z^d`, modulo `N`, with `m`
samples, and with secret and errors from the discrete Gaussian of deviation 3.2. -/
def lwe (H : Bytes → Out) (d N k m : ℕ) (D : (Fin m → Fin k → O) → (Fin m → O) → M Bool) : ℝ :=
  let A : M (Fin m → Fin k → O) := each m fun _ => each k fun _ => elt d (below N)
  let g : M O := elt d (Coin.call (Ask.gauss 3.2 0))
  |PrM H (do
      let A ← A; let s ← each k fun _ => g; let e ← each m fun _ => g
      D A fun i => pos N (∑ j, A i j * s j + e i)) -
    PrM H (do D (← A) (← each m fun _ => elt d (below N)))|
end Moulin.Engine
