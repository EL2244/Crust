import Common.Projection.Statement
/-! # Graupel's key generation: what the checks after the MPC give

The MPC makes the secrets and holds them, with masks, modulo its prime P'. The first T parties then upload the public
table, the vector t and Shamir shares of the opening key. Two of the three coins of the check test the upload. The first gives a ternary matrix Π.
The uploaders show the projection of each group of ciphertext errors under a mask, and these projections must be short.
The second gives random linear *claims* modulo the primes of the table, modulo q and modulo the primes of Q. They test
that the shown projections, t and the shares fit the secrets that the MPC holds. A claim modulo a prime p is opened
modulo P' as digit sums: its weights are cut into balanced ternary digits, and each digit sum has a mask of its own.

This file states these checks as an experiment with two uniform coins, in which each value that the MPC opens is true.
The coins stand for the streams that a random oracle gives on a fresh coin of twelve values modulo P', read by rejection.
Lemma 2 of proofs/graupel-keygen.md pays for that step, and the third coin, with its MAC check, pays for false openings. The set of honest
parties is fixed at the start. The adversary fixes the upload and all masks before the coins, and answers the first coin
with projections of its choice. -/
noncomputable section
namespace Graupel.Keygen.Checks
open Classical Common Common.Projection Polynomial
open scoped ENNReal

/-- The chance of an event under a distribution. -/
def odds {α : Type} (d : PMF α) (E : α → Prop) : ℝ≥0∞ := mean d fun a => if E a then 1 else 0

/-! ## Balanced ternary digits -/

/-- The balanced residue of v modulo 3, in {-1, 0, 1}. -/
def bal (v : ℤ) : ℤ := (v + 1) % 3 - 1
/-- Digit k of v in balanced ternary. -/
def digit (v : ℤ) (k : ℕ) : ℤ := bal ((fun u => (u - bal u) / 3)^[k] v)
/-- Digit sum k of a claim: digit k of the centred weights w, applied to the values z, plus the mask of this digit,
modulo P'. A claim modulo p has one digit sum for each ternary digit of p. -/
def digitSum {P' p : ℕ} {ι : Type} [Fintype ι] (w : ι → ZMod p) (z : ι → ℤ) (mask : Fin (Nat.clog 3 p) → ZMod P')
    (k : Fin (Nat.clog 3 p)) : ZMod P' :=
  ((∑ i, digit (w i).valMinAbs k * z i : ℤ) : ZMod P') + mask k
/-- The centred values J_k, joined as ∑ 3^k J_k. -/
def joined {P' K : ℕ} (J : Fin K → ZMod P') : ℤ := ∑ k : Fin K, 3 ^ (k : ℕ) * (J k).valMinAbs

/-- The digit lemma. Let the values have l1 norm at most Z and each digit sum size at most J, with 2 (Z + J) < M. Then
the joined digit sums equal the centred weights on the values, over the integers, plus a term that the masks alone fix. -/
def Digits : Prop := ∀ (M p : ℕ) (ι : Type) [Fintype ι] (w : ι → ZMod p) (z : ι → ℤ)
    (mask : Fin (Nat.clog 3 p) → ZMod M) (Z J : ℤ), 0 < p → ∑ i, |z i| ≤ Z →
    (∀ k, |(digitSum w z mask k).valMinAbs| ≤ J) → 0 ≤ J → 2 * (Z + J) < M →
    joined (digitSum w z mask) = ∑ i, (w i).valMinAbs * z i + joined mask

/-! ## One claim -/

/-- A claim on ciphertexts draws a weight a_b for each group b and a vector β. If the differences d_b between shown and
true projections are not all 0, then ∑_b a_b (β · d_b) meets a value fixed before with chance at most 2/p. -/
def GroupClaim : Prop := ∀ (p : ℕ) [Fact p.Prime] (γ ι : Type) [Fintype γ] [Fintype ι] (d : γ → ι → ZMod p)
    (τ : ZMod p), d ≠ 0 →
    odds (unif ((γ → ZMod p) × (ι → ZMod p))) (fun c => ∑ b, c.1 b * ∑ r, c.2 r * d b r = τ) ≤ 2 / p
/-- A claim on t draws a vector β. If v is not 0, then β · v meets a value fixed before with chance 1/p. -/
def LineClaim : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (v : ι → ZMod p) (τ : ZMod p), v ≠ 0 →
    odds (unif (ι → ZMod p)) (fun β => ∑ i, β i * v i = τ) = 1 / p
/-- The value a at 0 and the values y i at the parties i in H lie on one polynomial of degree below T. -/
def OnPoly {p : ℕ} (T : ℕ) (H : Finset ℕ) (a : ZMod p) (y : ℕ → ZMod p) : Prop :=
  ∃ f : (ZMod p)[X], f.degree < T ∧ f.eval 0 = a ∧ ∀ i ∈ H, f.eval (i : ZMod p) = y i
/-- A claim on shares draws a vector β, and tests the weighted secret and the weighted points, each plus a value fixed
before. If the points of the parties in H do not share the secret a, the test passes with chance at most 1/p. -/
def ShareClaim : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (T : ℕ) (H : Finset ℕ) (a : ι → ZMod p)
    (y : ℕ → ι → ZMod p) (n₀ : ZMod p) (n : ℕ → ZMod p), (∀ i ∈ H, 0 < i ∧ i < p) →
    (¬ ∀ j, OnPoly T H (a j) fun i => y i j) →
    odds (unif (ι → ZMod p)) (fun β => OnPoly T H (∑ j, β j * a j + n₀) fun i => ∑ j, β j * y i j + n i) ≤ 1 / p

/-! ## Parameters -/

/-- The prime of the MPC. -/
def P' : ℕ := 16476570255361
/-- The 29 primes of the chain and the five special primes. The first six multiply to Q. -/
def prime : Fin 34 → ℕ := ![232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401,
  378273281, 1001566721, 268477441, 269660161, 1002355201, 95208961, 94026241, 1000975361, 536166401, 537349121,
  266506241, 19909121, 20697601, 21091841, 16360961, 21880321, 14784001, 24640001, 24837121, 13009921, 47308801,
  935925761, 931392001, 939079681, 939671041, 929420801]
/-- The number of claims on ciphertexts at each prime. -/
def count : Fin 34 → ℕ := ![5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  5, 5, 5, 5, 5]
/-- The primes of Q. -/
def primeQ (l : Fin 6) : ℕ := prime (l.castLE (by decide))
instance (l : Fin 34) : NeZero (prime l) := ⟨by revert l; decide⟩
instance (l : Fin 6) : NeZero (primeQ l) := inferInstanceAs (NeZero (prime _))

/-- The counts. Each count is the least c with (p/2)^c ≥ 2^133. There are 182 claims on ciphertexts, with 3,194 digit
sums, 90 digit sums for the six claims on t and 1,080 for the 60 claims on shares. The bound for one claim, raised to the number of
claims at one prime, is at most 2^-133.88 on ciphertexts, 2^-137.99 on t and 2^-277.83 on shares. -/
def Counts : Prop :=
  (∀ l, (prime l).Prime ∧ 2 ^ 133 * 2 ^ count l ≤ prime l ^ count l ∧
    prime l ^ (count l - 1) < 2 ^ 133 * 2 ^ (count l - 1)) ∧
  ∑ l, count l = 182 ∧ ∑ l, count l * Nat.clog 3 (prime l) = 3194 ∧ 6 * Nat.clog 3 q = 90 ∧
  ∑ l, 10 * Nat.clog 3 (primeQ l) = 1080 ∧
  (∀ l, (2 / prime l : ℝ≥0∞) ^ count l ≤ 2 ^ (-133.88 : ℝ)) ∧ (1 / q : ℝ≥0∞) ^ 6 ≤ 2 ^ (-137.99 : ℝ) ∧
  ∀ l, (1 / primeQ l : ℝ≥0∞) ^ 10 ≤ 2 ^ (-277.83 : ℝ)

/-! ## The upload -/

/-- The public layout: G groups of ciphertexts and X secret integers. Group b lives modulo the primes that it holds,
and boundSq b is the square of the bound on its error at 128 uploaders. Its mask is an integer combination of the
28,672 masks of projections. The opening key stands at the places key among the secrets. -/
structure Layout where
  (G X : ℕ)
  holds : Fin G → Finset (Fin 34)
  boundSq : Fin G → ℕ
  pick : Fin G → Fin 512 → Fin 28672 → ℤ
  key : Fin 15360 ↪ Fin X
/-- The modulus of a group. -/
def Layout.modulus (L : Layout) (b : Fin L.G) : ℕ := ∏ l ∈ L.holds b, prime l
/-- Each bound is positive and at most a quarter of its group's modulus. -/
def Layout.Fits (L : Layout) : Prop := ∀ b, 0 < L.boundSq b ∧ 16 * L.boundSq b ≤ L.modulus b ^ 2

/-- All that is fixed before the two coins: what the MPC holds, what was uploaded, and the public linear maps, which
the first coin of key generation has fixed by then. The maps are arbitrary, and Sized below is all that is
assumed of the fields. -/
structure Upload (L : Layout) where
  /-- The secrets that the MPC made, as integers. -/
  secret : Fin L.X → ℤ
  /-- Γ is centre + u, where centre is a function of the secrets and u is read as centred modulo P'. -/
  centre : Fin 128 → ℤ
  u : Fin 128 → ZMod P'
  /-- The masks of the projections of errors, and the masks of the two tests on lengths modulo P'. -/
  mask : Fin 28672 → ZMod P'
  (mask₂ mask₃ : Fin 512 → ZMod P')
  /-- The whole error of group b is ct b less the map lin b on the secrets and Γ, modulo the group's modulus. -/
  ct : Fin L.G → Fin 61440 → ℤ
  lin : Fin L.G → Fin 61440 → Fin L.X ⊕ Fin 128 → ℤ
  /-- The uploaded t, and the map from the secrets to A s₁ + s₂. -/
  t : Fin 1536 → ZMod q
  A : Fin 1536 → Fin L.X → ZMod q
  /-- The honest parties, their points modulo each prime of Q, and the opened part d of the opening key (o[ok] in the
  specification). -/
  honest : Finset ℕ
  point : (l : Fin 6) → ℕ → Fin 15360 → ZMod (primeQ l)
  d : Fin 15360 → ℤ
  /-- The masks of the digit sums, and the points of the joined masks of the claims on shares. -/
  digitMask : (l : Fin 34) → Fin (count l) → Fin (Nat.clog 3 (prime l)) → ZMod P'
  digitMaskT : Fin 6 → Fin (Nat.clog 3 q) → ZMod P'
  digitMaskS : (l : Fin 6) → Fin 10 → Fin (Nat.clog 3 (primeQ l)) → ZMod P'
  maskPoint : (l : Fin 6) → Fin 10 → ℕ → ZMod (primeQ l)

variable {L : Layout} (T : ℕ) (U : Upload L)

/-- Centred representatives modulo P'. -/
def centred {n : ℕ} (v : Fin n → ZMod P') (i : Fin n) : ℤ := (v i).valMinAbs
/-- The secrets and Γ, as integers. -/
def Upload.values : Fin L.X ⊕ Fin 128 → ℤ := Sum.elim U.secret (U.centre + centred U.u)
/-- The whole error of a group, to be read modulo the group's modulus. -/
def Upload.error (b : Fin L.G) (j : Fin 61440) : ℤ := U.ct b j - ∑ i, U.lin b j i * U.values i
/-- The squared length of an integer vector. -/
def lenSq {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, v i ^ 2

/-- The upload is false: a vector of masks is long, u is long, the error of some group is long, t is not A s₁ + s₂, or
modulo some prime of Q the honest points do not share the opening key less d. A bound is scaled by √(T/128). With fewer
than T honest parties the last case never holds, so nothing is said of shares. -/
def Upload.False : Prop :=
  T * 2 ^ 63 ≤ 128 * lenSq (centred U.mask) ∨ T * 2 ^ 69 ≤ 128 * lenSq (centred U.u) ∨
  (∃ b, T * L.boundSq b ≤ 128 * normSq (L.modulus b) (U.error b)) ∨
  (U.t ≠ fun r => ∑ i, U.A r i * U.secret i) ∨
  ∃ l, ¬ ∀ j, OnPoly T U.honest ((U.secret (L.key j) - U.d j : ℤ) : ZMod (primeQ l)) fun i => U.point l i j

/-! ## The coins and the tests -/

/-- The first coin: two bits for each entry of a ternary matrix of 512 rows and 61,440 columns. -/
abbrev Bits := Fin 512 → Fin 61440 → Fin 4
/-- The second coin: the weights of the claims on ciphertexts, on t and on shares. -/
abbrev Weights (L : Layout) :=
  ((l : Fin 34) → Fin (count l) → (Fin L.G → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) ×
    (Fin 6 → Fin 1536 → ZMod q) × ((l : Fin 6) → Fin 10 → Fin 15360 → ZMod (primeQ l))
/-- The shown projections, one vector of integers for each group. -/
abbrev Shown (L : Layout) := Fin L.G → Fin 512 → ℤ
/-- A shorter vector meets the first columns of the matrix. -/
def padded {n : ℕ} (v : Fin n → ℤ) (j : Fin 61440) : ℤ := if h : j.val < n then v ⟨j, h⟩ else 0

/-- Tests K1 to K3: the shown projections are short, and so are the projections of the masks and of u, which the
MPC opens modulo P' under masks of their own. -/
def Lengths (bits : Bits) (shown : Shown L) : Prop :=
  (∀ b, 128 * lenSq (shown b) ≤ 88 * T * L.boundSq b) ∧
  128 * normSq P' (Projection.image bits (padded (centred U.mask)) (centred U.mask₂)) ≤ 88 * T * 2 ^ 63 ∧
  128 * normSq P' (Projection.image bits (padded (centred U.u)) (centred U.mask₃)) ≤ 88 * T * 2 ^ 69
/-- The test on the size of each digit sum. -/
def Small {K : ℕ} (J : Fin K → ZMod P') : Prop := ∀ k, (J k).valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * T

/-- A claim on ciphertexts at prime l is the form ∑_b a_b β · (shown_b - Π error_b - mask_b), over the groups that hold
this prime. It is its total less its weights on the secrets, Γ and the masks. These are the weights. -/
def groupWeight (bits : Bits) (l : Fin 34) (c : (Fin L.G → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) :
    (Fin L.X ⊕ Fin 128) ⊕ Fin 28672 → ZMod (prime l)
  | .inl i => -∑ b with l ∈ L.holds b, c.1 b * ∑ r, c.2 r * (Projection.image bits (fun j => U.lin b j i) 0 r : ℤ)
  | .inr i => ∑ b with l ∈ L.holds b, c.1 b * ∑ r, c.2 r * (L.pick b r i : ℤ)
/-- The public total of a claim on ciphertexts. -/
def groupTotal (bits : Bits) (shown : Shown L) (l : Fin 34)
    (c : (Fin L.G → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) : ZMod (prime l) :=
  ∑ b with l ∈ L.holds b, c.1 b * ∑ r, c.2 r * (shown b r - Projection.image bits (U.ct b) 0 r : ℤ)
/-- Test K4 on ciphertexts: the digit sums of each claim are small and join to its total. -/
def Groups (bits : Bits) (shown : Shown L) (w : Weights L) : Prop := ∀ l k,
  let J := digitSum (groupWeight U bits l (w.1 l k)) (Sum.elim U.values (centred U.mask)) (U.digitMask l k)
  Small T J ∧ (joined J : ZMod (prime l)) = groupTotal U bits shown l (w.1 l k)
/-- Test K4 on t: the weights are β A on the secrets, and the total is β · t. -/
def Key (w : Weights L) : Prop := ∀ k,
  let J := digitSum (fun i => ∑ r, w.2.1 k r * U.A r i) U.secret (U.digitMaskT k)
  Small T J ∧ (joined J : ZMod q) = ∑ r, w.2.1 k r * U.t r
/-- Tests K4 and K5 on shares: the digit sums are small, and their joined value less β · d lies on one polynomial of
degree below T with the values that the parties list. The test here reads the lists of honest parties alone, so it
passes whenever the test on all lists passes. -/
def Shares (w : Weights L) : Prop := ∀ l k,
  let β := w.2.2 l k
  let J := digitSum β (fun j => U.secret (L.key j)) (U.digitMaskS l k)
  Small T J ∧ OnPoly T U.honest ((joined J : ZMod (primeQ l)) - ∑ j, β j * U.d j)
    fun i => ∑ j, β j * U.point l i j + U.maskPoint l k i
/-- All tests pass, where the adversary answers the first coin by the function answer. -/
def Passes (answer : Bits → Shown L) (c : Bits × Weights L) : Prop :=
  Lengths T U c.1 (answer c.1) ∧ Groups T U c.1 (answer c.1) c.2 ∧ Key T U c.2 ∧ Shares T U c.2

/-- What the MPC guarantees: the secrets and the centre of Γ have l1 norm at most 2^40. (The present parameters give
2^34.89, since the program's values are small integers.) Parties are numbered from 1 to 128. -/
def Upload.Sized : Prop := ∑ i, |U.secret i| + ∑ k, |U.centre k| ≤ 2 ^ 40 ∧ ∀ i ∈ U.honest, 1 ≤ i ∧ i ≤ 128

/-- The bound ε holds for the tests. -/
def SoundAt (tests : ∀ {L : Layout}, ℕ → Upload L → (Bits → Shown L) → Bits × Weights L → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ (L : Layout) (T : ℕ) (U : Upload L) (answer : Bits → Shown L), L.Fits → 1 ≤ T → T ≤ 128 → U.Sized → U.False T →
    odds (unif (Bits × Weights L)) (tests T U answer) ≤ ε
/-- The checks are sound: a false upload passes all tests with chance at most 2^-136.26 + 2^-133.88. That honest uploads
pass is not part of the claim. -/
def Sound : Prop := SoundAt Passes (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ))
end Graupel.Keygen.Checks
