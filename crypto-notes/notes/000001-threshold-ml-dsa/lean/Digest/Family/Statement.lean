import Digest.Statement

/-!
# The extractable digest as a family

The digest of Digest.Statement, for any degree, modulus and shape, on tables of matrices. Bounds on digits may vary
from coefficient to coefficient. Three members follow: the module form, a ring form of degree 4,096 in which a
signature is one polynomial and a key has one pair of ring elements, and the part of that ring digest that the form
near category 3 shows. Statement/Formats.lean says how the ring members draw a pair, interleave digits and round
coefficients. The order of their words and their code are not modelled.
-/

namespace Digest.Family

open Finset Matrix

/-- A key's matrix has rank + width rows and width columns over ℤ_P[X]/(X^n + 1), and the digits form a matrix of
width rows and cols columns. A place whose bound is zero holds no digit, and the lower block of the digest leaves it
out. An opening may leave a remainder up to ρ at an upper coefficient and ρ' at a lower one. Λ is the decoding step,
the secret and the errors come from CBD_ηK and CBD_ηE, and a digest covers at most limit signers. -/
structure Params where
  (n P rank width cols Λ : ℕ)
  [degree : NeZero n] [modulus : NeZero P]
  bound : Fin width → Fin cols → Fin n → ℕ
  (ρ ρ' ηK ηE limit : ℕ)
attribute [instance] Params.degree Params.modulus

variable (p : Params) {ι : Type}

abbrev RZ := Poly p.n ℤ
abbrev RP := Poly p.n (ZMod p.P)
abbrev Row := Fin p.rank ⊕ Fin p.width
abbrev KeyMatrix := Matrix (Row p) (Fin p.width) (RP p)
abbrev Digits := Matrix (Fin p.width) (Fin p.cols) (RZ p)
abbrev Value := Matrix (Row p) (Fin p.cols) (RP p)
abbrev Trapdoor := Matrix (Fin p.width) (Fin p.rank) (RZ p)
def red {m k : Type} (A : Matrix m k (RZ p)) : Matrix m k (RP p) := A.map (Poly.map (Int.castRingHom _))
/-- The middle of the range from 0 to b, rounded up. It also bounds the distance to either end. -/
def half (b : ℕ) : ℕ := (b + 1) / 2

def InRange (X : Digits p) : Prop := ∀ c g u, 0 ≤ X c g u ∧ X c g u ≤ p.bound c g u
/-- The most that rounding may drop at a place of the digest, or none if the digest leaves the place out. -/
def allowance : Row p → Fin p.cols → Fin p.n → Option ℕ
  | .inl _, _, _ => some p.ρ
  | .inr c, g, u => if p.bound c g u = 0 then none else some p.ρ'
/-- The digits open the digest: their exact sum is D plus an allowed remainder at each place that D shows. -/
def Opens (M : ι → KeyMatrix p) (s : Finset ι) (D : Value p) (X : ι → Digits p) : Prop :=
  (∀ j ∈ s, InRange p (X j)) ∧ ∀ t g u, ∀ b ∈ allowance p t g u,
    ∃ τ : ℕ, τ ≤ b ∧ D t g u + τ = (∑ j ∈ s, M j * red p (X j)) t g u
/-- The lower block of each matrix is K G + E, plus Λ on the diagonal at j. -/
def Encrypts [DecidableEq ι] (M : ι → KeyMatrix p) (s : Finset ι) (j : ι) (K : Trapdoor p)
    (E : ι → Matrix (Fin p.width) (Fin p.width) (RZ p)) : Prop :=
  ∀ i ∈ s, (M i).toRows₂ = red p K * (M i).toRows₁ + red p (E i) + if i = j then p.Λ • 1 else 0
/-- K is a trapdoor for j by the greatest sizes of K and of the errors. -/
def IsTrapdoor [DecidableEq ι] (M : ι → KeyMatrix p) (s : Finset ι) (j : ι) (K : Trapdoor p) : Prop :=
  j ∈ s ∧ #s ≤ p.limit ∧ (∀ r t u, |K r t u| ≤ p.ηK) ∧
    ∃ E, Encrypts p M s j K E ∧ ∀ i ∈ s, ∀ r c u, |E i r c u| ≤ p.ηE
/-- K is a trapdoor for j by sums of sizes: at each place of a digit, the greatest noise is under Λ / 2. -/
def IsNarrow [DecidableEq ι] (M : ι → KeyMatrix p) (s : Finset ι) (j : ι) (K : Trapdoor p) : Prop :=
  j ∈ s ∧ ∃ E, Encrypts p M s j K E ∧ ∀ c g u, p.bound c g u ≠ 0 →
    2 * (∑ i ∈ s, ∑ a, ∑ v, |E i c a (u - v)| * half (p.bound a g v) + ∑ t, (∑ v, |K c t v|) * half p.ρ +
      half p.ρ') < p.Λ
/-- Centre, decrypt and round. G is the sum of the set's matrices. -/
def decode (K : Trapdoor p) (G : KeyMatrix p) (D : Value p) : Digits p :=
  let C : Value p := D + red p (.of fun t _ => .of fun _ => (half (t.elim (fun _ => p.ρ) fun _ => p.ρ') : ℕ)) -
    G * red p (.of fun c g => .of fun u => (half (p.bound c g u) : ℕ))
  let phase : Matrix (Fin p.width) (Fin p.cols) (RP p) := C.toRows₂ - (red p K * C.toRows₁ :)
  .of fun c g => .of fun u => if p.bound c g u = 0 then 0 else
    (ZMod.val (phase c g u + ((p.Λ * half (p.bound c g u) + p.Λ / 2 : ℕ) : ZMod p.P)) / p.Λ : ℕ)

/-- The modulus holds one step for each value of a digit. -/
def Room : Prop := ∀ c g u, p.Λ * (p.bound c g u + 1) ≤ p.P
/-- The worst noise of limit signers is under Λ / 2. -/
def Slack : Prop := ∀ g,
  2 * (p.limit * p.ηE * ∑ a, ∑ v, half (p.bound a g v) + p.rank * p.n * p.ηK * half p.ρ + half p.ρ') < p.Λ

/-- **Decoding**, with no chance of failure. -/
def Decoding : Prop := Room p → Slack p →
  ∀ {ι : Type} [DecidableEq ι] (M : ι → KeyMatrix p) (s : Finset ι) (j : ι) (K : Trapdoor p) (D : Value p)
    (X : ι → Digits p), IsTrapdoor p M s j K → Opens p M s D X → decode p K (∑ i ∈ s, M i) D = X j
/-- **Decoding by sums of sizes**, for sets of any size. It serves the members at limits where Slack fails. -/
def DecodingNarrow : Prop := Room p →
  ∀ {ι : Type} [DecidableEq ι] (M : ι → KeyMatrix p) (s : Finset ι) (j : ι) (K : Trapdoor p) (D : Value p)
    (X : ι → Digits p), IsNarrow p M s j K → Opens p M s D X → decode p K (∑ i ∈ s, M i) D = X j

/-! ## Module-LWE and the planted table -/

/-- The coins of a polynomial from CBD_η, and the polynomial that they give. -/
abbrev Coins (η : ℕ) := Fin p.n → Fin η → Bool × Bool
instance (η : ℕ) : Fintype (Coins p η) := inferInstance
instance (η : ℕ) : Nonempty (Coins p η) := inferInstance
instance : Fintype (RP p) := inferInstance
@[inherit_doc Coins]
def small {η : ℕ} (b : Coins p η) : RZ p := .of fun u => ∑ i, (((b u i).1.toNat : ℤ) - (b u i).2.toNat)
/-- The coins of one row of the trapdoor. -/
abbrev Secret := Fin p.rank → Coins p p.ηK
/-- ⟨k, a⟩ + e. -/
def lwe (k : Secret p) (a : Fin p.rank → RP p) (e : Coins p p.ηE) : RP p :=
  ∑ t, Poly.map (Int.castRingHom _) (small p (k t)) * a t + Poly.map (Int.castRingHom _) (small p e)
/-- One sample (a, b) for each index. -/
abbrev Samples (I : Type) := I → (Fin p.rank → RP p) × RP p

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Samples under one secret, with uniform a and fresh errors. -/
noncomputable def realSamples (I : Type) [Fintype I] [DecidableEq I] : PMF (Samples p I) :=
  (PMF.uniformOfFintype (Secret p × (I → (Fin p.rank → RP p) × Coins p p.ηE))).map fun z i =>
    ((z.2 i).1, lwe p z.1 (z.2 i).1 (z.2 i).2)
/-- Decisional Module-LWE of the given rank, with secret from CBD_ηK and errors from CBD_ηE. Rank 1 is ring-LWE. The
claims below hold for all parameters, so they have content only where this problem is hard. -/
noncomputable def mlweAdv (D : Samples p I → PMF Bool) : ℝ :=
  |chance ((realSamples p I).bind D) - chance ((PMF.uniformOfFintype (Samples p I)).bind D)|
/-- The matrix whose column c is a c over the values b r c. -/
def stack (a : Fin p.width → Fin p.rank → RP p) (b : Fin p.width → Fin p.width → RP p) : KeyMatrix p :=
  fromRows (.of fun t c => a c t) (.of b)
/-- A trapdoor K with a table of matrices, one for each place, with G' = K G + E. -/
noncomputable def world (A : Type) [Fintype A] [DecidableEq A] : PMF (Trapdoor p × (A → KeyMatrix p)) :=
  (PMF.uniformOfFintype ((Fin p.width → Secret p) ×
    (A → Fin p.width → (Fin p.rank → RP p) × (Fin p.width → Coins p p.ηE)))).map
    fun z => (.of fun r t => small p (z.1 r t), fun α =>
      stack p (fun c => (z.2 α c).1) fun r c => lwe p (z.1 r) (z.2 α c).1 ((z.2 α c).2 r))
/-- Marks the place α: adds Λ on the diagonal of its lower block. -/
def shift (α : A) : Equiv.Perm (A → KeyMatrix p) := Equiv.addRight (Pi.single α (fromRows 0 (p.Λ • 1)))
/-- What a reduction draws for one lower row: a secret, errors and uniform values. -/
abbrev RowCoins (I : Type) := Secret p × (I → Coins p p.ηE) × (I → RP p)
instance : Fintype (RowCoins p I) := inferInstance
/-- Reduction r makes the lower rows before r under secrets of its own, puts the samples in row r, and draws the
later rows uniformly. It runs D once. An entry formed on demand takes width samples and r * width * rank products;
this count is not part of the claims. -/
noncomputable def mix (r : Fin p.width) (D : (A → KeyMatrix p) → PMF Bool) (z : Samples p (A × Fin p.width)) :
    PMF Bool :=
  (PMF.uniformOfFintype (Fin p.width → RowCoins p (A × Fin p.width))).bind fun y =>
    D fun α => stack p (fun c => (z (α, c)).1) fun r' c =>
      if r' < r then lwe p (y r').1 (z (α, c)).1 ((y r').2.1 (α, c))
      else if r' = r then (z (α, c)).2 else (y r').2.2 (α, c)

/-- **Hiding**, in one step for each lower row. -/
def Hiding : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (D : (A → KeyMatrix p) → PMF Bool),
    |chance ((world p A).bind fun w => D w.2) - chance ((PMF.uniformOfFintype (A → KeyMatrix p)).bind D)| ≤
      ∑ r, mlweAdv p (mix p r D)
/-- **The mark is hidden** at the same cost, since a shift keeps the uniform table uniform. -/
def HidingMarked : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (α : A) (D : (A → KeyMatrix p) → PMF Bool),
    |chance ((world p A).bind fun w => D (shift p α w.2)) - chance ((PMF.uniformOfFintype (A → KeyMatrix p)).bind D)| ≤
      ∑ r, mlweAdv p (mix p r fun T => D (shift p α T))
/-- **Worlds give trapdoors**, for at most limit indices at distinct places of the table. -/
def WorldTrapdoor : Prop :=
  ∀ {A ι : Type} [Fintype A] [DecidableEq A] [DecidableEq ι] (K : Trapdoor p) (T : A → KeyMatrix p)
    (addr : ι → A) (s : Finset ι) (j : ι), (K, T) ∈ (world p A).support → Set.InjOn addr s → j ∈ s →
    #s ≤ p.limit → IsTrapdoor p (fun i => shift p (addr j) T (addr i)) s j K

/-- K is narrow for the table T if it passes the test by sums of sizes for each set of at most limit places, however
the set is chosen. -/
def Narrow (K : Trapdoor p) (T : A → KeyMatrix p) : Prop :=
  ∀ α s, α ∈ s → #s ≤ p.limit → IsNarrow p (shift p α T) s α K
/-- Some set within the limit, with one of its places marked, has an opening that K does not decode. -/
def Fails (K : Trapdoor p) (T : A → KeyMatrix p) : Prop :=
  ∃ α s D X, α ∈ s ∧ #s ≤ p.limit ∧ Opens p (shift p α T) s D X ∧ decode p K (∑ β ∈ s, shift p α T β) D ≠ X α
open Classical in
/-- **Decoding but for 2^-k** over the draw of a world on at most 2^64 places: a world is narrow, and so it decodes
every opening. -/
def DecodesBut (k : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A], Fintype.card A ≤ 2 ^ 64 →
    chance ((world p A).map fun w => decide (¬ Narrow p w.1 w.2)) ≤ 2⁻¹ ^ k ∧
      chance ((world p A).map fun w => decide (Fails p w.1 w.2)) ≤ 2⁻¹ ^ k

/-! ## Three members -/

/-- The module form of Digest.Statement. -/
abbrev module : Params :=
  { n := 256, P := P, rank := 16, width := 2, cols := 6, Λ := Λ, bound := fun c g _ => Digest.bound c g,
    ρ := ρ, ρ' := ρ, ηK := 1, ηE := 6, limit := 4096 }
/-- The ring form. Coefficient u holds a coefficient of digit u mod 16, and digits 11 to 15 are zero. The allowances are
1,654 + 64 (255 + 119) and 1,022 + 64 * 1,048,182: the bits that the digest leaves out, with the low part in a digit,
and 119 for the low byte of the weight 523,895. Hiding takes decisional ring-LWE at degree 4,096 modulo the composite
P, with CBD_1, CBD_6 and one sample for each place. -/
abbrev ring (limit : ℕ) : Params :=
  { n := 4096, P := P, rank := 1, width := 1, cols := 1, Λ := Λ,
    bound := fun _ _ u => if u.val % 16 < 5 then 1654 else if u.val % 16 < 10 then 1022 else
      if u.val % 16 = 10 then 255 else 0,
    ρ := 25590, ρ' := 67084670, ηK := 1, ηE := 6, limit := limit }

/-- The shown part of the ring digest. The allowances are 1,654 + 64 * 65,535 and 1,022 + 64 * 1,048,182 + 255 Ω. -/
abbrev shown (limit : ℕ) : Params := { ring limit with ρ := 4195894, ρ' := 17173431230 }

/-- With no chance of failure the module form decodes 4,096 signers, the ring form up to 1,988 and its shown part up
to 355. -/
def Members : Prop :=
  (Room module ∧ Slack module) ∧ ∀ limit, Room (ring limit) ∧ (Slack (ring limit) ↔ limit ≤ 1988) ∧
    Room (shown limit) ∧ (Slack (shown limit) ↔ limit ≤ 355)
/-- **The ring form** decodes 4,096 signers but for 2^-2800. -/
def RingDecodes : Prop := DecodesBut (ring 4096) 2800
/-- **The shown part** decodes 1,008 signers but for 2^-680. -/
def ShownDecodes : Prop := DecodesBut (shown 1008) 680
/-- The module form has the relation, trapdoor, decoder, world, shift and assumption of Digest.Statement. The
reductions draw other coins, and each Hiding has its own proof. -/
def ModuleAgrees : Prop :=
  (∀ {ι : Type} (M : ι → Digest.KeyMatrix) s D X, Opens module M s D X ↔ Digest.Opens M s D X) ∧
  (∀ {ι : Type} [DecidableEq ι] (M : ι → Digest.KeyMatrix) s j K,
    IsTrapdoor module M s j K ↔ Digest.IsTrapdoor M s j K) ∧
  decode module = Digest.decode ∧
  ∀ (A : Type) [Fintype A] [DecidableEq A], world module A = Digest.world A ∧
    (∀ α : A, shift module α = Digest.shift α) ∧ mlweAdv module (I := A) = Digest.mlweAdv

end Digest.Family
