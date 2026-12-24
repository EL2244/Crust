import Aggregate.Statement.Family
/-! # The chance of a wide trapdoor

Where the worst noise passes half the decoding step, a digest still decodes for nearly all trapdoors. Markov's inequality
on powers bounds the size of the secret and the errors' share of the noise, with a union over all sets of signers. -/
noncomputable section
namespace Aggregate
open Finset Digest.Family

/-- The mean of `x ^ |e|` for `e` from the centred binomial distribution CBD_η. -/
def moment (η : ℕ) (x : ℚ) : ℚ := (∑ k ∈ range (2 * η + 1), (2 * η).choose k * x ^ ((k : ℤ) - η).natAbs) / 4 ^ η

/-- The constants of one use: `τ` bounds the errors' share for each signer on average, `T` bounds the sum of the sizes
of a secret's coefficients, `r` and `R` are the bases of the powers, and `γ` is the tail for one signer. -/
structure Pins where (τ T : ℕ) (r R γ : ℚ)
variable (p : Params) (c : Pins)
/-- Twice the greatest noise that these constants allow. -/
def Pins.width : ℕ := 2 * (p.limit * c.τ + c.T * half p.ρ + half p.ρ')
/-- The inequalities between numbers that the bound takes. -/
def Pins.Ok : Prop := 1 ≤ c.r ∧ 1 ≤ c.R ∧ c.width p ≤ p.Λ ∧
  ∀ g, ∏ a, ∏ v, moment p.ηE (c.r ^ half (p.bound a g v)) ≤ c.γ * c.r ^ c.τ
/-- The bound, for a table of `N` places. -/
def Pins.tail (N : ℕ) : ℚ := p.width * (moment p.ηK c.R ^ (p.rank * p.n) / c.R ^ (c.T + 1)) +
  p.width * p.cols * p.n * (N ^ p.limit / p.limit.factorial * c.γ ^ p.limit)

/-- **Tail bound,** for each member of the family. -/
def TailBound (Place : Type) [Fintype Place] : Prop := ∀ c : Pins, c.Ok p → p.limit ≤ Fintype.card Place →
  (familyDigest p Place).wide (allNarrow p) ≤ c.tail p (Fintype.card Place)

/-- The ring member in a tree, where 64 rounded digests add up over at most 6,048 signers, and so do their remainders. -/
abbrev treeRing : Params := { ring 6048 with ρ := 64 * 25590, ρ' := 64 * 67084670 }
/-- The ring of the one-proof forms: one prime of 41 bits, digits of 7 bits, wider secret and errors, 1,024 signers. -/
abbrev flatRing : Params :=
  { n := 4096, P := 2 ^ 41 - 1318911, rank := 1, width := 1, cols := 1, Λ := (2 ^ 41 - 1318911) / 128,
    modulus := ⟨by norm_num⟩,
    bound := fun _ _ _ => 127, ρ := 524383, ρ' := 8589934687, ηK := 8, ηE := 128, limit := 1024 }
/-- The same ring for lists of 4,096 keys, where digit 15 is at most 7, and of 16,384 keys, with two columns of 4-bit
digits. All three share one step. -/
abbrev flat12 : Params :=
  { flatRing with
    bound := fun _ _ u => if u.val % 16 = 15 then 7 else 127, ρ := 131191, ρ' := 1073741947, limit := 4096 }
@[inherit_doc flat12] abbrev flat14 : Params :=
  { flatRing with cols := 2, bound := fun _ _ _ => 15, ρ := 524295, ρ' := 4294967295, limit := 16384 }
/-- Constants exist that meet the inequalities, allow twice the noise at most the share `w` of the step, and put the bound's value for 2^64 places at 2^-276 or less. -/
def Pinned (w : ℚ) : Prop := ∃ c : Pins, c.Ok p ∧ c.width p ≤ w * p.Λ ∧ c.tail p (2 ^ 64) ≤ 1 / 2 ^ 276
/-- **Figures** for five ring members. -/
def RingFigures : Prop :=
  Pinned (ring 4096) 0.531 ∧ Pinned treeRing 0.986 ∧ Pinned flatRing 0.967 ∧ Pinned flat12 0.956 ∧ Pinned flat14 0.936
/-- **Each ring member decodes,** but for 2^-k over the trapdoor, on a table with an entry for each address of 64 bits.
The first two bounds are those of `Digest.Family`, and the others follow from the figures. -/
def RingTails : Prop := ∀ (Place : Type) [Fintype Place], Fintype.card Place = 2 ^ 64 →
  ∀ x ∈ [(ring 4096, 2800), (shown 1008, 680), (treeRing, 276), (flatRing, 276), (flat12, 276), (flat14, 276)],
    (familyDigest x.1 Place).Binds (allNarrow x.1) ∧ (familyDigest x.1 Place).wide (allNarrow x.1) ≤ 1 / 2 ^ x.2
end Aggregate
