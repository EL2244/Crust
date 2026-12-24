import Ml87.Glaze.Groups.Statement.Line
/-! # A key on small groups, renewed: shifts and prices

Section 5 of proofs/glaze-renewal.md up to Lemma R1 (a), in one coefficient. Copies, windows and the numbers `κ_z`, `ω_z` and `m = N - T + 1` are those of `Ml87/Glaze/Groups/Statement/Key`.
A copy is an integer, which counts steps of `2⁻⁵`. A value is *known* if it is the same at any two states that differ by a shift, since such states have one orbit and the same other copies.

**Beside that section.** Sizes and weights are free: the claims on shifts read equation (1) alone, at any `T`, `N` and `h`. They hold for all values of the
copies, so no distribution enters. The value `s` is a free integer, and the
residues are left out, since a shift keeps them. Witnesses tie the weights and the exact sum to the key on small groups, whose rest has another scale and no dither. The bound on the price of a wider class is stated for `w = 1`, 1.25 and
`w ≥ 4/3`, and it fails at some other factors between 1 and 4/3.
**Outside.** Parts (b) and (c) of Lemma R1 and Lemma R2 are not stated, and no claim says that an orbit hides the key. The dither enters by its grid alone, and the renewed rest is not stated. -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open Finset Classical

/-- A generation: its class, its exposed places `U`, and the weights `γ_{z,j}` for each size of a signer set. -/
structure Generation where
  ρ : Row
  U : Finset (Party ρ)
  γ : ℕ → ℕ → ℕ → ℚ

namespace Generation
variable (g : Generation)
/-- At most `T - 1` places are exposed, and a group has a member. -/
def Fits : Prop := #g.U < g.ρ.T ∧ g.ρ.T ≤ g.ρ.N ∧ 1 ≤ g.ρ.h
/-- **Equation (1)** for sets of `t'` signers. -/
def Balanced (t' : ℕ) : Prop := ∀ t ∈ Icc (t' - g.ρ.T + 1) g.ρ.m,
  ∑ z ∈ Icc 1 g.ρ.m, ∑ j ∈ Icc 1 z, g.ρ.fold z * g.γ t' z j * (t - 1).choose (j - 1) * (g.ρ.m - t).choose (z - j) = 1 / t
/-- `X`, the sets of `m` places outside `U`. -/
abbrev Tops := {x : Finset (Party g.ρ) // #x = g.ρ.m ∧ Disjoint x g.U}
/-- `(Φ δ)_k`, the sum of `δ_x` over the sets `x` that hold the set of the copy. -/
def spread {R : Type} [AddCommMonoid R] (δ : g.Tops → R) (k : Copy g.ρ) : R := ∑ x with k.set ⊆ x.1, δ x
/-- `y_{i,S}`, the exact weighted sum of the copies that `i` holds. -/
def exact (n : Copy g.ρ → ℤ) (S : Finset (Party g.ρ)) (i : Party g.ρ) : ℚ := ∑ k with i ∈ k.window, g.γ #S #k.set #(k.set ∩ S) * (n k / 32)
end Generation

/-- The copies `n'` of all generations and the value `s'` arise from `n` and `s` by **one shift**, by the integer `s' - s`. Each `δ` counts steps of `2⁻⁵`. -/
def Shifted {ι : Type} (g : ι → Generation) (n : ∀ e, Copy (g e).ρ → ℤ) (s : ℤ) (n' : ∀ e, Copy (g e).ρ → ℤ) (s' : ℤ) : Prop :=
  ∀ e, ∃ δ : (g e).Tops → ℤ, ∑ x, δ x = 32 * (s' - s) ∧ ∀ k, n' e k = n e k + (g e).spread δ k
/-- `L`, for the grid `2⁻⁵/L` of the dither: the least number such that each `t ≤ m` divides `2520 L`. -/
def finer (m : ℕ) : ℕ := sInf {L | 0 < L ∧ ∀ t ∈ Icc 1 m, t ∣ 2520 * L}

/-- **Orbits.** Shifts give an equivalence, each integer is the size of some shift from each state, and a copy that is not inner does not move. -/
def Orbits : Prop := ∀ (ι : Type) (g : ι → Generation), (∀ e, (g e).Fits) →
  Equivalence (fun a b : (∀ e, Copy (g e).ρ → ℤ) × ℤ => Shifted g a.1 a.2 b.1 b.2) ∧ (∀ n s s', ∃ n', Shifted g n s n' s') ∧
  ∀ n s n' s', Shifted g n s n' s' → ∀ e k, ¬Disjoint k.set (g e).U → n' e k = n e k
/-- **Lemma R1 (a).** Let (1) hold at the size of `S`. A shift keeps `Y_S`, it moves `D_s y_{i,S}` by a point of the grid of the dither, and it keeps the sum of an exposed place. -/
def Shifts : Prop := ∀ (ι : Type) (g : ι → Generation), (∀ e, (g e).Fits) → ∀ n s n' s', Shifted g n s n' s' →
  ∀ e (S : Finset (Party (g e).ρ)), (g e).ρ.T ≤ #S → (g e).Balanced #S →
    ∑ i ∈ S \ (g e).U, (g e).exact (n' e) S i - s' = ∑ i ∈ S \ (g e).U, (g e).exact (n e) S i - s ∧
    (∀ i ∈ S, ∃ c : ℤ, 2520 * (g e).exact (n' e) S i = 2520 * (g e).exact (n e) S i + c / (32 * finer (g e).ρ.m)) ∧
    ∀ i ∈ (g e).U, (g e).exact (n' e) S i = (g e).exact (n e) S i
/-- **The grid.** `L` is 1 up to `m = 10`, and 11 at `m = 11` or 12. -/
def Grid : Prop := (∀ m ≤ 10, finer m = 1) ∧ finer 11 = 11 ∧ finer 12 = 11

/-! ## Prices -/
/-- `V'`, the variance of a copy of `z` parties less four squared steps, on a part of width `v`. -/
def narrow (ρ : Row) (z : ℕ) (v : ℚ) : ℚ := (ρ.steps z v - 4) / 1024
/-- `β_k`, and the price `π_e` as the sum over the inner copies. -/
def Generation.even (g : Generation) (k : Copy g.ρ) : ℚ := g.ρ.m.choose #k.set / (g.ρ.N - #g.U).choose #k.set
def Generation.price (g : Generation) (v : ℚ) : ℚ := ∑ k with Disjoint k.set g.U, g.even k ^ 2 / narrow g.ρ #k.set v
/-- The price as a sum over sizes, at `r` exposed places, and `π(r)`. -/
def priceAt (ρ : Row) (r : ℕ) (v : ℚ) : ℚ := ∑ z ∈ Icc 1 ρ.m, ρ.m.choose z ^ 2 * ρ.windows z / ((ρ.N - r).choose z * narrow ρ z v)
def share (ρ : Row) (r : ℕ) : ℚ := max (ρ.width.1 ^ 2 * priceAt ρ r ρ.width.1) (ρ.width.2 ^ 2 * priceAt ρ r ρ.width.2)
/-- The class with all variances times `w`, rounded up to squared steps afterwards. -/
def wider (ρ : Row) (w : ℚ) : Row := { ρ with groups := ρ.groups.map (w * ·) }

/-- **The even shift.** The even `δ` of sum 1 gives `β`. Under the weights `1/V'` the product of `β` with `Φ δ` is the price times the sum of `δ`, so `β` is orthogonal to shifts of sum zero. The two sums for the price agree. -/
def EvenShift : Prop := ∀ g : Generation, g.Fits →
  (∀ k, Disjoint k.set g.U → g.spread (fun _ => (1 / Fintype.card g.Tops : ℚ)) k = g.even k) ∧ ∀ v,
    (∀ δ : g.Tops → ℚ, ∑ k with Disjoint k.set g.U, g.even k * g.spread δ k / narrow g.ρ #k.set v = g.price v * ∑ x, δ x) ∧ g.price v = priceAt g.ρ #g.U v
/-- **Table R1**, rounded up, on the classes of the rows 141 to 143 (17 of 25, on groups of three, four and five). -/
def Table : Prop := ∀ x ∈ [(141, [9995, 5242, 3587, 2198, 1574, 1218, 829, 623]), (142, [9994, 5396, 3754, 2340, 1690, 1314, 899, 677]),
  (143, [9994, 5523, 3886, 2446, 1773, 1381, 946, 712])], ∃ L ∈ lines, L.number = x.1 ∧ [16, 15, 14, 12, 10, 8, 4, 0].map (fun r => ⌈10 ^ 4 * share L.toRow r⌉) = x.2
/-- A class whose copies have over four squared steps, at `r` exposed places and a factor `w` that is 1, 1.25 or at least 4/3. -/
def Priced (ρ : Row) (w : ℚ) (r : ℕ) : Prop := r < ρ.T ∧ ρ.T ≤ ρ.N ∧ (∀ v ∈ [ρ.width.1, ρ.width.2], 0 < v ∧ ∀ z ∈ Icc 1 ρ.m, 4 < ρ.steps z v) ∧ (w = 1 ∨ w = 5 / 4 ∨ 4 / 3 ≤ w)
/-- **A wider class pays `π(r)/(w ρ²)` at most.** -/
def Widens : Prop := ∀ ρ w r, Priced ρ w r → ∀ v ∈ [ρ.width.1, ρ.width.2], 0 < priceAt (wider ρ w) r v ∧ priceAt (wider ρ w) r v ≤ share ρ r / (w * v ^ 2)
/-- **The budget.** For generations on one pair of widths, (B′) gives `∑ π_e ≤ 1/ρ²` in each part. -/
def Budget : Prop := ∀ (n : ℕ) (ρ : ℕ → Row) (w : ℕ → ℚ) (r : ℕ → ℕ) (width : ℚ × ℚ), (∀ e < n, (ρ e).width = width ∧ Priced (ρ e) (w e) (r e)) →
  ∑ e ∈ range n, share (ρ e) (r e) / w e ≤ 1 → ∀ v ∈ [width.1, width.2], ∑ e ∈ range n, priceAt (wider (ρ e) (w e)) (r e) v ≤ 1 / v ^ 2

end Glaze.Game.Joined.Renewal
