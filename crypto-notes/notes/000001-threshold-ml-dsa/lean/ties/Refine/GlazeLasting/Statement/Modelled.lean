import Refine.GlazeLasting.Statement.Lanes
/-! # What the claims of a call say on slots (Lemma Q2 of the model, parts a and b) -/
noncomputable section
namespace Refine.GlazeLasting
open Glaze (F Four Hash)
open _root_.Glaze.Lasting (Sq root)

/-- The left side of a claim on the slots x, less its value. The claim is true of x just if this is zero. -/
def Check.Claim.gap (c : Check.Claim) (x : List F) : F := (c.terms.map fun y => y.2 * x[y.1]!).sum - c.value

/-- **The claims of a call test what the model's lanes test.** Let the lanes be those of coin k and a group, under any family of streams, on any view, and let df be the
true differences on the slots x. Each claim on a difference is then true of x, the four claims on the link have the gaps mu + lambda' u - l, and the gap of the equation of
lane l is the sum of the errors of all openings of the coin under the weights of this lane, less the error of its spare sum. The errors are those of the model's coin on the
formulas. No chance is claimed here. -/
def Lanes.Modelled : Prop := ∀ (H : Hash) (L : Layout) far (ρ : Record) k group view y (x : List F) (lambda link : Four), L.Fits →
  Lanes.of H L far ρ k group view = some y →
  let κ := L.coin (L.formulas far (ρ.q L k) (ρ.t L k))
  let gaps := (y.claims L ρ (y.shares L x) lambda link).map (·.gap x)
  let a (s : Sq L.sources L.masks) := x[L.source k (L.number s)]!
  let u := x[L.plain k]!
  let t : Fin L.sources ⊕ Fin (L.masks + 1) → F := Sum.elim (ρ.q L k ·) (ρ.t L k ·)
  gaps.length = 5 * L.squares + 9 ∧ (∀ i < 5 * L.squares, gaps[i]! = 0) ∧
    (∀ j : Fin 4, gaps[5 * L.squares + j]! = x[L.mu (k / L.per) j]! + lambda j * u - link j) ∧
    ∀ l < 5, ∃ w ∈ words H L view l, gaps[5 * L.squares + 4 + l]! =
      ∑ j, κ.ψ 7 w j * (t j - κ.truth a (fun _ => u) j) -
        (ρ.spare[5 * group + l]! - (∑ i ∈ Finset.range L.squares, L.weight i * x[L.spare group l i]! ^ 2 - x[L.spare group l L.squares]!))

/-- **The formulas are those of the program.** Let all parties read the same opened values q and t. The shares that they open in a round sum to what the program opens
on the sums of their atoms. On atoms with the constant 1 and the true squares of the masks, the values that the program opens are the true values of the model's coin. -/
def Program.Modelled : Prop := ∀ (L : Layout) far (q t : ℕ → F), L.Fits →
  (∀ n (a : Fin n → ℕ → F) r j, ∑ i, (L.opens far (a i) q t r).getD j 0 = (L.opens far (∑ i, a i) q t r).getD j 0) ∧
  ∀ a : ℕ → F, a L.one = 1 → (∀ m < L.masks, a (L.one + 1 + m) = a (L.sources + m) ^ 2) → ∀ o : Fin (L.masks + 1),
    ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[o.val]! =
      (L.coin (L.formulas far q t)).truth (fun s => a (L.number s)) (fun _ => a L.squares) (.inr o)

/-- E on the bits of a coin: ln 2 times the count of leading ones of the chain, or far on a chain of ones, plus the comb point whose index the other bits give. -/
def Layout.score (L : Layout) (far : ℕ) (bit : ℕ → Bool) : F := let K := ((List.range L.chain).takeWhile bit).length
  (if K = L.chain then (far : F) else K * Coin.ln2) + ((Coin.comb L.index)[∑ e ∈ Finset.range L.index, 2 ^ e * (bit (L.chain + e)).toNat]! : ℕ)
/-- **The program computes the score.** Let the atoms hold 1 and the true squares of the masks, let q be the true squares of the sources, none zero, and let t be
the values that the run opens. The last of them is E - u, where the bit of a source is 1 just if the source is the least root of its square. -/
def Program.Honest : Prop := ∀ (L : Layout) far (a q t : ℕ → F), L.Fits → a L.one = 1 → (∀ m < L.masks, a (L.one + 1 + m) = a (L.sources + m) ^ 2) →
  (∀ i < L.sources, a i ≠ 0 ∧ q i = a i ^ 2) → (∀ j ≤ L.masks, t j = ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[j]!) →
  t L.masks = L.score far (fun i => root (q i) = a i) - a L.squares

end Refine.GlazeLasting
