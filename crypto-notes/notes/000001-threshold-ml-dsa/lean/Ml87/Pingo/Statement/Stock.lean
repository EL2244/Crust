import Ml87.Pingo.Statement.Design
import Ml87.Pingo.Statement.Lists
import Ml87.Pingo.Statement.Rules
import Ml87.Pingo.Statement.Base.Keys
/-! # Part (a): stock pieces on lists, and coverings

For a dealer of stock pieces or of values on a covering, with the printed program for rotations and the rules of `Statement/Rules`, the key-only term of `Core` is at most the advantage against ML-DSA-87's own
MLWE plus SelfTargetMSIS. The second is the form with the verifier's two calls of the hash, and `Ml87.Glaze.oneOracle` and `Ml87.Glaze.published` link it to the
published form at a further term, which no bound here holds. The limits of
`Statement/Design` hold.

**The rate.** The rule for `κ` is free and `R` has no bound here (`Ml87/Pingo/Rate` bounds it for the program Shape on the nine rows on lists). Under a rule
that passes no deal, such as `κ = 0`, the premise on `R` cannot be met and a
claim says nothing. The witnesses of `Witness/Keys` give a finite `R` and no figure. `R` prices the new deals of an honest dealer and does not count key
generations, and the right side is at least 1 from `R = 2⁵⁰⁹` on at the
latest (`2²⁵⁷` at `2¹²⁸` calls).

**Rows.** `OnPieces`, `OnCover`, `OnTeams` and `OnPairs` do not tie a row to its kind of key: nine rows are sized for pieces and two for coverings with a permutation for each coefficient. With one permutation for all,
the check failed in each simulated deal. The constant 0.2801 serves all
rows, in place of the lack of each row, and costs 0.40 bit.

**Dealer.** In `OnPieces` and `OnCover` groups and list are free, and the hidden values are a premise for one set `C`, so a dealer may read `C`. In the other four claims one dealer serves each set `C`. Attempts start
on listed sets only, which a real signer must test. The adversary gets the parts of `C` and `t`. The model in `proofs/pingo-keys.md` counts all pieces but one
as known, which is more where `C` misses several groups. A piece is split
among its holders in the active set, and no piece has a carrier, since a dealer adds each piece once. No claim counts the calls of `planting`, `accepting` and `solving`, which run the forger once. -/
noncomputable section
namespace Ml87.Pingo
open Classical Finset Real _root_.Pingo
open Common Coin
open _root_.JointTest (Passes accepting solving)
open Rime.Turns.Covers (four fano affine)

/-- The family on a row, with the printed strings, the written rules and further public values in `X`. -/
def design [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (X : Type) : Family := ⟨ρ, b, Scores.printed, X, .spec b ρ.active ρ.dev2⟩
/-- Each part of each listed set passes the key check. -/
def ListedPass {Γ : Family} (listed : Team Γ → Prop) (d : Dealt Γ × Pair) : Prop :=
  ∀ A, listed A → ∀ i ∈ A.1, Passes (checked Γ.row Γ.bits (d.1.2 i A.1)) 60 54.9
/-- Under the dealer `deal` with a test that implies the key check, and the handed values `h`, forgery is bounded with `last B` for key-only forgery by the forger `B`. -/
def Ends {Γ : Family} (C : Finset (Party Γ)) (h : Handed Γ) (listed : Team Γ → Prop) (deal : PMF (Dealt Γ × Pair))
    (last : (h.Open → KeyOnly.Public → P (Bytes × Sig)) → ℝ) : Prop :=
  ∀ (a s q m : ℕ) pass (R α : ℝ) (A : (test Γ C h listed).Player (Bytes × Sig)), (∀ d ∈ deal.support, pass d → ListedPass listed d) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → a ≤ 2 ^ 72 → 2 ≤ α → α ≤ 2 ^ 28 → A.Calls q m →
  (test Γ C h listed).forgery ⟨a, s, 2 ^ 18⟩ (given deal pass) A ≤ bound Γ.row a s q m R α (last ((test Γ C h listed).forger ⟨a, s, 2 ^ 18⟩ A))
/-- The same where corrupt parties show their parts, through the distinguisher `plant` for ML-DSA-87's MLWE and through its SelfTargetMSIS. -/
def EndsInStock [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (C : Finset (Fin ρ.N)) (listed : Team (design ρ b Unit) → Prop)
    (deal : PMF (Dealt (design ρ b Unit) × Pair)) (plant : ((Fin ρ.N → Finset (Fin ρ.N) → Part) → World.rom.Distinguisher (Vec 8 Fq)) →
      World.rom.Distinguisher (Vec 8 Fq)) : Prop := let o := ownParts (design ρ b Unit) C
  Ends C o listed deal fun B => World.rom.mlwe87 (plant (accepting B)) + World.rom.stmsis87 (solving (deal.map fun d => o.seen d.1) B)

/-- **Stock pieces.** Each group of holders meets each listed set, and the group `x` has no corrupt member. -/
def OnPieces : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (K : Pieces ρ.N) (C : Finset (Fin ρ.N))
  (listed : Team (design ρ b Unit) → Prop) (x : K.ι), (ρ, b) ∈ rows → #C ≤ ρ.f → (∀ u A, listed A → (A.1 ∩ K.holders u).Nonempty) →
  Disjoint (K.holders x) C → EndsInStock ρ b C listed K.deal (planting K C x)

/-- One piece for each set in `H`, where the sets that meet each member of `H` can be active. For each set of at most `f` parties a piece is hidden, and the bound holds at each such piece. -/
def OnList (ρ : Row) (b : ℕ) (H : Finset (Finset (Fin ρ.N))) : Prop := ∀ [Nonempty Scores.KeptWords] shape (C : Finset (Fin ρ.N)), #C ≤ ρ.f →
  let K : Pieces ρ.N := ⟨H, (·.1), shape⟩
  (∃ x : H, Disjoint x.1 C) ∧ ∀ x : H, Disjoint x.1 C → EndsInStock ρ b C (fun A => ∀ u ∈ H, (A.1 ∩ u).Nonempty) K.deal (planting K C x)
/-- **Teams**, for each list that passes the test of (V1). -/
def OnTeams : Prop := ∀ x ∈ rows, ∀ g (team : Fin (x.1.f + 1) → Finset (Fin x.1.N)), Lists.TeamsPass g team → OnList x.1 x.2 (univ.image team)
/-- **Pairs and a triangle**, for each list that passes the test of (V1). -/
def OnPairs : Prop := ∀ x ∈ rows, ∀ (pair : Fin (x.1.f - 1) → Finset (Fin x.1.N)) tri, Lists.PairsPass pair tri → OnList x.1 x.2 (Lists.sides pair tri)

/-- **Four sets and the two planes**, on their rows, with the pieces held outside the blocks. -/
def OnPlanes : Prop := OnList rows[0].1 rows[0].2 (four.image compl) ∧ OnList rows[1].1 rows[1].2 (fano.image compl) ∧ OnList rows[2].1 rows[2].2 (affine.image compl)

/-- **A covering.** The listed sets of the covering have fewer than `T'` parties, and at each coefficient the corrupt parties lack the value of `x`. -/
def OnCover : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (K : Ramp.Cover ρ.N) (C : Finset (Fin ρ.N))
  (listed : Team (design ρ b Unit) → Prop) (x : _ → K.ι), (ρ, b) ∈ rows → #C ≤ ρ.f → (∀ u, #(K.listed u) < ρ.active) →
  (∀ c, C ⊆ K.lack (x c) c) → EndsInStock ρ b C listed K.deal (K.planting C x)

/-- The two coverings of `proofs/pingo-keys.md`, as masks with bit `i` for party `i`, counted from 0. -/
def masks (N : ℕ) : List ℕ := if N = 10 then [246, 748, 715, 483, 559, 343, 795, 888, 924, 437] else
  [7004, 2919, 957, 6207, 6092, 5939, 6603, 7589, 1271, 3755, 3449, 4602, 7770, 4974, 4038, 6897, 5741, 6038, 3486]
/-- **The two coverings**, on their rows, for any permutations. All sets of `T'` parties can be active. -/
def OnCoverings : Prop := ∀ [Nonempty Scores.KeptWords], ∀ r ∈ rows, r.1.key = .covering → ∀ turn shape (C : Finset (Fin r.1.N)), #C ≤ r.1.f →
  let K : Ramp.Cover r.1.N := ⟨Fin (masks r.1.N).length, fun u => {i | (masks r.1.N)[u].testBit i}, turn, shape⟩
  (∃ x : _ → K.ι, ∀ c, C ⊆ K.lack (x c) c) ∧ ∀ x : _ → K.ι, (∀ c, C ⊆ K.lack (x c) c) → EndsInStock r.1 r.2 C (fun _ => True) K.deal (K.planting C x)

/-- **The bound in numbers.** At `2⁷²` attempts, `2⁶⁴` releases, `2²⁵⁶` calls of the hash and `2⁸⁰` calls of the game, the terms outside the power are under
`2^(-94.8)`, and Games 7 to 9 of `proofs/pingo.md` lose at most 0.43 bit
on a sum `y` of `2⁻²⁴⁹` or more. The sum holds the term for equal `μ`, which passes `2⁻²⁴⁹` at `2¹³²` calls.
The level `2⁻²⁴⁹` is the figure for one call of the hash, and the work of the reduction is not charged. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ (a s q m : ℕ) (R x y : ℝ), a ≤ 2 ^ 72 → s ≤ 2 ^ 64 → q ≤ 2 ^ 256 → m ≤ 2 ^ 80 → 0 ≤ R → 0 ≤ x → 2⁻¹ ^ 249 ≤ y →
  R * (x + (q + 2 ^ 27 * m + 4) ^ 2 / 2 ^ 513) ≤ y → bound r.1 a s q m R (2 ^ 15) x ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.43 : ℝ) * y

end Ml87.Pingo
