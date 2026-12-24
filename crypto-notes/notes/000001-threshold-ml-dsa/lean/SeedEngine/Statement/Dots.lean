import SeedEngine.Statement.Rules

/-! # The engine on seeds: dots

Section 10 of `specs/seed-engine.md` joins the products of a dot for the check. Here each lane of a dot has a line of its own. The claims
say that joined products whose coefficients read no stream or view give the list of the specification for any dots of a program, that
they meet the rule `Shape.joins`, and that a program stays within all rules when its dots join.

**Model.** A form may list the two factors of a product in either order and has the same terms, so `L` is the side that the check
puts left, and rows and columns are counted after the sides have changed places. An entry that a side lacks is a wire of zeros. The
layout of a program places the listed products. `DotsJoin` holds for any `x`, any weights and any number of columns. That false rows show is the rule
`Separates`.

**Not covered.** Dots in runs, joins whose right factors read coins, and dots whose lanes are written with different numbers of products,
as the convolutions of the written programs on exact seeds are. No program of a signer is shown to have dots. The one program shown with
joined products is a kept dot of bits in one slot. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting.Program
variable {G : Setting} (P : G.Program)

/-- A *dot* in the ring `c` and the slot `s`, with `n_o` outer lanes, `n_r` rows, `n_c` columns and `n_b` terms. The line of row `r`,
column `k` and outer lane `o` has the weight `ω_{r,o} x^k` and the products `L(r, b)_o R(k, b)_o`, at each position `u`. -/
structure Dot (c : G.Rg) (s : G.σ) where
  (lanes rows cols terms : ℕ)
  one : 1 ≤ rows ∧ 1 ≤ cols
  line : Fin rows → Fin cols → Fin lanes → G.Line
  x : (G.ring c).Λ
  ω : G.Seen → Fin rows → Fin lanes → (G.ring c).Λ
  L : Option G.H → G.World → G.Seen → Fin rows → Fin terms → Fin lanes → (G.ring c).Λ
  R : Option G.H → G.World → G.Seen → Fin cols → Fin terms → Fin lanes → (G.ring c).Λ
  weight : ∀ v r k o, P.omega c v (line r k o) = ω v r o * x ^ k.val
  prods : ∀ u W v r k o, (P.row c u W v (line r k o)).prods = List.ofFn fun b => (s, L u W v r b o, R u W v k b o)

variable {P} {c : G.Rg} {s : G.σ}

/-- The lines of a dot, lane by lane. -/
def Dot.lines (d : P.Dot c s) : List G.Line :=
  (List.finRange d.rows).flatMap fun r => (List.finRange d.cols).flatMap fun k => List.ofFn (d.line r k)

/-- The `n_b n_o` products of the specification. Number `b n_o + o` has the left factor `Σ_r ω_{r,o} L(r, b)_o` and the right factor
`Σ_k x^k R(k, b)_o`. -/
def Dot.joined (d : P.Dot c s) (u : Option G.H) (W : G.World) (v : G.Seen) : List ((G.ring c).Λ × (G.ring c).Λ) :=
  (List.finRange d.terms).flatMap fun b => List.ofFn fun o => (∑ r, d.ω v r o * d.L u W v r b o, ∑ k, d.x ^ k.val * d.R u W v k b o)

variable (P) in
/-- The list of the specification for the dots `D`: the products of the other lines, each alone, and then the joined ones, dot by dot. -/
def withDots (D : List (P.Dot c s)) (u : Option G.H) (W : G.World) (v : G.Seen) : List ((G.ring c).Λ × (G.ring c).Λ) :=
  entries { P with lines := P.lines.filter (· ∉ D.flatMap (·.lines)) } c u W v s ++ D.flatMap (·.joined u W v)
end Setting.Program
open Setting

/-- **Dots join.** Let a program list each line once, and take any dots in each ring and slot, with lines of their own. Some joined
products meet `Program.Joins` and give the list of the specification. The proof takes the left factors of column 0 with the coefficient 1,
and the right factors of row 0 with `x^k`. In a ring with no fold, the part of the tested wire in a slot is the sum of these products less
`Z_s`, which follows from `Joins`. -/
def DotsJoin : Prop := ∀ (G : Setting) (P : G.Program), P.lines.Nodup → (∀ l, l ∈ P.lines) →
  ∀ D : (c : G.Rg) → (s : G.σ) → List (P.Dot c s), (∀ c s, ((D c s).flatMap (·.lines)).Nodup) →
  ∃ J, let P' : G.Program := { P with joins := J }
    P'.Joins ∧ ∀ c u W v s, P'.products c u W v s = P.withDots (D c s) u W v ∧
      (¬ P.Folds c → P'.tested c u W v (some none) s = ((P'.products c u W v s).map fun a => a.1 * a.2).sum - (P'.batch c u W v).Z s)

/-- **Dots stay within the rules.** A program that meets all rules still meets them once any of its dots join, under any levels `b` and
layout `l` that fold in the same rings and hold the list of the specification. The premise asks that the program has levels for its
products before they join. -/
def DotsKeep : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Matching) (P : G.Program), P.Good M X →
  ∀ D : (c : G.Rg) → (s : G.σ) → List (P.Dot c s), (∀ c s, ((D c s).flatMap (·.lines)).Nodup) →
  ∀ (b : G.Rg → List ℕ) (l : G.Rg → G.σ → ℕ → Option ℕ), (∀ c, b c ≠ [] ↔ P.Folds c) →
  (∀ c, (b c).length ≤ G.top ∧ ∀ x ∈ b c, 1 ≤ x ∧ x ≤ 8) →
  (∀ c u W v s, b c ≠ [] → ∀ i ≤ (P.withDots (D c s) u W v).length, ∃! n, n < (b c).prod ∧ l c s n = some i) →
  ∃ J, let P' : G.Program := { P with joins := J, blocks := b, layout := l }
    P'.Good M X ∧ ∀ c u W v s, P'.products c u W v s = P.withDots (D c s) u W v

end SeedEngine
