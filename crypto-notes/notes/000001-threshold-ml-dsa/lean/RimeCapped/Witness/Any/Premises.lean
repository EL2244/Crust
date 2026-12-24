import RimeCapped.Statement.Any.Bound
import RimeCapped.Witness.Claims
/-! # Any T of N, witnesses: the books, the premises and the shares -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row Relation
open RimeCapped.Wit (small smallChoice)

/-- **The game moves the books of each party by their steps alone,** against any caller and on any answers of the oracles. So each holder keeps the
premise on counts. -/
def BooksKeep : Prop := ∀ G : Sharing, (∀ I c, G.ρ.admits I c → Peak G.ρ.P c) →
  ∀ (D : Draws G) a key (p : Prog (Move G) (Move.Reply D) Forgery),
    Leaves (fun r => ∀ i, ReflTransGen Books.Step .empty (r.2.books i) ∧ (G.ρ.Ledgered → (r.2.books i).Within))
      (p.serve (answer D a key) ⟨none, none, [], fun _ => .empty, [], []⟩)

/-- **Samplers.** For positive allowances on nonces and on the test, some samplers meet the premise on draws, and all holders pass their checks with
positive chance if some key from the exact laws can pass at all. -/
def Samplers : Prop := ∀ (G : Sharing) (κ : Choice), 0 ≤ κ.piece → 0 < κ.nonce → 0 ≤ κ.finer → 0 < κ.d0 → ∃ D : Draws G, D.Near κ ∧
  ∀ x ξ s, (∀ U, x U ∈ (exactPiece G).support) → (∀ X : Group G, ξ X ∈ (exactNoise G #X.1).support) → (∀ i n, ∃ y ∈ s i n, y.2 ∈ Ball) →
    (Key.of x ξ).Passes s → 0 < mean D.key fun k => mean D.checks fun s => ind (k.Passes s)
/-- A corrupt set for 2 of 3. -/
abbrev One := {U : Finset (Fin 3) // #U = 1}
/-- 2 of 3 on grid pieces, with one estimate for each party. Each rest has m₀ = 25/16. The row is the small row of the fixed set, with χ, ϑ, B and Ω₀
divided by 5. -/
def grid (m : ℕ) (C : One) : Sharing :=
  { ρ := { small m with χ := 2 * 10 ^ 4, ϑ1 := 0.021, ϑ2 := 0.18, B := 1400, Ω0 := 1400 }
    N := 3, stock := false, σ1 := 8 / 5, σ2 := 8 / 5, γ := 2, sizes := {1}, v := fun _ => 5, weight := fun _ _ => 1 / 4
    check := fun x _ => 0.021 * energy x.1 + 0.18 * energy x.2 ≤ 1400, C := C, bound := fun _ => 1.001 / 16368, bound' := fun _ => 1.001 / 16368 }
/-- 2 of 3 on stock pieces. Each rest has m₀ = 5/4. All of the shift is tested, and Ω ≤ 750 holds for each challenge. -/
def stock (m : ℕ) (C : One) : Sharing :=
  { ρ := { small m with
      σ1 := √(25 / 3), σ2 := √(25 / 3), υ1 := 0, υ2 := 0, M := 50, χ := 1000, ϑ1 := 0, ϑ2 := 0, B := 0, Ω0 := 750, level := fun _ => 1
      check := fun _ _ => True }
    N := 3, stock := true, σ1 := √(20 / 3), σ2 := √(20 / 3), γ := 1, sizes := ∅, v := 0, weight := 0
    check := fun _ _ => True, C := C, bound := fun _ => 1.001 / 16368, bound' := fun _ => 1.001 / 16368 }
/-- **Two small sharings meet the premises,** at each corrupt set. They are no rows of the specification, and the bound need not be small at them: ε_Z is
about 2^-17 at grid and 2^-215 at stock, and ε₂ is over 1 at m = 256 (computed, and no part of the claim). -/
def SmallFits : Prop := ∀ m, 1 ≤ m → m ≤ 256 → ∀ C, Fit (grid m C) smallChoice 2 ∧ Fit (stock m C) smallChoice 2

/-- **The shares sum as they should.** The answering shares of all signers sum to the key part s₁, and their rests to all pieces less the weighted
estimates. Over the honest signers, rests and answering shares sum to the hidden piece and its rounding, plus vectors that the shown key gives. One holder
of h tests 1/h of the hidden piece, and the least one answers with all of it. A corrupt party reads the shown key alone. -/
def Shares : Prop := ∀ (G : Sharing) (k : Key G) (S : Signers G), 1 ≤ G.ρ.T → let x := k.piece G.C
  (∑ i ∈ S.1, k.answering i S = ∑ U, (nearest (k.piece U)).1 ∧
    ∑ i ∈ S.1, k.rest i S = ∑ U, real (k.piece U) - ∑ X : Group G, (#(X.1 ∩ S.1) * G.weight #X.1 #(X.1 ∩ S.1)) • real (k.estimate X)) ∧
  (∑ i ∈ S.honest, k.rest i S = real x + ∑ i ∈ S.honest, k.shown.rest i S ∧
    ∑ i ∈ S.honest, k.answering i S = (nearest x).1 + ∑ i ∈ S.honest, k.shown.answering i S) ∧
  (∀ i ∈ S.honest, k.rest i S = (1 / #S.honest : ℝ) • real x + k.shown.rest i S ∧
    k.answering i S = (if ∀ l ∈ S.honest, i ≤ l then (nearest x).1 else 0) + k.shown.answering i S) ∧
  ∀ i ∈ G.C.1, k.rest i S = k.shown.rest i S ∧ k.answering i S = k.shown.answering i S
end RimeCapped.Any.Wit
