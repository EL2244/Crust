import Refine.RimeStamped.Statement.Bound
import Refine.Rime87.Witness.Stock
import Refine.Rime87.Proof.Bodies
import Rime.Mldsa87.Proof.Bound.WitChoice
import Rime.Mldsa87.Proof.Lemmas.OpenerC
/-! # The premises of the bound hold with the bodies of F and ML-DSA-87 -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Witness
open Classical Common
/-- At each row, some choice of the free parameters is allowed and covers any growth. -/
theorem chosen {ρ : Row} (hρ : ρ ∈ served) (z : ℝ) : ∃ (n : ℕ) (y : Bound.Choice ρ (Fin (n + 1))), y.Ok ∧ z ≤ 8 * y.s ^ 2 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hρ
  obtain ⟨n, x, ok, -, -, -, s, -⟩ := Bound.chosen_of Box.Wit.openers e he (fun _ => 0) 1 (10 + |z|) one_pos (by linarith [abs_nonneg z])
  exact ⟨n, ⟨x.a, x.b, ⟨x.O.gad, x.O.serves, x.O.φ, x.O.one, x.O.sum⟩, ⟨x.w.one, x.w.two, x.w.fits, x.w.row, x.w.lib, x.w.same⟩, x.s, x.A, x.M⟩, ok,
    by show z ≤ 8 * x.s ^ 2; rw [s]; nlinarith [le_abs_self z, abs_nonneg z]⟩
/-- At the row of 3 of 5 with two corrupt parties and 2^64 - 1 sessions, the premises of Bounded hold with the translated bodies
of KMACXOF256 and ML-DSA-87, for any counts of calls and messages. -/
def Stocked : Prop := ∀ φ : Fns, ∃ ρ ∈ served, ρ.t = 3 ∧ ρ.n = 5 ∧ ∃ (κ : Caps ρ.n) (X : Tables φ.stock κ → rime.Ext), ∃ U : PieceSet (G φ.stock κ), ∃ i,
  κ.C.card = 2 ∧ (∀ g, Computes (X := Rime.Tie.keyed (X g)) φ.stock g.oracles) ∧ Bound.Fit U i ∧
  Model.Covers (φ.stock.world87 κ) ⟨0, 3, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64 - 1⟩ ∧ ∀ q N, ∃ (n : ℕ) (y : Bound.Choice ρ (Fin (n + 1))),
    y.Ok ∧ Joined.growth (φ.stock.world87 κ) true (.counted q) (2 * N) ≤ 8 * y.s ^ 2
attribute [local irreducible] Rime.Tie.Fns.stock
set_option maxRecDepth 20000 in
theorem stocked : Stocked := fun φ => by
  have _ : Rime.Tie.Form := { mode := .plain }
  have _ : MaskedForm.Tie.Shown := ⟨true⟩
  obtain ⟨ρ, hρ, ht, hn⟩ : ∃ ρ ∈ served, ρ.t = 3 ∧ ρ.n = 5 := by decide +kernel
  obtain ⟨t, n, a, b, c, d, e, f, g', h, i, j, k, l, m, o, p, r, s, u, v⟩ := ρ
  obtain rfl : t = 3 := ht
  obtain rfl : n = 5 := hn
  let κ : Caps (Row.n ⟨3, 5, a, b, c, d, e, f, g', h, i, j, k, l, m, o, p, r, s, u, v⟩) :=
    ⟨({0, 1} : Finset (Fin 5)), (2 : Fin 5), 1, 3, 2 ^ 70, 2 ^ 68, 2 ^ 64⟩
  choose X hX using fun g : Tables φ.stock κ =>
    MaskedForm.Tie.Witness.bodies_at MaskedForm.Tie.bodies_meet φ _
      (show MaskedForm.Tie.Oracles φ.stock (ρ := rowOf ⟨3, 5, a, b, c, d, e, f, g', h, i, j, k, l, m, o, p, r, s, u, v⟩) κ from g.oracles)
  exact ⟨_, hρ, rfl, rfl, κ, X, ⟨({0, 1} : Finset (Fin 5)), rfl⟩, (2 : Fin 5), rfl, hX, ⟨show (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)) by decide, Finset.Subset.refl _,
    by show (List.finRange 5).find? (· ∉ ({0, 1} : Finset (Fin 5))) = some 2; decide, by simp [κ], by simp [κ], Rime.Tie.Witness.stock_sound φ⟩,
    by simp [Model.Covers, κ], fun _ _ => chosen hρ _⟩
end Rime.Mldsa87.StampedTie.Witness
