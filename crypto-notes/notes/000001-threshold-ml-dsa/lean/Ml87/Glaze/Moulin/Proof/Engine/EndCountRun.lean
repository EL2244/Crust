import Ml87.Glaze.Moulin.Proof.Engine.EndCountCost
-- A copy of `Moulin.Proof.Engine.EndCountRun`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {κ : Dist → ℝ≥0∞}

theorem cost_one (d : ℕ) (l : Dist) (P : Prop) :
    cost κ (if P then elt d (draw (G := G) l) else pure 0) ≤ if P then (16384 / d : ℕ) * κ l else 0 := by
  split_ifs
  · exact cost_elt_le (cost_draw l).le
  · simp

theorem cost_secrets (j : Party G) (l : Dist) : cost κ (secrets j l) ≤ 121344 * κ l := by
  unfold secrets
  refine le_trans (cost_bind_le (cost_family_le fun x => cost_one _ l _) fun a =>
    cost_bind_le (b2 := 0) (cost_family_le fun x => cost_one _ l _) fun b => (le_rfl : cost κ (pure (a, b) : PartyProg G _) ≤ 0)) ?_
  have hp : ∀ x : Part G, (if (match x with | .lk _ => False | .rk i _ => i = j | _ => True) then
      ((16384 / x.stride : ℕ) : ℝ≥0∞) * κ l else 0) ≤
      (if x = .sk then 16384 * κ l else 0) + (if x = .uk then 16384 * κ l else 0) + (if x = .ck then 16384 * κ l else 0) +
      (∑ e : Fin 6, if x = .rk j e then 1024 * κ l else 0) + ∑ g : Fin 42, if x = .cn g then 128 * κ l else 0 := by
    intro x
    cases x with
    | rk i e => by_cases h : i = j <;> simp [h, Part.stride]
    | _ => simp [Part.stride]
  have hl : ∀ x : Relation G, (if (match x with | .ko _ | .cl _ => False | .ua i _ => i = j | _ => True) then
      ((16384 / x.stride : ℕ) : ℝ≥0∞) * κ l else 0) ≤
      (∑ e : Fin 6, if x = .ua j e then 1024 * κ l else 0) + (∑ g : Fin 32, if x = .ub g then 1024 * κ l else 0) +
      (if x = .ca then 16384 * κ l else 0) + ∑ g : Fin 42, if x = .cb g then 128 * κ l else 0 := by
    intro x
    cases x with
    | ua i e => by_cases h : i = j <;> simp [h, Relation.stride]
    | _ => simp [Relation.stride]
  refine (add_le_add (sum_le_sum fun x _ => hp x) (add_le_add (sum_le_sum fun x _ => hl x) le_rfl)).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun (x : Part G) (e : Fin 6) => if x = .rk j e then 1024 * κ l else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Part G) (g : Fin 42) => if x = .cn g then 128 * κ l else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Relation G) (e : Fin 6) => if x = .ua j e then 1024 * κ l else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Relation G) (g : Fin 32) => if x = .ub g then 1024 * κ l else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Relation G) (g : Fin 42) => if x = .cb g then 128 * κ l else 0)]
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [add_zero]; push_cast; ring

theorem cost_drawn (j : Party G) : cost κ (drawn j) ≤ 154112 * κ .small + 2883584 * κ (.wide 16 9062201101803) +
    256 * κ (.wide 21 182778553957199204) + 256 * κ (.wide 5 5778) + 256 * κ (.wide 6 0) + 24 * κ (.wide 51 0) +
    1301 * κ (.wide 13 0) :=
  le_trans (cost_bind_le (cost_secrets j .small) fun ⟨w, e⟩ =>
    cost_bind_le (cost_family_le fun _ => cost_elt_le (cost_draw _).le) fun nz =>
    cost_bind_le (cost_family_le fun _ => cost_elt_le (cost_draw _).le) fun e0 =>
    cost_bind_le (cost_family_le fun _ => cost_elt_le (cost_draw _).le) fun e1 =>
    cost_bind_le (cost_family_le fun _ => cost_family_le fun _ => (cost_draw _).le) fun ym =>
    cost_bind_le (cost_family_le fun _ => cost_family_le fun _ => (cost_cube _).le) fun cu =>
    cost_bind_le (cost_family_le fun _ => cost_family_le fun _ => (cost_draw _).le) fun ga =>
    cost_bind_le (cost_family_le fun _ => cost_elt_le (cost_below _).le) fun u =>
    cost_bind_le (b2 := 0) (cost_bind_le (cost_unif _).le fun _ => cost_bind_le (b2 := 0)
      (cost_family_le fun _ => (cost_draw _).le) fun _ => (le_rfl : cost κ (pure _ : PartyProg G _) ≤ 0)) fun _ => (le_rfl : cost κ (pure _ : PartyProg G _) ≤ 0)) (by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      simp only [Nat.div_one, Nat.cast_ofNat, zero_add]
      exact le_of_eq (by ring))
end Moulin.Engine.End
