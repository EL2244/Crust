import Graupel.Adaptive.Keys.Proof.HopToss
import Graupel.Adaptive.Whole.Proof.HopSeals
/-! # After influenced keys: openers are drawn late -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide
variable {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool) {B : Asker S E} {q m : ℕ}

theorem seal_costs (n1 : 1 ≤ n) (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m) (a t : ℕ) :
    Whole.Costs (sealRate a t) ((committed S F n N rel).run B ()) (11 * a + (a * q + (128 * t + 38 * a) * m)) := by
  obtain ⟨κ⟩ : Nonempty Dealt := ⟨((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)⟩
  have up := (sealing_follows a t ⟨F, n, N, .above κ.1.table⟩ κ).up
  refine vault_costs S F n N rel ⟨a, a, 0, t, 6 * a, 0, 0⟩ 0 n1 (fun k _ _ _ n => k ≤ n) (fun _ k _ _ _ n => k ≤ n)
    (up (fun _ => none, []) .start .start) (fun _ => up) (fun P κ => .of (sealing_follows a t P κ))
    (fun W P κ => counts_ahead (written W) (sealing_follows a t P κ)) (fun _ => le_rfl)
    (fun C d k s s' m r => ?_) (priced_le h h' le_rfl (by dsimp only; omega))
  refine spent_load (picked d C) _ fun W v m' l => ?_
  exact ⟨s', r.trans l⟩
set_option exponentiation.threshold 600 in
theorem seals_le : Seals := fun S _ F n N rel B n1 _ _ q m h h' => by
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  obtain ⟨a, b, e, l⟩ := seal_terms q m
  have ora : Law.Calls Commit.Call.isOra ((committed S F n N rel).run B ()) (q + 38 * m + 11) :=
    Law.calls_mono ((seal_costs S F n N rel n1 h h' 1 0).calls fun x => by cases x <;> simp [sealRate, Commit.Call.isOra]) (by omega)
  have tests : Law.Calls Commit.Call.tests ((committed S F n N rel).run B ()) (128 * m) :=
    Law.calls_mono ((seal_costs S F n N rel n1 h h' 0 1).calls fun x => by cases x <;> simp [sealRate, Commit.Call.tests]) (by omega)
  have gains := (Pass.meets _ _ _ _ _).1 ((committed S F n N rel).run B) _ fun _ => ora
  have near := Commit.bound _ _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (r ▸ a) le_rfl b
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c, add_zero] at near
  exact (near_zero near (add_nonneg (chance_nonneg ..) e)).trans (add_le_add le_rfl l)
end Graupel.Adaptive.After
