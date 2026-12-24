import GyreHelped.Engine.Proof.Circuit.Basic
/-! # Circuits side by side, in the clear

Run in the clear, two circuits side by side open, round by round, what each opens alone, the first's shows first, and reach
the pair of their results. So a batch's openings and results are its groups'. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Function Common

/-- Two lists of rounds side by side: round by round, the first's values and then the second's. -/
def zipRounds {X : Type} : List (List X) → List (List X) → List (List X)
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a ++ b) :: zipRounds l l'

namespace Circ
variable {κ : ℕ} {α β γ : Type}

theorem run_map_id (g : α → β) (c : Circ κ (Fin κ → Fq) α) : (c.map id g).run = (c.run.1, g c.run.2) := by
  induction c with
  | ret a => rfl
  | ask v k ih =>
    have hv : v.map (Show.map id) = v := by
      rw [show Show.map (id : (Fin κ → Fq) → Fin κ → Fq) = id from funext Show.map_id, List.map_id]
    simp only [Circ.map, Circ.run, hv, ih]

theorem opened_map_id (g : α → β) (c : Circ κ (Fin κ → Fq) α) : (c.map id g).opened = c.opened := by
  simp only [Circ.opened, run_map_id]

theorem run2_map_id (g : α → β) (c : Circ κ (Fin κ → Fq) α) : (c.map id g).run.2 = g c.run.2 := by
  rw [run_map_id]

theorem pair_run (c : Circ κ (Fin κ → Fq) α) (d : Circ κ (Fin κ → Fq) β) :
    (c.pair d).opened = zipRounds c.opened d.opened ∧ (c.pair d).run.2 = (c.run.2, d.run.2) := by
  induction c generalizing d with
  | ret a =>
    show (d.map id fun b => (a, b)).opened = _ ∧ (d.map id fun b => (a, b)).run.2 = _
    rw [opened_map_id, run2_map_id]
    exact ⟨by cases h : d.opened <;> rfl, rfl⟩
  | ask v k ih =>
    cases d with
    | ret b =>
      show ((Circ.ask v k).map id fun a => (a, b)).opened = _ ∧ ((Circ.ask v k).map id fun a => (a, b)).run.2 = _
      rw [opened_map_id, run2_map_id]
      exact ⟨by simp [Circ.opened, Circ.run, zipRounds], rfl⟩
    | ask w k' =>
      have ht : ((v ++ w).map Show.value).take v.length = v.map Show.value := by
        rw [List.map_append, List.take_left' (by simp)]
      have hd : ((v ++ w).map Show.value).drop v.length = w.map Show.value := by
        rw [List.map_append, List.drop_left' (by simp)]
      obtain ⟨h1, h2⟩ := ih (v.map Show.value) (k' (w.map Show.value))
      refine ⟨?_, ?_⟩
      · show List.map (List.map Show.value) ((v ++ w) :: ((k _).pair (k' _)).run.1) = _
        rw [ht, hd]
        show ((v ++ w).map Show.value) :: ((k _).pair (k' _)).opened = _
        rw [h1]
        simp [Circ.opened, Circ.run, zipRounds]
      · show ((k _).pair (k' _)).run.2 = _
        rw [ht, hd, h2]
        rfl

/-- Side by side, the openings of each part decide those of the whole. -/
theorem opened_pair_congr {c c' : Circ κ (Fin κ → Fq) α} {d d' : Circ κ (Fin κ → Fq) β} (hc : c.opened = c'.opened)
    (hd : d.opened = d'.opened) : (c.pair d).opened = (c'.pair d').opened := by
  rw [(pair_run c d).1, (pair_run c' d').1, hc, hd]

theorem all_run (B : ℕ) (c : Fin B → Circ κ (Fin κ → Fq) α) : (all B c).run.2 = fun b => (c b).run.2 := by
  induction B with
  | zero => funext b; exact b.elim0
  | succ B ih =>
    show ((c 0).pair (all B fun b => c b.succ)).map id (fun p => Fin.cons (α := fun _ => α) p.1 p.2) |>.run.2 = _
    rw [run2_map_id, (pair_run _ _).2, ih]
    funext b
    refine Fin.cases rfl (fun b => rfl) b

theorem all_opened_congr (B : ℕ) {c c' : Fin B → Circ κ (Fin κ → Fq) α} (h : ∀ b, (c b).opened = (c' b).opened) :
    (all B c).opened = (all B c').opened := by
  induction B with
  | zero => rfl
  | succ B ih =>
    show (((c 0).pair (all B fun b => c b.succ)).map id _).opened = (((c' 0).pair (all B fun b => c' b.succ)).map id _).opened
    rw [opened_map_id, opened_map_id]
    exact opened_pair_congr (h 0) (ih fun b => h b.succ)
end Circ
end GyreHelped.Engine
