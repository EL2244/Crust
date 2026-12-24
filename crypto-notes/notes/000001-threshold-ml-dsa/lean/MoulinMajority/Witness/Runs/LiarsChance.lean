import MoulinMajority.Witness.Runs.LiarsHost2
open Common.Hop Moulin.Base
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

theorem step_walk (g : Oracles) {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (hy : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) (hz : z.2.2 = false) :
    y.2.2 = false ∧ Walk g (host (μR (G := G)) x (z.1, z.2.1)) (r, (y.1, y.2.1)) := by
  obtain ⟨w, s, b⟩ := z
  simp only at hz; subst hz
  simp only [step] at hy
  rw [show at' Task.plan g = μL g from rfl, ← answer_φ g x w] at hy
  have hy' : (r, y) ∈ ((fixed g ((answer Task.plan (μR (G := G)) x w).run s)).map
      fun q => (q.1.1, q.1.2, (q.2, false))).support := by
    simp only [φ, StateT.run, PMF.map_comp] at hy; exact hy
  obtain ⟨q, hq, he⟩ := (PMF.mem_support_map_iff _ _ _).1 hy'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, by simp only [host]; exact (walk_of_mem_fixed g _ hq).map _⟩

def moves : List (Move G) → Prog (Move G) Move.Reply Unit
  | [] => pure ()
  | x :: xs => call x >>= fun _ => moves xs

theorem path_walk (g : Oracles) {z : Play G} {xs : List (Move G)} {z' : Play G} (h : Path Task.plan g z xs z')
    (hz : z.2.2 = false) : z'.2.2 = false ∧
      Walk g ((moves xs).serve (host (μR (G := G))) (z.1, z.2.1)) ((), (z'.1, z'.2.1)) := by
  induction h with
  | nil z => exact ⟨hz, .ret _⟩
  | cons x z r y xs z' hy _ ih =>
    obtain ⟨hy2, hw⟩ := step_walk g hy hz
    obtain ⟨h2, hw'⟩ := ih hy2
    refine ⟨h2, ?_⟩
    have := Four.Wit.Walk.Under.bind (O := g) (h := host (μR (G := G)))
      (f := fun _ => moves xs) (Four.Wit.Walk.Under.call hw) hw'
    exact this

theorem chance_pos_walk {α : Type} (last : α → State G → X Bool) (A : Adversary G α) (g : Oracles)
    (hg : ∀ z, g z ∈ (Ora.law z).support) {a : α} {z' : GameState G}
    (hA : Walk g ((A ()).serve (host (μR (G := G))) GameState.init) (a, z')) (hl : Walk g (last a z'.2) true) :
    0 < (game last).chance A := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Walk.lazy hg ?_ _ nofun)) (PMF.apply_ne_top _ _)
  simp only [Game.play, game, Game.on, raise_lower, play]
  exact (Walk.pure _).bind (hA.bind hl)

end MoulinMajority.Witness
