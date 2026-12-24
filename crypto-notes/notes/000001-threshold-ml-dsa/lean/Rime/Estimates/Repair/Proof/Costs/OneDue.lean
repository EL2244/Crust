import Rime.Estimates.Repair.Proof.Costs.AskStep
import Rime.Estimates.Repair.Proof.Costs.OneLone
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def due (l : List (Party G × Option (Run G))) : ℕ := (l.map fun x => stage x.2).sum + 5 * (G.W.qRun - l.length)
theorem due_set {l : List (Party G × Option (Run G))} {m i a o} (e : l[m]? = some (i, some a)) (h : stage o < stage (some a)) :
    due (l.set m (i, o)) + 1 ≤ due l := by
  have : ((l.set m (i, o)).map fun x => stage x.2).sum + stage (some a) = (l.map fun x => stage x.2).sum + stage o := by
    induction l generalizing m with
    | nil => cases e
    | cons z l ih =>
      cases m with
      | zero => cases e; simp; omega
      | succ m => have := ih e; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
  simp only [due, List.length_set]; omega
theorem serve_start (hR : G.W.qG ≤ 1) (i : Party G) {s : Up T} (h : Lone s) : (∃ v, serve C' ld 0 (.start i) s = pure (v, s)) ∨
    Leaves (fun y => Lone y.2 ∧ due y.2.insts + 1 ≤ due s.insts) (serve C' ld 0 (.start i) s) := by
  cases e : s.params with
  | none => exact .inl ⟨none, by simp only [serve, e]⟩
  | some p =>
    by_cases c : Honest i ∧ s.insts.length < G.W.qRun ∧ (i = G.W.h → s.insts.countP (·.1 = i) < G.W.qG)
    swap; · exact .inl ⟨none, by simp only [serve, e, if_neg c]⟩
    refine .inr ?_
    simp only [serve, e, if_pos c]
    refine leaves_map _ fun y => ⟨⟨h.1, fun n u => ?_⟩, ?_⟩
    · dsimp only at u ⊢
      by_cases d : i = G.W.h
      · have z : s.insts.countP (·.1 = i) = 0 := by have := c.2.2 d; omega
        rw [if_pos ⟨d, z⟩]
        by_cases l : n < s.insts.length
        · rw [List.getElem?_append_left l, List.getElem?_eq_getElem l] at u
          exact absurd (by simpa [d] using u) (List.countP_eq_zero.1 z _ (List.getElem_mem l))
        · obtain ⟨w, u, -⟩ := Option.map_eq_some_iff.1 u
          have := (List.getElem?_eq_some_iff.1 u).1; simp at this; congr 1; omega
      · rw [if_neg fun a => d a.1]
        by_cases l : n < s.insts.length
        · rw [List.getElem?_append_left l] at u; exact h.2 n u
        · rw [List.getElem?_append_right (by omega)] at u
          obtain ⟨w, u, v⟩ := Option.map_eq_some_iff.1 u
          rw [List.mem_singleton.1 (List.mem_of_getElem? u)] at v; exact absurd v d
    · have := c.2.1; have : stage (y.map (Run.one (G := G) 0 0)) ≤ 4 := by cases y <;> simp [stage]
      simp only [due, List.map_append, List.sum_append, List.length_append]; simp; omega
theorem serve_step (m : ℕ) (r : Reply G) {s : Up T} (h : Lone s) : (∃ v, serve C' ld 0 (.step m r) s = pure (v, s)) ∨
    Leaves (fun y => Lone y.2 ∧ due y.2.insts + 1 ≤ due s.insts) (serve C' ld 0 (.step m r) s) := by
  by_cases c : ∃ p i a, s.params = some p ∧ s.insts[m]? = some (i, some a)
  swap
  · refine .inl ⟨none, ?_⟩
    rw [serve]; split
    · rename_i p i a e e'; exact absurd ⟨p, i, a, e, e'⟩ c
    · rfl
  obtain ⟨p, i, a, e, e'⟩ := c
  refine .inr ?_
  simp only [serve, e, e']
  refine leaves_bind (next_step s a r) fun y u => leaves_map _ fun _ => ⟨⟨h.1, fun n w => h.2 n ?_⟩, due_set e' ?_⟩
  · dsimp only at w
    rw [← List.getElem?_map, List.map_set] at w; rw [← List.getElem?_map, ← w]
    by_cases d : m = n
    · subst d; rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e').1), List.getElem?_map, e']; rfl
    · rw [List.getElem?_set_ne d]
  · cases y
    · cases a <;> simp [stage]
    · exact u _ rfl
end Rime.Estimates.Repair.Costs
