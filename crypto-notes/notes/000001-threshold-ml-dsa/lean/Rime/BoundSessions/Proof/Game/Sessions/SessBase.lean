import Rime.BoundSessions.Proof.Game.Sessions.EndBase
import Rime.BoundSessions.Proof.Game.Sessions.Plan
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Masked Rime.BoundSessions.Model.End
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O Z β : Type} {V : Z → Type}

def Allows (room : Room) (n : List (Note (setting ρ W))) : Prop :=
  (.offer ∈ n → room.offer) ∧ (.commit ∈ n → room.offer ∧ room.commit) ∧ ∀ S ct msg, Note.bind S ct msg ∈ n → room.bind ct
theorem avg_then (τ : (z : Z) → V z) {p : Prog Z V β} {α : Type} {f f' : β → Prog Z V α} {G G' : α → ℝ≥0∞}
    (h : ∀ b, avg (fixed τ (f b)) G ≤ avg (fixed τ (f' b)) G') : avg (fixed τ (p >>= f)) G ≤ avg (fixed τ (p >>= f')) G' := by
  rw [fixed_bind, fixed_bind, avg_bind, avg_bind]; exact avg_le_avg fun b _ => h b
theorem avg_dead (τ : (z : Z) → V z) {α : Type} {p : Prog Z V α} {P : α → Prop} (l : Leaves P p) {G : α → ℝ≥0∞}
    (z : ∀ a, P a → G a = 0) (c : ℝ≥0∞) : avg (fixed τ p) G ≤ c :=
  (avg_le_avg fun a ha => (z a (Caps.fixed_leaves τ l a ha)).le).trans
    ((avg_const _ 0).le.trans zero_le)
theorem leaves_if {α : Type} {P : α → Prop} {c : Prop} {d : Decidable c} {p q : Prog Z V α} (h : c → Leaves P p)
    (h' : ¬ c → Leaves P q) : Leaves P (@ite _ c d p q) := by
  by_cases e : c
  · rw [if_pos e]; exact h e
  · rw [if_neg e]; exact h' e
theorem pure_le (τ : (z : Z) → V z) {α : Type} {a : α} {G G' : α → ℝ≥0∞} (h : G a ≤ G' a) :
    avg (fixed τ (pure a : Prog Z V α)) G ≤ avg (fixed τ (pure a : Prog Z V α)) G' := by
  rw [avg_pure', avg_pure']; exact h
abbrev Out' (ρ : Row) (W : World ρ.n) (y : Masked.Req ρ W) := Option y.Rep × Masked.Link ρ W × List (Note (setting ρ W))
variable (τ : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans)
theorem step_le (gr : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Room) (y : Masked.Req ρ W) (s : Masked.Link ρ W)
    (G G' : Option y.Rep × Masked.Link ρ W × List (Note (setting ρ W)) → ℝ≥0∞) (h : ∀ r, G r ≤ G' r) (z : ∀ r, ¬ Allows room r.2.2 → G r = 0) :
    avg (fixed τ (Masked.step gr a free y s)) G ≤ avg (fixed τ (Masked.step gr a room y s)) G' := by
  cases y with
  | offer =>
    by_cases c : room.offer
    · simp only [Masked.step, free, c, if_true]; exact avg_le_avg fun r _ => h r
    · simp only [Masked.step, free, c, if_true, Bool.false_eq_true, if_false]
      refine avg_dead τ (P := fun r : Out' ρ W .offer => r.2.2 = [Note.offer]) ?_ (fun r e => z r ?_) _
      · exact leaves_bind (leaves_true _) fun _ _ => rfl
      · rw [e]; exact fun w => c (w.1 (List.mem_singleton_self _))
  | commit u salt S hds =>
    by_cases c : (s.offered u ∧ a.i ∈ S.1 ∧ hds a.i = u) ∧ room.offer ∧ room.commit
    · simp only [Masked.step, free, c, and_self, if_true]; exact avg_le_avg fun r _ => h r
    · by_cases c' : s.offered u ∧ a.i ∈ S.1 ∧ hds a.i = u
      · simp only [Masked.step, free, c', and_self, if_true]
        refine avg_dead τ (P := fun r : Out' ρ W (.commit u salt S hds) => Note.commit ∈ r.2.2) ?_
          (fun r e => z r fun w => c ⟨c', w.2.1 e⟩) _
        exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
          leaves_if (fun _ => leaves_bind (leaves_true _) fun _ _ => List.mem_cons_of_mem _ (List.mem_singleton_self _))
            fun _ => List.mem_singleton_self _
      · simp only [Masked.step, free, c', false_and, if_false]; exact pure_le τ (h _)
  | reveal u S cms sealed ctx M =>
    simp only [Masked.step, free]
    split
    · split_ifs with c c'
      · refine avg_then τ fun mu => avg_then τ fun ct => ?_
        by_cases b : room.bind ct
        · rw [if_pos b]; exact avg_then τ fun _ => avg_then τ fun _ => pure_le τ (h _)
        · rw [if_neg b]
          refine avg_dead τ (P := fun r : Out' ρ W (.reveal u S cms sealed ctx M) => r.2.2 = [Note.bind S ct (format ctx M)])
            ?_ (fun r e => z r ?_) _
          · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
          · rw [e]; exact fun w => b (w.2.2 S ct (format ctx M) (List.mem_singleton_self _))
      · exact pure_le τ (h _)
      · exact pure_le τ (h _)
    · exact pure_le τ (h _)
  | sign u sd t => exact avg_le_avg fun r _ => h r

theorem Fits.sublist {k : Counts} {l l' : Log ρ W} (e : List.Sublist l l') (h : Fits k l') : Fits k l := by
  refine ⟨e.countP_le.trans h.1, fun gid => ⟨le_trans ?_ (h.2 gid).1, le_trans (card_le_card ?_) (h.2 gid).2⟩⟩
  · exact ((e.filter _).map _).countP_le
  · intro c m
    obtain ⟨j, S, msg, hm⟩ := Caps.mem_contents.1 m
    exact Caps.mem_contents.2 ⟨j, S, msg, ((e.filter _).map _).subset hm⟩
abbrev Rooms (k : Counts) (ρ : Row) (W : World ρ.n) : Prop := ∀ (l l' : Log ρ W) gid, Logs l l' →
  (∀ n : Log ρ W, Fits k (n ++ l) → (room (G := setting ρ W) l' gid).offer) ∧
  (∀ (n : Log ρ W) j, (gid, j, Note.commit) ∈ n → Fits k (n ++ l) → (room (G := setting ρ W) l' gid).commit) ∧
  ∀ j S ct msg, Fits k ((gid, j, .bind S ct msg) :: l) → (room (G := setting ρ W) l' gid).bind ct

end Rime.BoundSessions.Model.Sess
