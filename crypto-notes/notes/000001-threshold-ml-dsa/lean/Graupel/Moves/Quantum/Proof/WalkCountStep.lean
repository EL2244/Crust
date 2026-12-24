import Graupel.Moves.Proof.CountPlay
/-! # Across resharing: a request pays for the pair keys of its run -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via costs_serve costs_drawn)
open Graupel.Falls (Spent spent_of)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q α β : Type} {R : Q → Type} {j : ℕ}

/-- A call for a pair key weighs 2, for its two reads on capsules. -/
def links : Ask E L CT → ℕ | .key (.link ..) => 2 | _ => 0
def Greeted : Stage L → Prop | .greeted .. => True | _ => False
/-- At most j runs wait for their pair keys. -/
def Owes (c : Core E L) (j : ℕ) : Prop := ∃ T : Finset ℕ, #T ≤ j ∧ ∀ r, Greeted (c.runs r) → r ∈ T
/-- The step forms the pair keys of its run. -/
def Links (c : Core E L) (r : ℕ) (x : Msg CT) : Prop := Greeted (c.runs r) ∧ x matches .greetings ..
theorem free_whenever {m : ℕ} {p : Fin m → Prop} {f : Fin m → Reshare.Steps E L CT β} (h : ∀ i, Whole.Costs links (f i) 0) :
    Whole.Costs links (whenever p f) 0 := (costs_each fun _ => costs_ite (fun _ => costs_map (h _)) costs_pure).mono (Nat.mul_zero _).le
theorem costs_advance (c : Core E L) (r) (x : Msg CT) : Whole.Costs links (advance c r x) (if Links c r x then 512 else 0) := by
  unfold advance Links; dsimp only
  split
  · rename_i e
    rw [if_pos (c := Greeted _ ∧ _) ⟨by rw [e]; trivial, rfl⟩]
    exact costs_ite (fun _ => costs_next (costs_call (n := 0) _ le_rfl) (by omega) fun _ => costs_next
      (costs_each (n := 2) fun _ => costs_elim costs_pure fun _ => costs_call _ le_rfl) (by omega) fun _ =>
        costs_then (free_whenever fun _ => costs_call _ le_rfl) (by omega)) costs_pure
  all_goals
    refine Whole.Costs.mono (n := 0) ?_ (Nat.zero_le _)
    repeat' first
      | with_reducible exact costs_pure
      | with_reducible refine costs_ite (fun _ => ?_) ?_
      | exact costs_map (free_whenever fun _ => costs_call _ le_rfl)
      | (with_reducible refine costs_add (n := 0) (m := 0) ?_ fun _ => ?_
         · first
           | exact costs_call _ le_rfl | exact free_whenever fun _ => costs_call _ le_rfl
           | exact costs_map (free_whenever fun _ => costs_call _ le_rfl))
theorem leaves_if {P : α → Prop} {b : Prop} {_ : Decidable b} {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if b then p else p') := by split <;> assumption
theorem leaves_advance (c : Core E L) (r) (x : Msg CT) : Leaves (fun y => y.2.runs = c.runs ∧ ¬ Links c r x ∨
    ∃ z, ¬ Greeted z ∧ y.2.runs = update c.runs r z) (advance c r x) := by
  unfold advance; dsimp only
  split
  rotate_right
  · rename_i y _ _ no _ _ _ _ _
    refine .inl ⟨rfl, fun ⟨a, b⟩ => ?_⟩
    cases e : c.runs r <;> rw [e] at a <;> first | exact a | skip
    cases y <;> first | exact no _ _ _ _ _ e rfl | cases b
  all_goals
    repeat' first
      | exact Or.inr ⟨_, id, rfl⟩
      | with_reducible refine leaves_if ?_ ?_
      | exact leaves_map _ fun _ => Or.inr ⟨_, id, rfl⟩
      | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem leaves_fed {P : α → Prop} (s : Seed) {p : Prog Q R α} (h : Leaves P p) : Leaves P (fed s p) := by
  induction p with
  | ret => exact h
  | draw q k ih => unfold fed; split; exacts [ih _ (h _), fun b => ih b (h b)]
  | ask x k ih => exact fun r => ih r (h r)
/-- Marks a request to reshare. -/
def asked (x : Input' L kem) : ℕ := if (told x).Nonempty then 1 else 0
theorem step_owes {c : Core E L} (o : Owes c j) (r) (x : Input' L kem) (s : Seed) : ∃ a j', j' + a ≤ j + asked x ∧
    Whole.Costs links (fed s (c.step r x)) (512 * a) ∧ Leaves (Owes ·.2 j') (fed s (c.step r x)) := by
  suffices ∃ a j', j' + a ≤ j + asked x ∧ Whole.Costs links (c.step r x) (512 * a) ∧ Leaves (Owes ·.2 j') (c.step r x) from
    this.imp fun _ => .imp fun _ h => ⟨h.1, (oneDraw_step c r x).costs h.2.1 s, leaves_fed s h.2.2⟩
  obtain ⟨T, a, b⟩ := id o
  unfold Core.step; dsimp only; split
  · exact ⟨0, j, Nat.le_add_right .., trivial, o⟩
  · refine ⟨0, j, Nat.le_add_right .., costs_elim costs_pure fun _ => costs_map (costs_via ?_ (costs_none _)), ?_⟩
    · rintro (_ | _ | _) <;> exact costs_call _ le_rfl
    · cases c.held; exacts [o, leaves_map _ fun _ => o]
  next q h =>
    have o' : Owes c (j + 1) := ⟨T, by omega, b⟩
    refine ⟨0, j + 1, by simp [asked, told_start h], costs_ite (fun _ => costs_elim costs_pure fun me => costs_map (costs_drawn fun _ =>
      costs_add (n := 0) (m := 0) (costs_call _ le_rfl) fun _ => costs_add (n := 0) (m := 0) (costs_call _ le_rfl) fun _ =>
        costs_add (n := 0) (m := 0) (free_whenever fun _ => costs_call _ le_rfl) fun _ => costs_pure)) costs_pure, leaves_if ?_ o'⟩
    cases c.role q
    · exact o'
    refine leaves_bind (P := fun y : Reply kem.CT × Core E L => Owes y.2 (j + 1)) ?_ fun _ => id
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    refine ⟨insert r T, (card_insert_le ..).trans (by omega), fun r' g => ?_⟩
    by_cases e : r' = r
    exacts [e ▸ mem_insert_self .., mem_insert_of_mem (b r' (by simpa [Core.put, e] using g))]
  next y _ =>
    have gone {c' : Core E L} {z} (n : ¬ Greeted z) (e : c'.runs = update c.runs r z) (r') (g : Greeted (c'.runs r')) : r' ∈ T.erase r := by
      by_cases u : r' = r
      exacts [absurd (by simpa [e, u] using g) n, mem_erase.2 ⟨u, b r' (by simpa [e, u] using g)⟩]
    have w := costs_advance c r y
    by_cases k : Links c r y
    · have := card_erase_add_one (b r k.1)
      exact ⟨1, j - 1, by omega, costs_map (w.mono (if_pos k).le), leaves_bind (leaves_advance c r y) fun _ u =>
        let ⟨_, n, e⟩ := u.resolve_left (·.2 k); ⟨T.erase r, by omega, gone n e⟩⟩
    · exact ⟨0, j, Nat.le_add_right .., costs_map (w.mono (if_neg k).le), leaves_bind (leaves_advance c r y) fun _ u =>
        u.elim (fun u => ⟨T, a, u.1 ▸ b⟩) fun ⟨_, n, e⟩ => ⟨T.erase r, card_erase_le.trans a, gone n e⟩⟩

/-! ## A history -/
/-- A read on both capsules weighs 1. -/
def paired : PrfIn CT → ℕ | .pair .. => 1 | _ => 0
def Need.paired : Need L CT → ℕ | .prf _ _ x => Count.paired x | _ => 0
variable (F : Prims E L kem.CT)
theorem costs_store (i x g) : Whole.Costs Need.paired (store F i x g) (links (E := E) (.key x)) := by
  rcases x with _ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ <;> simp only [store, links]
  case link => cases g.sent r k; exacts [trivial, ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩]
  case keep =>
    exact costs_add (n := 128 * 0) (m := 0) (costs_each fun _ => costs_ite (fun _ => trivial) (costs_call _ le_rfl))
      fun _ => costs_map (costs_call _ le_rfl)
  case send => split_ifs <;> exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  case draw => split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- The number of requests among the inputs of a machine. -/
def requested (l : Past L kem) : ℕ := (l.map fun y => asked y.2.1).sum
theorem spent_history {m : Machine E L kem} (o : Owes m.1 0) : ∀ l n, 512 * requested l ≤ n →
    Spent (Sum.elim (fun _ => 0) (paired ·.2)) (history F m l) n fun s k => ∃ j, Owes s.1.1 j ∧ n + 512 * j ≤ k + 512 * requested l
  | [], _, _ => ⟨0, o, le_rfl⟩
  | y :: l, n, u => by
    have e : requested (y :: l) = asked y.2.1 + requested l := rfl
    refine (spent_history o l n (by omega)).bind fun s k ⟨j, a, b⟩ => ?_
    obtain ⟨i, j', c, w, v⟩ := step_owes (c := knowing F y.2.2.2 s.1.1) a y.1 y.2.1 y.2.2.1
    refine spent_of (costs_map (costs_serve (fun
      | .oracle _, _ => costs_map (costs_call _ le_rfl)
      | .hash _, _ => costs_pure
      | .key x, g => costs_via (fun | .prf .. => costs_call _ le_rfl | .wrap .. | .unwrap _ => costs_pure) (costs_store F _ x g)) w _))
      (leaves_bind (Quantum.Live.serve v _ _) (P' := (Owes ·.1.1 j')) fun _ => id) (by omega) fun _ _ p q => ⟨j', p, by omega⟩
end Graupel.Reshare.Moves.Steady.Walk.Count
