import Rep3.Spec.StreamLengths
import Rep3.Circuit.Schedule
/-! The schedule with turns and early checks is sound. -/
namespace Faest.Rep3.E2E.Paced
open Sched
variable {full : List Product → Bool}

theorem flatten_take {α} (l : List α) (C k : Nat) : (tab k fun c => (l.drop (C * c)).take C).flatten = l.take (C * k) := by
  induction k with
  | zero => simp [tab]
  | succ k ih => rw [tab, List.range_succ, List.map_append, List.flatten_append, ← tab, ih, Nat.mul_succ, List.take_add]; simp

theorem products_turns (i : Instr) : products (turns i) = i.products := by
  cases i <;> try rfl
  next ps =>
  have := (flatten_take ps (2 ^ 25) (ps.length / 2 ^ 25 + 1)).trans (List.take_of_length_le (by omega))
  simpa only [turns, products, tab, List.flatMap_map, Instr.products, List.flatMap_def, List.map_map, Function.comp_def] using this

theorem mem_turns {i j : Instr} (h : j ∈ turns i) :
    (j = i ∧ turns i = [i] ∧ i.products = []) ∨ ∃ ps qs, i = .layer ps ∧ j = .layer qs ∧ qs.length ≤ 2 ^ 25 ∧ ∀ q ∈ qs, q ∈ ps := by
  cases i <;> try exact .inl ⟨List.mem_singleton.1 h, rfl, rfl⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
  exact .inr ⟨_, _, rfl, rfl, List.length_take_le .., fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m)⟩

attribute [local irreducible] turns

theorem products_cut (l : List Instr) : products (l.flatMap turns) = products l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, products_append, products_turns, ih, products_cons]

theorem mem_cut {l : List Instr} {j} (no : ∀ ps, j ≠ .layer ps) : j ∈ l.flatMap turns ↔ j ∈ l := by
  refine ⟨fun m => ?_, fun m => List.mem_flatMap.2 ⟨j, m, ?_⟩⟩
  · obtain ⟨i, a, b⟩ := List.mem_flatMap.1 m
    rcases mem_turns b with ⟨rfl, -⟩ | ⟨_, _, -, e, -⟩
    · exact a
    · exact absurd e (no _)
  · unfold turns; split
    · exact absurd rfl (no _)
    · exact .head _

theorem made_cut {l : List Instr} {w} : Made (l.flatMap turns) w ↔ Made l w := by
  cases w <;> simp only [Defined, products_cut]
  · exact mem_cut nofun
  · exact exists_congr fun _ => mem_cut nofun

theorem split {α β} {f : α → List β} {body : List α} {before after i} (e : body.flatMap f = before ++ i :: after) :
    ∃ b j a x y, body = b ++ j :: a ∧ f j = x ++ i :: y ∧ before = b.flatMap f ++ x := by
  induction body generalizing before with
  | nil => simp at e
  | cons j l ih =>
    rw [List.flatMap_cons] at e
    rcases List.append_eq_append_iff.1 e with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · obtain ⟨b, k, a, x, y, e1, e2, e3⟩ := ih h2
      exact ⟨j :: b, k, a, x, y, by rw [e1]; rfl, e2, by rw [h1, e3, List.flatMap_cons, List.append_assoc]⟩
    · cases c with
      | nil =>
        obtain ⟨b, k, a, x, y, e1, e2, e3⟩ := ih (before := []) h2.symm
        refine ⟨j :: b, k, a, x, y, by rw [e1]; rfl, e2, ?_⟩
        rw [List.flatMap_cons, List.append_assoc, ← e3, h1]; simp
      | cons c cs =>
        cases (List.cons.inj h2).1
        exact ⟨[], j, l, before, cs, rfl, h1, rfl⟩

theorem arranges_cut {N : Netlist} {body} (h : Arranges N body) : Arranges N (body.flatMap turns) := by
  rw [arranges_iff] at h ⊢
  refine ⟨products_cut body ▸ h.1, fun before i after e => ?_⟩
  obtain ⟨b, j, a, x, y, e1, e2, rfl⟩ := split e
  have s := h.2 b j a e1
  rcases mem_turns (e2 ▸ List.mem_append_right _ (.head _) : i ∈ turns j) with ⟨rfl, one, none⟩ | ⟨ps, qs, rfl, rfl, -, sub⟩
  · obtain rfl : x = [] := by
      rw [one] at e2
      cases x with
      | nil => rfl
      | cons _ x => simpa using congrArg List.length e2
    rw [List.append_nil]
    cases i with
    | mask n F => exact ⟨s.1, fun m => s.2 ((mem_cut (by exact nofun)).1 m)⟩
    | layer ps => cases none; exact nofun
    | check => trivial
    | _ => cases s
  · refine fun q hq => ⟨fun k => List.mem_append_left _ ((mem_cut (by exact nofun)).2 ((s q (sub q hq)).1 k)), fun l hl =>
      reads_mono ((s q (sub q hq)).2 l hl) (fun w k d => defined_append.2 (.inl (made_cut.2 (k (made_cut.1 d))))) fun n k d => ?_⟩
    rw [products_append, products_cut]
    exact publishes_append.2 (.inl (k (products_cut body ▸ d)))

theorem strip : ∀ (l : List Instr) ps, withoutChecks (checkWhen full ps l) = withoutChecks l
  | [], _ => rfl
  | i :: l, ps => by
    have (a b : List Instr) : withoutChecks (a ++ b) = withoutChecks a ++ withoutChecks b := List.filter_append ..
    rw [checkWhen]
    split
    · exact (this [i] _).trans ((congrArg _ (strip l _)).trans (this [i] l).symm)
    · exact (this [i] _).trans ((congrArg _ (strip l _)).trans (this [i] l).symm)

theorem sound : (paced full).Sound :=
  checksAnywhere (fun N => (byRound N).flatMap turns) _ (fun _ => arranges_cut) fun _ => strip ..

theorem products_checkWhen : ∀ (l : List Instr) ps, products (checkWhen full ps l) = products l
  | [], _ => rfl
  | i :: l, ps => by
    rw [checkWhen]
    split <;> simp only [products_cons, products_checkWhen l, Instr.products, List.nil_append]

theorem products_paced (N) : products (paced full N) = products (byRound N) := (products_checkWhen ..).trans (products_cut _)

end Faest.Rep3.E2E.Paced
