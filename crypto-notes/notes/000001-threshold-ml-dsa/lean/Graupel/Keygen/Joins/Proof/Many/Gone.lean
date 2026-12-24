import Graupel.Keygen.Joins.Proof.Many.Names
/-! # What a move does to the histories, the record and the rounds of a session -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Many
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Many
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {n : Λ.Name}

theorem Only.all {Q β : Type} {R : Q → Type} {ok : Q → Prop} {P : β → Prop} {p : Prog Q R β} (h : Only ok P p) : Only (fun _ => True) P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (h.2 r)⟩
/-- The party took the reply to round 23, and it cannot begin again. -/
def Gone (s : Seat Λ) : Prop := (∃ p, .inr p ∈ s.hist.2) ∧ s.round ≠ 22
theorem step_gone (s : Seat Λ) (o : Order Λ) : Only (fun _ => True) (fun y => (Gone s → Gone y.2.2) ∧
    (s.round = 28 → y.2.2.round = 29 → Gone y.2.2) ∧ (y.2.2.round = 32 → s.round = 32 ∨ y.2.1.isSome)) (s.step T N loads o) := by
  have same : (Gone s → Gone s) ∧ (s.round = 28 → s.round = 29 → Gone s) ∧ (s.round = 32 → s.round = 32 ∨ (none : Option Secrets).isSome) :=
    ⟨id, fun a b => by omega, .inl⟩
  have stop : (Gone s → Gone { s with round := 0 }) ∧ (s.round = 28 → (0 : ℕ) = 29 → Gone { s with round := 0 }) ∧
      ((0 : ℕ) = 32 → s.round = 32 ∨ (none : Option Secrets).isSome) := ⟨fun g => ⟨g.1, nofun⟩, nofun, nofun⟩
  cases o with
  | begin m past names keys =>
    unfold Seat.step; dsimp only
    refine Only.ite (fun _ => same) fun e => (asks_all _).bind fun _ => Only.ite (fun _ => (asks_all _).bind fun _ => ?_) fun _ => ?_
    all_goals
      refine Only.map (Only.all (serves_speak rfl 23)) fun y u => ⟨fun g => (e g.2).elim, fun a => ?_, fun a => ?_⟩
      · exact (e (by omega)).elim
      · exact absurd (u.1.symm.trans a) (by decide)
  | reply p sealed tags =>
    rcases step_reply s p sealed tags with u | ⟨next, r, u⟩ <;> rw [u]
    · exact same
    have l := (take_round r).1
    refine (asks_all _).bind fun ok => Only.ite (fun _ => stop) fun _ => (asks_all _).bind fun y =>
      (asks_all _).bind fun v => Only.ite (fun _ => stop) fun _ => Only.ite (fun _ => ?_) fun e => ?_
    · have g : Gone { Seat.after { s with points := y } (p.cut N) sealed v with round := 32 } := ⟨⟨_, List.mem_cons_self⟩, nofun⟩
      exact Only.map (asks_all _) fun _ _ => ⟨fun _ => g, fun _ _ => g, fun _ => .inr rfl⟩
    · refine Only.map (Only.all (serves_speak (s := Seat.after { s with points := y } (p.cut N) sealed v) rfl (s.round + 1))) fun z u => ?_
      have g : Gone z.2 := ⟨⟨p.cut N, by rw [u.2.1]; exact List.mem_cons_self⟩, by rw [u.1]; omega⟩
      exact ⟨fun _ => g, fun _ _ => g, fun a => absurd (u.1.symm.trans a) (by omega)⟩
/-- What holds of a session and of the values handed on after a move from y. -/
structure Moved (y : Sitting Λ) (r : Sitting Λ × Option (Stored Λ.Hist)) : Prop where
  stores : r.2.isSome → Done r.1
  stays : Done y → Done r.1
  only : Done r.1 → Done y ∨ r.2.isSome
  gone : ∀ i, Gone (y.1.1 i) → Gone (r.1.1.1 i)
  formed : ∀ i, r.1.1.2 i ≠ none → y.1.2 i ≠ none ∨ Gone (r.1.1.1 i)
  record : ∀ s ∈ r.2, s.formed = y.1.2
theorem visit_moved (x : Call Λ F) (y : Sitting Λ) (f : x.Fits n) :
    Only (fun _ => True) (fun r => Moved y r.2) (visit T N C loads x y) := by
  obtain ⟨⟨s, l⟩, w⟩ := y
  have same (w') : Moved ((s, l), w) (((s, l), w'), none) := ⟨nofun, id, .inl, fun _ => id, fun _ => .inl, nofun⟩
  refine Only.map (Only.serve (ok := fun _ => True) (P := fun r : _ × ((Party → Seat Λ) × Formed) × Option (Stored Λ.Hist) =>
    ∀ w', Moved ((s, l), w) ((r.2.1, w'), r.2.2)) ?_ (fun _ _ _ => asks_all _) w) fun _ u => u _
  rcases x with x | z | x | ⟨i, o⟩
  · exact f.elim
  · exact ⟨trivial, fun _ => same⟩
  · exact ⟨trivial, fun _ => same⟩
  refine Only.ite (fun _ => same) fun _ => (Only.and (step_round (s i) o) (step_gone (s i) o)).map fun y ⟨⟨a, b⟩, c, d, e⟩ w' =>
    ⟨fun h => ⟨i, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩, fun ⟨j, h⟩ => ?_, fun j h => ?_, fun j h => ?_, fun z h => ?_⟩
  · simpa using a (by simpa using h)
  · rcases eq_or_ne j i with rfl | u
    · simpa using b h
    · simpa [u] using h
  · rcases eq_or_ne j i with rfl | u
    · exact (e (by simpa using h)).imp (⟨j, ·⟩) fun u => by simpa using u
    · exact .inl ⟨j, by simpa [u] using h⟩
  · rcases eq_or_ne j i with rfl | u
    · simpa using c h
    · simpa [u] using h
  · dsimp only at h ⊢
    split_ifs at h with q
    swap; · exact .inl h
    rcases eq_or_ne j i with rfl | u
    · exact .inr (by simpa using d q.1 q.2)
    · exact .inl (by simpa [u] using h)
  · obtain ⟨p, -, rfl⟩ := Option.mem_map.1 h; rfl
end Graupel.Keygen.Links.Joins.Many
