import LargeTables.Proof.Join.Sim.Defs

/-! # Steps of the book that moves make -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical Over
open LargeTables.Wire (still)
open MoulinTables (Name Item)
variable {p : Profile} (C : Finset p.Party) (Q : ℕ)

/-- The calls that a move makes. -/
def Late : Call p → Prop
  | .plus .. | .list .. | .number .. | .release .. | .take .. | .close .. | .spend .. | .restart _ => True
  | _ => False
def tw (made : Set Item) (keyed : Prop) (B : Book p) : Book p := { B with made, keyed }
theorem step_some {B : Book p} {k} (h : B.key = some k) (x : Call p) : Book.step C Q x B = B.act C Q k x := by simp only [Book.step, h]
theorem step_none {B : Book p} (h : B.key = none) {x : Call p} (hx : x ≠ .key) : Book.step C Q x B = pure (x.refuse, B) := by
  cases x <;> first | exact (hx rfl).elim | simp only [Book.step, h]
theorem still_none {B : Book p} (h : B.key = none) {x : Call p} (hx : x ≠ .key) : still C Q B x = B := by
  rw [still, step_none C Q h hx]; rfl
theorem still_pure {B B' : Book p} {x : Call p} {a} (h : Book.step C Q x B = pure (a, B')) : still C Q B x = B' := by rw [still, h]; rfl

variable (made : Set Item) (keyed : Prop)
section
variable (B : Book p)
theorem tw_mark : (tw made keyed B).mark = B.mark := (rfl)
theorem tw_took : (tw made keyed B).took = B.took := (rfl)
theorem tw_lists : (tw made keyed B).lists = B.lists := (rfl)
theorem tw_records : (tw made keyed B).records = B.records := (rfl)
theorem tw_committed : (tw made keyed B).committed = B.committed := (rfl)
theorem tw_setMarks (j f) : (tw made keyed B).setMarks j f = tw made keyed (B.setMarks j f) := (rfl)
theorem tw_send (j n o) : (tw made keyed B).send j n o = tw made keyed (B.send j n o) := (rfl)
theorem tw_note (n r) : (tw made keyed B).note n r = tw made keyed (B.note n r) := (rfl)
theorem tw_leave (j n f) : (tw made keyed B).leave j n f = tw made keyed (B.leave j n f) := (rfl)
theorem tw_free (j n i) : (tw made keyed B).free j n i = tw made keyed (B.free j n i) := (rfl)
theorem tw_next (j n D c) : (tw made keyed B).next j n D c = B.next j n D c := (rfl)
theorem tw_agreed (v) : (tw made keyed B).Agreed C v = B.Agreed C v := (rfl)
end
theorem act_tw (B : Book p) (k : Public) {x : Call p} (hx : Late x) :
    (tw made keyed B).act C Q k x = (fun r => (r.1, tw made keyed r.2)) <$> B.act C Q k x := by
  cases x with
  | plus κ l i => simp only [Book.act, Functor.map_map]
  | list j l =>
    simp only [Book.act, tw_mark, tw_took, tw_setMarks, tw_send, tw_agreed, tw_note]
    split_ifs
    · rw [Functor.map_map]; rfl
    · rfl
    · rfl
  | number j n toss =>
    simp only [Book.act, tw_lists, tw_leave, tw_send, tw_records, tw_agreed, tw_note]
    rcases B.lists j n with _ | o
    · rfl
    · simp only [Option.elim]
      split_ifs
      · rw [map_bind]; congr 1; funext picks
        split_ifs
        · rfl
        · rcases (B.send j n _).records n with _ | r
          · rfl
          · simp only []
            rw [map_bind]; rfl
        · rcases (B.send j n _).records n with _ | r <;> rfl
      · rfl
  | release j n D c =>
    simp only [Book.act, map_pure, tw_next, tw_send, tw_records, tw_agreed, tw_note]
    rcases B.next j n D c with _ | o
    · rfl
    · simp only [Option.elim]
      rcases (B.send j n o).records n with _ | r
      · split_ifs <;> rfl
      · simp only []
        split_ifs <;> rfl
  | take j a w =>
    simp only [Book.act, map_pure, tw_mark, tw_committed]
    split_ifs <;> rfl
  | close j n => rfl
  | spend j y =>
    simp only [Book.act, map_pure, tw_mark]
    rcases B.mark j y with _ | _ | _ | _ | _ <;> rfl
  | restart j => rfl
  | _ => exact hx.elim
theorem step_tw {B : Book p} (hk : B.key ≠ none) {x : Call p} (hx : Late x) :
    Book.step C Q x (tw made keyed B) = (fun r => (r.1, tw made keyed r.2)) <$> Book.step C Q x B := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  rw [step_some C Q e, step_some C Q (B := tw made keyed B) e, act_tw C Q made keyed B k hx]
theorem still_tw {B : Book p} (hk : B.key ≠ none) {x : Call p} (hx : Late x) : still C Q (tw made keyed B) x = tw made keyed (still C Q B x) := by
  rw [still, still, step_tw C Q made keyed hk hx]
  rcases Book.step C Q x B with _ | _ | _ <;> rfl

theorem fold_hold' (L : List Item) : ∀ (B : Book p), B.key ≠ none → ∀ {j : p.Party}, j ∉ C → (∀ y ∈ L, y ∈ B.made ∧ (B.mark j y = none ∨ B.mark j y = some (fresh y))) →
    L.foldl (fun B y => still C Q B (.hold j y)) B = { B with mark := update B.mark j fun y => if y ∈ L then some (fresh y) else B.mark j y } := by
  induction L with
  | nil => intro B _ j _ _; simp
  | cons y L ih =>
    intro B hk j hj hm
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
    have one : still C Q B (.hold j y) = { B with mark := update B.mark j (update (B.mark j) y (some (fresh y))) } := by
      refine still_pure C Q (a := ()) ?_
      rw [step_some C Q e]; simp only [Book.act]
      rcases (hm y List.mem_cons_self).2 with h | h
      · rw [if_pos ⟨hj, (hm y List.mem_cons_self).1, h⟩]; cases y <;> rfl
      · rw [if_neg (by simp [h]), ← h, update_eq_self, update_eq_self]
    rw [List.foldl_cons, one, ih { B with mark := update B.mark j (update (B.mark j) y (some (fresh y))) } hk hj
      fun z hz => ⟨(hm z (List.mem_cons_of_mem _ hz)).1, ?_⟩]
    · simp only [update_idem, update_self]
      congr 2; funext z
      by_cases hz : z = y
      · subst hz; simp
      · simp [hz]
    · simp only [update_self]
      by_cases hz' : z = y
      · subst hz'; simp
      · rw [update_of_ne hz']; exact (hm z (List.mem_cons_of_mem _ hz)).2

end LargeTables.Run.Sim
