import Refine.ChainBoard.Proof.SimBase

/-! # A leader's entries pass as a block -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical

theorem size_pos (e : Entry) : 0 < e.size := by cases e <;> simp only [Entry.size] <;> omega

theorem name_closed (s : Session) (c) (r : Dig) (x p : Bytes) :
    Session.name { s with closed := c } r x p = (s.name r x p).map fun u => { u with closed := c } := by
  unfold Session.name
  simp only
  split
  · cases s.rules.tableSize r x with
    | none => rfl
    | some z =>
      simp only [Option.bind_some]
      split <;> rfl
  · split <;> rfl

theorem apply_closed (s : Session) (c) (h : ℕ) (e : Entry) :
    Session.apply { s with closed := c } h e = (s.apply h e).map fun u => { u with closed := c } := by
  have ha : Session.Admits { s with closed := c } e = s.Admits e := by cases e <;> rfl
  unfold Session.apply
  rw [ha]
  split
  · cases e
    case root r x p =>
      simp only [Session.put, name_closed, Option.map_map]
      rfl
    all_goals rfl
  · rfl

theorem applyAll_closed {h : ℕ} {l : List Entry} {s u : Session} (c) (ha : applyAll h s l = some u) :
    applyAll h { s with closed := c } l = some { u with closed := c } := by
  induction l generalizing s with
  | nil => cases ha; rfl
  | cons e l ih =>
    obtain ⟨v, hv, hl⟩ := applyAll_cons.1 ha
    exact applyAll_cons.2 ⟨{ v with closed := c }, by rw [apply_closed, hv]; rfl, ih hl⟩

/-- What a leader holds while it fills a block. -/
def Filling (s : Session) (h room : ℕ) (pool : List Entry) (x : Session × List Entry × ℕ) : Prop :=
  applyAll h s x.2.1 = some x.1 ∧ x.2.1.length ≤ 1024 ∧ (∀ e ∈ x.2.1, e ∈ pool) ∧
    x.2.2 = (x.2.1.map Entry.size).sum ∧ (x.2.2 ≤ room ∨ x.2.1.length = 1)

theorem filling_take {s : Session} {h room : ℕ} {pool : List Entry} {x} (hx : Filling s h room pool x) {e : Entry}
    (he : e ∈ pool) : Filling s h room pool (Session.take h room x e) := by
  obtain ⟨u, l, used⟩ := x
  obtain ⟨a, b, c, d, f⟩ := hx
  simp only at a b c d f
  unfold Session.take
  split
  · rename_i hc
    simp only at hc ⊢
    cases hv : u.apply h e with
    | none => exact ⟨a, b, c, d, f⟩
    | some v =>
      refine ⟨applyAll_snoc.2 ⟨u, a, hv⟩, by simp; omega, ?_, by simp [d], ?_⟩
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact c y hy
        · rwa [List.mem_singleton.1 hy]
      · rcases hc.2 with h0 | h0
        · right
          cases l with
          | nil => rfl
          | cons y l =>
            have := size_pos y
            simp only [List.map_cons, List.sum_cons] at d
            omega
        · exact .inl h0
  · exact ⟨a, b, c, d, f⟩

theorem filling_fold {s : Session} {h room : ℕ} {pool : List Entry} (l : List Entry) (hl : ∀ e ∈ l, e ∈ pool) {x}
    (hx : Filling s h room pool x) : Filling s h room pool (l.foldl (Session.take h room) x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons e l ih =>
    exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (filling_take hx (hl e List.mem_cons_self))

theorem head_stays {h room : ℕ} (l : List Entry) {x : Session × List Entry × ℕ} {a : Entry} (hx : x.2.1.head? = some a) :
    (l.foldl (Session.take h room) x).2.1.head? = some a := by
  induction l generalizing x with
  | nil => exact hx
  | cons e l ih =>
    refine ih ?_
    unfold Session.take
    split
    · cases x.1.apply h e with
      | none => exact hx
      | some v => simp [List.head?_append, hx]
    · exact hx

/-- From an empty block, a leader takes nothing if no entry counts, and else begins with an entry of the list. -/
theorem first_taken (s : Session) (h room : ℕ) (l : List Entry) :
    (l.foldl (Session.take h room) (s, [], 0) = (s, [], 0) ∧ ∀ e ∈ l, s.apply h e = none) ∨
      ∃ a ∈ l, (l.foldl (Session.take h room) (s, [], 0)).2.1.head? = some a := by
  induction l with
  | nil => exact .inl ⟨rfl, nofun⟩
  | cons e l ih =>
    rw [List.foldl_cons]
    cases hv : s.apply h e with
    | none =>
      rw [show Session.take h room (s, [], 0) e = (s, [], 0) by simp [Session.take, hv]]
      exact ih.imp (fun x => ⟨x.1, List.forall_mem_cons.2 ⟨hv, x.2⟩⟩) fun ⟨a, h1, h2⟩ => ⟨a, List.mem_cons_of_mem _ h1, h2⟩
    | some v => exact .inr ⟨e, List.mem_cons_self, head_stays l (by simp [Session.take, hv])⟩

theorem builds : Builds := by
  intro s w h pool room
  obtain ⟨a, b, c, d, f⟩ := filling_fold (s := s) (h := h) (room := room) (pool := pool)
    (pool.filter (·.place.isNone) ++ pool.filter (·.place.isSome))
    (fun e he => (List.mem_append.1 he).elim List.mem_of_mem_filter List.mem_of_mem_filter)
    (x := (s, [], 0)) ⟨rfl, by simp, by simp, rfl, .inl (Nat.zero_le _)⟩
  refine ⟨?_, b, c, ?_, fun e he ha => ?_⟩
  · rw [Option.isSome_iff_exists]
    exact ⟨_, block_some.2 ⟨_, applyAll_closed none a, rfl⟩⟩
  · rwa [d] at f
  · unfold Session.fill
    rw [List.foldl_append]
    rcases first_taken s h room (pool.filter (·.place.isNone)) with ⟨h1, h2⟩ | ⟨x, h1, h2⟩
    · have hp : e.place.isSome := by
        by_contra hn
        rw [h2 e (List.mem_filter.2 ⟨he, by simpa using hn⟩)] at ha
        cases ha
      rw [h1]
      rcases first_taken s h room (pool.filter (·.place.isSome)) with ⟨-, h4⟩ | ⟨x, -, h4⟩
      · rw [h4 e (List.mem_filter.2 ⟨he, hp⟩)] at ha
        cases ha
      · exact ⟨x, h4, fun hn => by simp [hn] at hp⟩
    · exact ⟨x, head_stays _ h2, fun _ => by simpa using (List.mem_filter.1 h1).2⟩

end Refine.ChainBoard.Proof
