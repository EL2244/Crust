import Glaze.Lasting.Copies.Coins.Statement
import Glaze.Lasting.Copies.Proof.Basic

/-! # Each delivered part is a call of an entry that has shown -/

namespace Glaze.Lasting.Copies.Coins

theorem frees_mem (σ : Shape) (h : Hist) : ∀ (ys : List (ℕ × Hist)) (i : ℕ) (y : ℕ × Hist), Ask.step y ∈ frees σ h ys i → y ∈ ys
  | [], _, _ => by simp [frees]
  | z :: ys, i, y => by
    unfold frees
    split
    · intro m
      rcases List.mem_cons.1 m with e | m
      · cases e; simp
      · exact List.mem_cons_of_mem _ (frees_mem σ h ys _ y m)
    · simp

theorem callsOf_task (c : ℕ) (t : Task) (r : ℕ) : ∀ (xs : List (List ℕ)), ∀ y ∈ callsOf c t r xs, y.2.task = t
  | [], y, m => by simp [callsOf] at m; simp [m]
  | x :: xs, y, m => by
    simp only [callsOf, List.mem_append, List.mem_map] at m
    rcases m with m | ⟨_, _, rfl⟩
    · exact callsOf_task c t r xs y m
    · rfl

theorem set_seen {l : List (Proc Unit)} {seen : Hist → Prop} (hp : ∀ p ∈ l, seen p.h) {i : ℕ} {q : Proc Unit} (hq : seen q.h) :
    ∀ p ∈ l.set i q, seen p.h := fun p m => (List.mem_or_eq_of_mem_set m).elim (hp p) fun e => e ▸ hq

theorem advance_seen (σ : Shape) (κ : Local Unit Unit) (s : State Unit Unit) (i : ℕ) (p : Proc Unit) (seen : Hist → Prop)
    (hp : ∀ p ∈ s.procs, seen p.h) (h : seen p.h) : ∀ q ∈ (advance σ rules κ s i p).1.procs, seen q.h := by
  unfold advance
  dsimp only
  repeat' split
  all_goals first | exact hp | exact set_seen hp h

theorem procs_seen (σ : Shape) (κ : Local Unit Unit) (s : State Unit Unit) (m : Move) (seen : Hist → Prop)
    (he : ∀ h ∈ s.log.entries, seen h) (hp : ∀ p ∈ s.procs, seen p.h) :
    ∀ p ∈ (move σ rules κ s m).1.procs, p.h ∈ (move σ rules κ s m).1.log.entries ∨ seen p.h := by
  cases m with
  | start t r =>
    unfold move
    dsimp only
    repeat' split
    all_goals intro p m
    all_goals first
      | exact .inr (hp p m)
      | (rcases List.mem_append.1 m with m | m
         · exact .inr (hp p m)
         · simp at m; subst m; simp)
  | take i x =>
    simp only [move]
    split
    · rename_i p e
      have pm := List.mem_of_getElem? e
      split
      · split
        · exact set_seen (seen := fun h => h ∈ _ ∨ seen h) (fun q m => .inr (hp q m)) (.inl (by simp))
        · exact fun q m => .inr (set_seen (q := { p with phase := .ended }) hp (hp p pm) q m)
      · exact fun q m => .inr (hp q m)
    · exact fun q m => .inr (hp q m)
  | step i =>
    simp only [move]
    cases e : s.procs[i]? with
    | none => exact fun q m => .inr (hp q m)
    | some p => exact fun q m => .inr (advance_seen σ κ s i p seen hp (hp p (List.mem_of_getElem? e)) q m)
  | copy i =>
    intro q m
    simp only [move, List.mem_append, Option.mem_toList] at m
    exact .inr (m.elim (hp q) fun e => hp q (List.mem_of_getElem? e))
  | resume h =>
    unfold move
    dsimp only
    repeat' split
    · rename_i c
      intro q m
      rcases List.mem_append.1 m with m | m
      · exact .inr (hp q m)
      · simp at m; subst m; simp [rules] at c; exact .inr (he _ c.1.2)
    all_goals exact fun q m => .inr (hp q m)
  | close c => exact fun q m => .inr (hp q m)
  | drop => exact fun q m => .inr (hp q m)

theorem asks_seen (σ : Shape) (κ : Local Unit Unit) (s : State Unit Unit) (shown : ℕ → List Shown) (m : Move) (seen : Hist → Prop)
    (hp : ∀ p ∈ s.procs, seen p.h) (y : ℕ × Hist) (hy : Ask.step y ∈ asks σ rules s shown m) :
    ∃ h, (h ∈ (move σ rules κ s m).1.log.entries ∨ seen h) ∧ y ∈ h.calls := by
  cases m with
  | start t r =>
    simp only [asks] at hy
    split at hy
    · rename_i c
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at c
      simp at hy
      subst hy
      exact ⟨⟨s.log.count + 1, t, r, []⟩, .inl (by simp [move, c.1, c.2]), by simp [Hist.calls, callsOf]⟩
    · simp at hy
  | take i x =>
    simp only [asks] at hy
    cases e : s.procs[i]? with
    | none => simp [e] at hy
    | some p =>
      simp only [e, Option.elim] at hy
      split at hy
      · rename_i c
        simp only [Bool.and_eq_true] at c
        exact ⟨{ p.h with requests := x :: p.h.requests }, .inl (by simp only [move, e, c.1, c.2]; simp),
          List.mem_of_mem_drop (frees_mem _ _ _ _ _ hy)⟩
      · simp at hy
  | step i =>
    simp only [asks] at hy
    cases e : s.procs[i]? with
    | none => simp [e] at hy
    | some p =>
      simp only [e, Option.elim] at hy
      refine ⟨p.h, .inr (hp p (List.mem_of_getElem? e)), ?_⟩
      split at hy
      · rename_i z zs d
        have sub : ∀ w ∈ z :: zs, w ∈ p.h.calls := fun w m => List.mem_of_mem_drop (d ▸ m)
        split at hy
        · rcases List.mem_append.1 hy with m | m
          · split at m <;> simp at m
          · rcases List.mem_cons.1 m with m | m
            · cases m; exact sub _ (by simp)
            · exact sub _ (List.mem_cons_of_mem _ (frees_mem _ _ _ _ _ m))
        · simp at hy
      · simp at hy
  | copy i => simp [asks] at hy
  | resume h => simp [asks] at hy
  | close c => simp [asks] at hy
  | drop => simp [asks] at hy

theorem delivered_seen {P Mem File Coins : Type} [DecidableEq P] (G : Parties P Mem File Coins) (coins : P → Hist → ℕ → Coins) (t : ℕ) :
    let r := G.reduced rules coins t
    let seen := fun i h => ∃ v : View, (i, v) ∈ r.2 ∧ h ∈ v.1.log.entries
    (∀ i, (∀ h ∈ (r.1 i).1.log.entries, seen i h) ∧ ∀ p ∈ (r.1 i).1.procs, seen i p.h) ∧
    ∀ i y, (i, Ask.step y) ∈ G.delivered rules coins t → ∃ h, seen i h ∧ y ∈ h.calls := by
  induction t with
  | zero => simp [Parties.reduced, plays, State.first, Parties.delivered]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have er : G.reduced rules coins (t + 1) =
        (let r := G.reduced rules coins t; let a := G.A r.2
         let y := ideal (G.σ a.1) rules (G.κ a.1) (coins a.1) (r.1 a.1) a.2
         (Function.update r.1 a.1 y.1, (a.1, y.2) :: r.2)) := rfl
    simp only [er, Parties.delivered]
    generalize G.reduced rules coins t = r at h1 h2 ⊢
    refine ⟨fun i => ?_, fun i y m => ?_⟩
    · by_cases e : i = (G.A r.2).1
      · subst e
        rw [Function.update_self]
        refine ⟨fun h m => ⟨_, List.mem_cons_self .., m⟩, fun p m => ?_⟩
        rcases procs_seen _ _ _ _ (fun h => ∃ v : View, ((G.A r.2).1, v) ∈ r.2 ∧ h ∈ v.1.log.entries) (h1 _).1 (h1 _).2 p m with m | ⟨v, a, b⟩
        · exact ⟨_, List.mem_cons_self .., m⟩
        · exact ⟨v, List.mem_cons_of_mem _ a, b⟩
      · rw [Function.update_of_ne e]
        exact ⟨fun h m => let ⟨v, a, b⟩ := (h1 i).1 h m; ⟨v, List.mem_cons_of_mem _ a, b⟩,
          fun p m => let ⟨v, a, b⟩ := (h1 i).2 p m; ⟨v, List.mem_cons_of_mem _ a, b⟩⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 m
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        obtain ⟨h, a | ⟨v, a, b⟩, c⟩ := asks_seen _ (repeats ((asks (G.σ (G.A r.2).1) rules (r.1 (G.A r.2).1).1 (r.1 (G.A r.2).1).2.shown (G.A r.2).2).foldl
          (Plain.move (G.σ (G.A r.2).1) (G.κ (G.A r.2).1) (coins (G.A r.2).1)) (r.1 (G.A r.2).1).2).shown) _ _ _
          (fun h => ∃ v : View, ((G.A r.2).1, v) ∈ r.2 ∧ h ∈ v.1.log.entries) (h1 (G.A r.2).1).2 y hx
        · exact ⟨h, ⟨_, List.mem_cons_self .., a⟩, c⟩
        · exact ⟨h, ⟨v, List.mem_cons_of_mem _ a, b⟩, c⟩
      · obtain ⟨h, ⟨v, a, b⟩, c⟩ := h2 i y m
        exact ⟨h, ⟨v, List.mem_cons_of_mem _ a, b⟩, c⟩

end Glaze.Lasting.Copies.Coins
