import LargeTables.Proof.Wire.Plan

/-! # What the record keeps: a party sends the body of a position once, and a position that has passed has its keys open -/
noncomputable section
namespace LargeTables.Wire.Rare
open Common Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (C : Finset p.Party)

structure Kept (B : Rec R) (U : Set (KeyAt p)) : Prop where
  last : ∀ j n u, B.last j n = some u → j ∈ u.list.signers ∧ #u.list.signers = p.T
  number : ∀ j v, j ∈ B.who (.number v) → #v.list.signers = p.T
  release : ∀ j v, j ∈ B.who (.release v) → j ∈ v.list.signers \ C ∧ ∃ u, B.last j v.list.coin = some u ∧ v.sent ≤ u.sent
  once : ∀ j v v' i, j ∈ B.who (.release v) → j ∈ B.who (.release v') → v.list.coin = v'.list.coin → Released v i → Released v' i → v = v'
  passed : ∀ l i, (l, i) ∈ B.passed → ∃ v : View p, v.list = l ∧ Released v i ∧ ∀ j ∈ l.signers \ C, j ∈ B.who (.release v) ∧ (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U
  locks : ∀ (v : View p) i j, (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U → (v.list, i) ∈ B.passed
variable {C} {B : Rec R} {U U' : Set (KeyAt p)}
theorem Kept.start : Kept C ({} : Rec R) ∅ := ⟨nofun, fun _ _ h => absurd h (notMem_empty _), fun _ _ h => absurd h (notMem_empty _),
  fun _ _ _ _ h => absurd h (notMem_empty _), fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩
theorem Kept.cleared (h : Kept C B U) (X : Set (p.Party × View p)) : Kept C { B with cleared := X } U := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
/-- The key of a showing on a position that has passed is open. -/
theorem Kept.shown (h : Kept C B U) {j v} {i : ℕ} (a : j ∈ B.who (.release v)) (r : Released v i) (ok : (v.list, i) ∈ B.passed) :
    (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U := by
  obtain ⟨w, e, r', hw⟩ := h.passed _ _ ok
  obtain ⟨m, k⟩ := hw j (h.release j v a).1
  rwa [h.once j v w i a m (by rw [e]) r r']
theorem before_sent {v : View p} (h : v.counts ≠ []) : (before v).sent = v.counts.dropLast.sum ∧ (before v).list = v.list := by
  unfold before; split_ifs with c
  · obtain ⟨a, e⟩ : ∃ a, v.counts = [a] := List.length_eq_one_iff.1 (le_antisymm c (List.length_pos_iff.2 h))
    rw [e]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem dropLast_le (l : List ℕ) : l.dropLast.sum ≤ l.sum := by
  rw [List.dropLast_eq_take]
  conv_rhs => rw [← List.take_append_drop (l.length - 1) l, List.sum_append]
  exact Nat.le_add_right _ _

theorem mem_who {j j' : p.Party} {l l' : Label p} {J : Job R} {chals : List Chal} :
    j' ∈ (B.sent C j l J chals).who l' ↔ j' ∈ B.who l' ∨ (l' = l ∧ j' = j) := by
  have : (B.sent C j l J chals).who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
  rw [this]
  by_cases e : l' = l
  · subst e; simp [or_comm]
  · simp [e]
theorem last_sent {j j' : p.Party} {n} {u : View p} (w : p.Party → MoulinTables.Name → Option (View p)) (v : View p) :
    update w j (update (w j) v.list.coin (some v)) j' n = some u ↔ if j' = j ∧ n = v.list.coin then u = v else w j' n = some u := by
  by_cases a : j' = j
  · subst a
    by_cases b : n = v.list.coin
    · subst b; simp [eq_comm]
    · simp [b]
  · simp [a]

theorem Kept.sent (h : Kept C B U) {j l J chals} (a : B.Allows C (.send j l J chals)) : Kept C (B.sent C j l J chals) (U ∪ shownKeys C B j J chals l) := by
  have keep (w : View p) (i : ℕ) (j' : p.Party) (x : j' ∈ B.who (.release w) ∧ (⟨.lock, w, i, j'⟩ : KeyAt p) ∈ U) :
      j' ∈ (B.sent C j l J chals).who (.release w) ∧ (⟨.lock, w, i, j'⟩ : KeyAt p) ∈ U ∪ shownKeys C B j J chals l := ⟨mem_who.2 (.inl x.1), .inl x.2⟩
  have old (x : ∀ w, l ≠ .release w) {j' w} (m : j' ∈ (B.sent C j l J chals).who (.release w)) : j' ∈ B.who (.release w) :=
    (mem_who.1 m).resolve_right fun y => x w y.1.symm
  have lk (w : View p) (i : ℕ) (j' : p.Party) (m : (⟨.lock, w, i, j'⟩ : KeyAt p) ∈ U ∪ shownKeys C B j J chals l) :
      (w.list, i) ∈ (B.sent C j l J chals).passed := by
    rcases m with m | m
    · have := h.locks w i j' m
      cases l <;> first | exact this | exact .inl this
    cases l with
    | number v => obtain ⟨-, -, _, -, e⟩ := m; cases e
    | release v =>
      obtain ⟨i', s, _, -, e⟩ := m
      by_cases ps : J.Passes v i'
      · rw [if_pos ps] at e; cases e; exact .inr ⟨i, s, ps, rfl⟩
      · rw [if_neg ps] at e; cases e
    | _ => exact m.elim
  cases l with
  | commit b =>
    refine ⟨h.last, fun j' v m => h.number j' v ((mem_who.1 m).resolve_right (by simp)), fun j' v m => h.release j' v (old (by simp) m),
      fun j' v v' i m m' => h.once j' v v' i (old (by simp) m) (old (by simp) m'), fun l i x => ?_, lk⟩
    obtain ⟨w, e, r, hw⟩ := h.passed l i x
    exact ⟨w, e, r, fun j' m => keep w i j' (hw j' m)⟩
  | list l =>
    obtain ⟨-, -, -, a₁, a₂, -, -, -, a₃, -⟩ := a
    refine ⟨fun j' n u x => ?_, fun j' v m => h.number j' v ((mem_who.1 m).resolve_right (by simp)), fun j' v m => ?_,
      fun j' v v' i m m' => h.once j' v v' i (old (by simp) m) (old (by simp) m'), fun l i x => ?_, lk⟩
    · have := (last_sent B.last { list := l }).1 x
      split_ifs at this with c
      · rw [this, c.1]; exact ⟨a₁, a₂⟩
      · exact h.last _ _ _ this
    · obtain ⟨s, u, e, le⟩ := h.release j' v (old (by simp) m)
      refine ⟨s, u, (last_sent B.last { list := l }).2 ?_, le⟩
      rw [if_neg]; exact e
      rintro ⟨rfl, c⟩; rw [show v.list.coin = l.coin from c, a₃] at e; cases e
    · obtain ⟨w, e, r, hw⟩ := h.passed l i x
      exact ⟨w, e, r, fun j' m => keep w i j' (hw j' m)⟩
  | number v =>
    obtain ⟨-, -, -, -, a₁, a₂, -⟩ := a
    have hl := h.last _ _ _ a₂
    refine ⟨fun j' n u x => ?_, fun j' w m => ?_, fun j' w m => ?_,
      fun j' v v' i m m' => h.once j' v v' i (old (by simp) m) (old (by simp) m'), fun l i x => ?_, lk⟩
    · have := (last_sent B.last v).1 x
      split_ifs at this with c
      · rw [this, c.1]; exact hl
      · exact h.last _ _ _ this
    · rcases mem_who.1 m with x | ⟨x, -⟩
      · exact h.number j' w x
      · cases x; exact hl.2
    · obtain ⟨s, u, e, le⟩ := h.release j' w (old (by simp) m)
      by_cases c : j' = j ∧ w.list.coin = v.list.coin
      · refine ⟨s, v, (last_sent B.last v).2 (by rw [if_pos c]), ?_⟩
        rw [c.1, c.2, a₂] at e; cases e; exact le.trans (Nat.zero_le _)
      · exact ⟨s, u, (last_sent B.last v).2 (by rw [if_neg c]; exact e), le⟩
    · obtain ⟨w, e, r, hw⟩ := h.passed l i x
      exact ⟨w, e, r, fun j' m => keep w i j' (hw j' m)⟩
  | release v =>
    obtain ⟨hC, hn, -, -, a₁, -, -, -, a₂, -⟩ := a
    have hb := before_sent a₁
    have hl := h.last _ _ _ a₂
    rw [hb.2] at hl
    have early {w} (x : j ∈ B.who (.release w)) (c : w.list.coin = v.list.coin) : w.sent ≤ v.counts.dropLast.sum := by
      obtain ⟨-, u, e, le⟩ := h.release j w x
      rw [c, a₂] at e; cases e; exact hb.1 ▸ le
    refine ⟨fun j' n u x => ?_, fun j' w m => h.number j' w ((mem_who.1 m).resolve_right (by simp)), fun j' w m => ?_,
      fun j' w w' i m m' c r r' => ?_, fun l i x => ?_, lk⟩
    · have := (last_sent B.last v).1 x
      split_ifs at this with c
      · rw [this, c.1]; exact hl
      · exact h.last _ _ _ this
    · rcases mem_who.1 m with x | ⟨x, y⟩
      · obtain ⟨s, u, e, le⟩ := h.release j' w x
        by_cases c : j' = j ∧ w.list.coin = v.list.coin
        · exact ⟨s, v, (last_sent B.last v).2 (by rw [if_pos c]), (early (c.1 ▸ x) c.2).trans (dropLast_le _)⟩
        · exact ⟨s, u, (last_sent B.last v).2 (by rw [if_neg c]; exact e), le⟩
      · cases x; subst y
        exact ⟨mem_sdiff.2 ⟨hl.1, hC⟩, v, (last_sent B.last v).2 (by rw [if_pos ⟨rfl, rfl⟩]), le_rfl⟩
    · rcases mem_who.1 m with x | ⟨x, y⟩ <;> rcases mem_who.1 m' with x' | ⟨x', y'⟩
      · exact h.once j' w w' i x x' c r r'
      · cases x'; subst y'; exact absurd (r.2.trans_le ((early x c).trans r'.1)) (lt_irrefl _)
      · cases x; subst y; exact absurd (r'.2.trans_le ((early x' c.symm).trans r.1)) (lt_irrefl _)
      · cases x; cases x'; rfl
    · rcases x with x | ⟨i', s, ps, e⟩
      · obtain ⟨w, e, r, hw⟩ := h.passed l i x
        exact ⟨w, e, r, fun j' m => keep w i j' (hw j' m)⟩
      · cases e
        refine ⟨v, rfl, s.1, fun j' m => ⟨mem_who.2 ?_, .inr ⟨i, s, j', m, by rw [if_pos ps]⟩⟩⟩
        by_cases c : j' = j
        · exact .inr ⟨rfl, c⟩
        · exact .inl (s.2.1 (mem_erase.2 ⟨c, m⟩))

end LargeTables.Wire.Rare
