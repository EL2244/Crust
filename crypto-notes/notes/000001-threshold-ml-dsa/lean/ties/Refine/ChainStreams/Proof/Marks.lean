import Refine.ChainStreams.Proof.Reader
/-! # The number of marks -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

theorem Lane.note_marks {l : Lane} (h : Rises l.stale) (now : ℕ) (n : Name) (total len : ℕ) :
    (l.note now n total len).1.stale.length ≤ l.stale.length := by
  unfold Lane.note
  split
  · exact le_rfl
  rename_i bytes words first e
  dsimp only
  generalize (if total = 0 then decide ((if total = 0 then words - 1 else words) = 0)
    else decide (0 < bytes ∧ bytes - len = 0 ∧ look l.streams n = none)) = gone
  cases gone with
  | true => exact List.length_filter_le ..
  | false => exact (length_of_keys (keys_put h e _)).le

theorem Lane.fill_stale (l : Lane) (now window again : ℕ) : (l.fill now window again).1.stale = l.stale :=
  (Lane.askAll_same ..).1

theorem Lane.take_marks {l : Lane} (h : Rises l.stale) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ)
    (bytes : Bytes) : (l.take now window n marked total place bytes).1.stale.length ≤ l.stale.length := by
  have a := Lane.note_marks h now n total bytes.length
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, _, _, -, -, -, -, -, e⟩ <;> rw [e]
  · exact a
  · dsimp only; rw [Lane.fill_stale]; exact a
  · dsimp only; rw [Lane.fill_stale]; exact a

theorem Lane.tick_marks {l : Lane} (h : Rises l.stale) (now window busy : ℕ) :
    (l.tick now window busy).1.stale.length ≤ max 1024 l.stale.length := by
  rw [Lane.tick_eq]
  split_ifs
  · exact le_max_right ..
  · dsimp only
    rw [Lane.fill_stale]
    exact le_trans (Lane.marks_length _ (List.Pairwise.sublist (l.kept_le now) h)) (max_le_max_left _ (l.kept_le now).length_le)

theorem Streams.look_each (s : Streams P) (f : P → Lane → Lane × List Message) (key : P ×ₗ ℕ) :
    look (s.each f).1.lanes key = (look s.lanes key).map fun l => (f (ofLex key).1 l).1 :=
  look_map s.lanes (fun k l => (f (ofLex k).1 l).1) key

theorem Streams.wants_marks {M : ℕ} (key : P ×ₗ ℕ) (w : Wanted P) {s : Streams P}
    (hs : ∀ l ∈ look s.lanes key, l.stale.length ≤ M) : ∀ l ∈ look (w.foldl Streams.want s).lanes key, l.stale.length ≤ M := by
  induction w generalizing s with
  | nil => exact hs
  | cons x w ih =>
    refine ih fun l hl => ?_
    unfold Streams.want at hl
    dsimp only at hl
    rw [look_put] at hl
    split_ifs at hl with c
    · obtain rfl := Option.some.inj (Option.mem_def.1 hl)
      rw [← c]
      cases e : look s.lanes key with
      | none => exact Nat.zero_le _
      | some l => exact hs l e
    · exact hs l hl

theorem step_stale {s : Streams P} (h : s.Good B) (x : Call P) (key : P ×ₗ ℕ) {M : ℕ} (hM : 1024 ≤ M)
    (hs : ∀ l ∈ look s.lanes key, l.stale.length ≤ M) :
    ∀ l ∈ look (step s x).1.lanes key, l.stale.length ≤ M := by
  cases x with
  | keep w =>
    intro l hl
    have e : (step s (.keep w)).1 = _ := s.keep_eq w
    rw [e, Streams.look_each] at hl
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hl)
    rw [Lane.fill_stale]
    refine Streams.wants_marks key w (fun l hl => ?_) z hz
    rw [Streams.pruned, Streams.look_each] at hl
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hl)
    rw [Lane.prune_eq]
    exact le_trans (Lane.marks_length _ (h.lanes.2 _ (mem_of_look hz)).stale.1) (max_le hM (hs z hz))
  | tick =>
    intro l hl
    have e : (step s .tick).1 = ({ s with ticks := s.ticks + 1 }.each
      fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)).1 := rfl
    rw [e, Streams.look_each] at hl
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hl)
    exact le_trans (Lane.tick_marks (h.lanes.2 _ (mem_of_look hz)).stale.1 ..) (max_le hM (hs z hz))
  | take q n total place b =>
    simp only [step, Streams.take]
    split
    · exact hs
    · rename_i l e
      intro y hy
      dsimp only at hy
      rw [look_put] at hy
      split_ifs at hy with c
      · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        exact le_trans (Lane.take_marks (h.lanes.2 _ (mem_of_look e)).stale.1 ..) (hs l (c ▸ e))
      · exact hs y hy
  | serve p n d a => exact hs
  | forget held => exact hs
  | renew n => exact hs
  | close => exact fun y hy => hs y (look_of_mem h.lanes.1 (List.mem_filter.1 (mem_of_look hy)).1)

theorem step_few {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) {M : ℕ} (hM : 1024 ≤ M)
    (hs : ∀ y ∈ s.lanes, y.2.stale.length ≤ M) : ∀ y ∈ (step s x).1.lanes, y.2.stale.length ≤ M := fun y hy =>
  step_stale h x y.1 hM (fun _ hl => hs _ (mem_of_look hl)) y.2 (look_of_mem (step_good h hx).1.lanes.1 hy)

theorem step_marks {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) {M : ℕ} (hM : 1024 ≤ M) (_ : s.entries ≤ M)
    (hs : ∀ y ∈ s.lanes, y.2.stale.length ≤ M) : ∀ y ∈ (step s x).1.lanes, y.2.stale.length ≤ M := step_few h hx hM hs

theorem run_marks {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B)
    (hs : ∀ y ∈ s.lanes, y.2.stale.length ≤ 1024) : ∀ y ∈ (run s xs).1.lanes, y.2.stale.length ≤ 1024 := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    have fit := hx x (by simp)
    exact ih (step_good h fit).1 (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (step_few h fit le_rfl hs)

theorem marked : Holds Marked := fun _ _ _ _ _ h _ hx hs => run_marks h hx hs

end Refine.ChainStreams.Spec
