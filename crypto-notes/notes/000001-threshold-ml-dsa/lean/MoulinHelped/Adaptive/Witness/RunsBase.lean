import MoulinHelped.Witness.Runs.MoreSigWaves
/-! # Paths of the static game: where tags and runs come from, and rounds of replies -/
open Common MoulinMajority.Check MoulinHelped.Approvals MoulinHelped.Approvals.Core
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Across
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More MoulinHelped.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

/-- Each tag lies on a run of its party, and each run after a commit point has the task of a run before it. -/
def Traced (z : GameState G) : Prop :=
  (∀ τ ∈ z.2.tags, ∃ b ∈ late z, Later (τ.1, τ.2.1) b) ∧ ∀ b ∈ late z, ∃ a ∈ early z, b.2.task = a.2.task.afterCommit
theorem Traced.step {z z' : GameState G} (h : Traced z) (l : Core.Grows (late z) (late z')) (e : Core.Grows (early z) (early z'))
    (f : ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ (τ.1, τ.2.1) ∈ late z')
    (v : ∀ b ∈ late z', (∃ b' ∈ late z, b.2.task = b'.2.task) ∨ ∃ a ∈ early z', b.2.task = a.2.task.afterCommit) : Traced z' := by
  refine ⟨fun τ u => (f τ u).elim (fun u => ?_) fun u => ⟨_, u, rfl, rfl, List.suffix_refl _⟩, fun b u => (v b u).elim (fun ⟨b', u, q⟩ => ?_) id⟩
  · obtain ⟨b, mb, x⟩ := h.1 τ u
    obtain ⟨b', mb', y⟩ := l b mb
    exact ⟨b', mb', y.1.trans x.1, y.2.1.trans x.2.1, x.2.2.trans y.2.2⟩
  · obtain ⟨a, ma, x⟩ := h.2 b' u
    obtain ⟨a', ma', y⟩ := e a ma
    exact ⟨a', ma', by rw [q, x, y.2.1]⟩
theorem Traced.same {z z' : GameState G} (h : Traced z) (e : Core.Grows (early z) (early z')) (s : z'.2 = z.2) : Traced z' := by
  have l : late z' = late z := by simp only [late, s]
  exact h.step (l ▸ grows_refl _) e (fun τ m => .inl (s ▸ m)) fun b m => .inl ⟨b, l ▸ m, rfl⟩
theorem grows_append (E l : List (Core.Place G)) : Core.Grows E (E ++ l) := fun a m => grows_refl _ a (List.mem_append_left _ m)
theorem Traced.moved {x : Move G} {z z' : GameState G} {y} (h : Traced z) (m : Moved x z y z') : Traced z' := by
  rcases x with ⟨j, t⟩ | ⟨e, r, p⟩ | e | _ | (_ | ⟨e, r, p⟩ | ⟨e, ts, msg⟩ | _ | ⟨e, ts, msg, x⟩ | ⟨e, r, x⟩ | _)
  · exact h.same (m.2.elim (fun u => u.2 ▸ grows_refl _) fun u => u.2.1 ▸ grows_append _ _) m.1
  · rcases m with ⟨-, u, v⟩ | ⟨j, d, u₁, u₂, ⟨v, -⟩ | ⟨-, -, v, -, f⟩⟩
    · exact h.same (u ▸ grows_refl _) v
    · exact h.same (u₂ ▸ grows_set u₁) v
    · refine h.step (v ▸ grows_append _ _) (u₂ ▸ grows_set u₁) (fun τ m => (f.1 τ m).imp_right fun q => by rw [q, v]; simp) fun b m => ?_
      rcases List.mem_append.1 (v ▸ m) with m | m
      · exact .inl ⟨b, m, rfl⟩
      · exact .inr ⟨_, u₂ ▸ mem_set_self u₁, by rw [List.mem_singleton.1 m]; exact Transcript.after_t _⟩
  · exact h.same (m.1 ▸ grows_refl _) m.2
  · exact (show z' = z from m) ▸ h
  · exact (show z' = z from m) ▸ h
  · rcases m with ⟨u, ⟨-, rfl⟩ | ⟨j, d, u₁, u₂, f, -⟩⟩
    · exact h
    · refine h.step (u₂ ▸ grows_set u₁) (u ▸ grows_refl _) (fun τ m => (f.1 τ m).imp_right fun q => by rw [q, u₂]; exact mem_set_self u₁) fun b m => ?_
      rcases List.mem_or_eq_of_mem_set (u₂ ▸ m) with m | rfl
      exacts [.inl ⟨b, m, rfl⟩, .inl ⟨_, List.mem_of_getElem? u₁, rfl⟩]
  · rcases m with ⟨u, -, ⟨-, rfl⟩ | ⟨-, j, d, u₁, -, v, f⟩⟩
    · exact h
    · refine h.step (v ▸ grows_append _ _) (u ▸ grows_refl _) (fun τ m => (f.1 τ m).imp_right fun q => by rw [q, v]; simp) fun b m => ?_
      rcases List.mem_append.1 (v ▸ m) with m | m
      · exact .inl ⟨b, m, rfl⟩
      · exact .inl ⟨_, List.mem_of_getElem? u₁, by rw [List.mem_singleton.1 m]⟩
  · exact (show z' = z from m) ▸ h
  · rcases m with ⟨u, -, ⟨-, rfl⟩ | ⟨-, j, d, u₁, -, v, f⟩⟩
    · exact h
    · refine h.step (v ▸ grows_append _ _) (u ▸ grows_refl _) (fun τ m => (f.1 τ m).imp_right fun q => by rw [q, v]; simp) fun b m => ?_
      rcases List.mem_append.1 (v ▸ m) with m | m
      · exact .inl ⟨b, m, rfl⟩
      · exact .inl ⟨_, List.mem_of_getElem? u₁, by rw [List.mem_singleton.1 m]⟩
  · rcases m with ⟨u, -, ⟨-, rfl⟩ | ⟨j, d, u₁, -, u₂, f⟩⟩
    · exact h
    · refine h.step (u₂ ▸ grows_set u₁) (u ▸ grows_refl _) (fun τ m => (f.1 τ m).imp_right fun q => by rw [q, u₂]; exact mem_set_self u₁) fun b m => ?_
      rcases List.mem_or_eq_of_mem_set (u₂ ▸ m) with m | rfl
      exacts [.inl ⟨b, m, rfl⟩, .inl ⟨_, List.mem_of_getElem? u₁, rfl⟩]
  · exact (show z' = z from m) ▸ h
theorem traced_path (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : Core.Inv (z.1, z.2.1)) (t : Traced (z.1, z.2.1)) :
    Traced (z'.1, z'.2.1) := by
  induction h with
  | nil => exact t
  | cons x z r y xs z' hx _ ih => have := Core.step hG x _ r _ i (does_of_step hx); exact ih this.1 (t.moved this.2)
theorem traced (hG : G.Ok) {z : Play G} {xs} (h : Path Task.plan g Play.init xs z) : Traced (z.1, z.2.1) :=
  traced_path hG h (inv_reached (g := g) hG ⟨[], .nil _⟩) ⟨nofun, nofun⟩

theorem settle_stored (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    At g (fun r => s.stored <:+ r.2.stored) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done x => exact at_pure (List.suffix_refl _)
  | fail => exact at_pure (List.suffix_refl _)
  | send m k =>
    rcases h : s.runs[c]? with _ | a <;> simp only [State.settle, h, Option.elim, realHooks, pure_bind] <;> exact at_pure (List.suffix_refl _)
  | ask x k ih =>
    rcases h : s.runs[c]? with _ | a <;> simp only [State.settle, h, Option.elim, realHooks, id]
    · exact at_pure (List.suffix_refl _)
    refine at_bind (P := fun r => s.stored <:+ r.2.stored) ?_ fun r u => (ih r.1 r.2).mono fun _ v => u.trans v
    cases x with
    | store key share => exact at_pure (List.suffix_cons _ _)
    | report key => exact at_pure (List.suffix_refl _)
    | _ => exact at_map (at_any fun _ => List.suffix_refl _)
theorem next_stored (c r p) (s : State G) : At g (fun y => s.stored <:+ y.2.stored) (State.answer realHooks (.next c r p) s) := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (List.suffix_refl _)
  rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
  · exact at_pure (List.suffix_refl _)
  · exact at_pure (List.suffix_refl _)
  · exact settle_stored _ _ _
/-- Replies to runs that store nothing keep the shares and the tasks. -/
theorem batch_rounds (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : Core.Inv (z.1, z.2.1))
    (hx : ∀ x ∈ xs, ∃ c r p t, x = .online (.next c r p) ∧ ((late (z.1, z.2.1)).map (·.2.task))[c]? = some t ∧ ∀ j n, ¬ Stores t j n) :
    z'.2.1.stored = z.2.1.stored ∧ (late (z'.1, z'.2.1)).map (·.2.task) = (late (z.1, z.2.1)).map (·.2.task) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons x z r y xs z' hs _ ih =>
    obtain ⟨c, r', p, t, rfl, ht, hn⟩ := hx x List.mem_cons_self
    have d := does_of_step hs
    obtain ⟨i', -, m⟩ := Core.step hG _ _ r _ i d
    have one : y.2.1.stored = z.2.1.stored ∧ (late (y.1, y.2.1)).map (·.2.task) = (late (z.1, z.2.1)).map (·.2.task) := by
      rcases m with ⟨-, e⟩ | ⟨j, dg, u₁, u₂, -, u₃⟩
      · exact ⟨congrArg (·.2.stored) e, by rw [e]⟩
      obtain rfl : dg.task = t := by simpa [List.getElem?_map, u₁] using ht
      rw [if_neg fun u => hn _ _ u.1] at u₃
      refine ⟨((does_after d (next_stored c r' p _)).2.eq_of_length (by simpa [pubs] using (congrArg List.length u₃).symm)).symm, ?_⟩
      rw [u₂, List.map_set]
      obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ht
      rw [← e, List.set_getElem_self]
    have := ih i' fun x m => one.2 ▸ hx x (List.mem_cons_of_mem _ m)
    exact ⟨this.1.trans one.1, this.2.trans one.2⟩

variable (g) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch))
/-- Each move is a reply to the run d j of a party j of S. -/
def RepliesAt (d : Party G → ℕ) (xs : List (Move G)) : Prop := ∀ x ∈ xs, ∃ j ∈ S, ∃ r p, x = .online (.next (d j) r p)
theorem RepliesAt.append {S : Finset (Party G)} {d xs ys} (h : RepliesAt S d xs) (h' : RepliesAt S d ys) : RepliesAt S d (xs ++ ys) :=
  fun x m => (List.mem_append.1 m).elim (h x) (h' x)
theorem list_at (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalm g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ RepliesAt S d xs
  | [], D', s, _, _, hs => ⟨[], s, PathN.nil g _, by simpa using hs, nofun⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_half g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hx⟩ := list_at hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_, RepliesAt.append (fun x m => ⟨j, hj, _, _, List.mem_singleton.1 m⟩) hx⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rwa [e]
theorem rounds_at (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalm g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ RepliesAt S d xs
  | 0, n, s, _, hs => ⟨[], s, PathN.nil g _, hs, nofun⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hx₁⟩ := list_at g t S own no D₀ q₀ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalf.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs', hx⟩ := rounds_at hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hx₁.append hx⟩
theorem list_atW (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmW g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalfW g t S own no D₀ q₀ d n D' s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ KeepsW s s' ∧ RepliesAt S d xs
  | [], D', s, _, _, hs => ⟨[], s, PathN.nil g _, by simpa using hs, KeepsW.refl s, nofun⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁, k1, k2, k3, k4⟩ := late_halfW g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hk, hx⟩ := list_atW hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_, KeepsW.trans ⟨k1, k2, k3, k4⟩ hk,
      RepliesAt.append (fun x m => ⟨j, hj, _, _, List.mem_singleton.1 m⟩) hx⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'
theorem rounds_atW (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmW g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalfW g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d (n + k) ∅ s' ∧ KeepsW s s' ∧ RepliesAt S d xs
  | 0, n, s, _, hs => ⟨[], s, PathN.nil g _, hs, KeepsW.refl s, nofun⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hk₁, hx₁⟩ := list_atW g t S own no D₀ q₀ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalfW.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs', hk', hx⟩ := rounds_atW hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], KeepsW.trans hk₁ hk', hx₁.append hx⟩
end MoulinHelped.Witness.Across
