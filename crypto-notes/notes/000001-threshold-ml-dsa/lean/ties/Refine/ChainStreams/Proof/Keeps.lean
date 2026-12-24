import Refine.ChainStreams.Proof.KeepsLane
/-! # Each step keeps a state good -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

theorem Streams.fresh_good : ({} : Streams P).Good B :=
  ⟨by simp [Rises], by simp [Rises], by simp, by simp [chunk]⟩

theorem Streams.want_good {s : Streams P} (h : s.Good B) (x : (P ×ₗ Name) × ℕ × ℕ) (hx : x.2.2 ≤ B) :
    (s.want x).Good B ∧ (s.want x).entries ≤ s.entries + 2 ∧ (s.want x).ticks = s.ticks ∧ (s.want x).window = s.window := by
  unfold Streams.want
  dsimp only
  generalize toLex ((ofLex x.1).1, (ofLex x.1).2.lane) = key
  have g : ((look s.lanes key).getD {}).Good B s.ticks := by
    cases e : look s.lanes key with
    | none => exact Lane.fresh_good _
    | some l => exact h.lanes.2 _ (mem_of_look e)
  have w := Lane.want_good g (ofLex x.1).2 x.2.1 x.2.2 hx
  refine ⟨⟨⟨h.lanes.1.put _ _, fun y hy => ?_⟩, h.maps, h.spent, h.window⟩, ?_, rfl, rfl⟩
  · rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    exacts [w.1, h.lanes.2 y hy]
  · have a := sum_put h.lanes.1 key (((look s.lanes key).getD {}).want (ofLex x.1).2 x.2.1 x.2.2) (·.streams.length)
    have b := length_put_le h.lanes.1 key (((look s.lanes key).getD {}).want (ofLex x.1).2 x.2.1 x.2.2)
    have c : ((look s.lanes key).map (·.streams.length)).getD 0 = ((look s.lanes key).getD {}).streams.length := by
      cases look s.lanes key <;> rfl
    have := w.2
    simp only [Streams.entries]; omega

theorem Streams.wants_good (w : Wanted P) {s : Streams P} (h : s.Good B) (hw : ∀ x ∈ w, x.2.2 ≤ B) :
    (w.foldl Streams.want s).Good B ∧ (w.foldl Streams.want s).entries ≤ s.entries + 2 * w.length ∧
      (w.foldl Streams.want s).ticks = s.ticks ∧ (w.foldl Streams.want s).window = s.window := by
  induction w generalizing s with
  | nil => simpa using h
  | cons x w ih =>
    have a := Streams.want_good h x (hw x (by simp))
    have b := ih a.1 fun y hy => hw y (List.mem_cons_of_mem _ hy)
    refine ⟨b.1, ?_, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
    have := a.2.1; have := b.2.1
    simp only [List.foldl_cons, List.length_cons]; omega

theorem Streams.each_good {s : Streams P} (h : s.Good B) (f : P → Lane → Lane × List Message)
    (hf : ∀ x ∈ s.lanes, (f (ofLex x.1).1 x.2).1.Good B s.ticks ∧ (f (ofLex x.1).1 x.2).1.streams.length ≤ x.2.streams.length) :
    (s.each f).1.Good B ∧ (s.each f).1.entries ≤ s.entries ∧ (s.each f).1.ticks = s.ticks ∧ (s.each f).1.window = s.window := by
  refine ⟨⟨⟨h.lanes.1.map _, fun y hy => ?_⟩, h.maps, h.spent, h.window⟩, ?_, rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (hf x hx).1
  · have : (s.lanes.map fun x => (f (ofLex x.1).1 x.2).1.streams.length).sum ≤ (s.lanes.map (·.2.streams.length)).sum :=
      List.sum_le_sum fun x hx => (hf x hx).2
    simp only [Streams.entries, Streams.each, List.length_map, List.map_map, Function.comp_def]; omega

theorem Streams.Good.ticked {s : Streams P} (h : s.Good B) : ({ s with ticks := s.ticks + 1 } : Streams P).Good B := by
  refine ⟨⟨h.lanes.1, fun x hx => (h.lanes.2 x hx).later (Nat.le_succ _)⟩, h.maps, fun x hx => ?_, h.window⟩
  exact le_trans (h.spent x hx) (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))) _)

theorem Streams.draw_le (n : Name) (data : Bytes) (limit left place again mark debt : ℕ) (h : debt ≤ limit) :
    (Streams.draw n data limit left place again mark debt).2.2 ≤ limit ∧
      (Streams.draw n data limit left place again mark debt).1.length ≤ left := by
  induction left generalizing place again mark debt with
  | zero => simpa [Streams.draw] using h
  | succ left ih =>
    unfold Streams.draw
    dsimp only
    split_ifs with c1 c2 c3
    · simpa using h
    · have := ih (place + chunk) again (max mark (place + ((data.drop place).take chunk).length)) debt h
      exact ⟨this.1, by simpa using this.2⟩
    · have := ih (place + chunk) (again - 1) (max mark (place + ((data.drop place).take chunk).length)) _ c3.2
      exact ⟨this.1, by simpa using this.2⟩
    · have := ih (place + chunk) again mark debt h
      exact ⟨this.1, by omega⟩

theorem Streams.debt_le {s : Streams P} (h : s.Good B) (p : P) : s.debt p ≤ s.earned + saved := by
  unfold Streams.debt
  cases e : look s.spent p with
  | none => simp
  | some v => have := h.spent _ (mem_of_look e); simp only [Option.getD_some]; omega

/-- The state after the withdrawals of keep. -/
def Streams.pruned (s : Streams P) (w : Wanted P) : Streams P :=
  (s.each fun p l => l.prune s.ticks fun n => (look w (toLex (p, n))).isSome).1
theorem Streams.keep_eq (s : Streams P) (w : Wanted P) :
    (s.keep w).1 = ((w.foldl Streams.want (s.pruned w)).each fun _ l => l.fill s.ticks s.window chunk).1 := rfl
theorem Streams.pruned_good {s : Streams P} (h : s.Good B) (w : Wanted P) : (s.pruned w).Good B ∧
    (s.pruned w).entries ≤ s.entries ∧ (s.pruned w).ticks = s.ticks ∧ (s.pruned w).window = s.window :=
  Streams.each_good h _ fun x hx => ⟨(Lane.prune_good (h.lanes.2 x hx) _).1, (Lane.prune_good (h.lanes.2 x hx) _).2.1⟩

theorem step_good {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) :
    (step s x).1.Good B ∧ (step s x).1.entries ≤ s.entries + x.adds ∧
      (step s x).1.ticks = s.ticks + (if x.isTick then 1 else 0) ∧ (step s x).1.window = s.window := by
  cases x with
  | keep w =>
    have a := Streams.pruned_good h w
    have b := Streams.wants_good w a.1 hx.2.2
    have t := b.2.2.1.trans a.2.2.1
    have c := Streams.each_good b.1 (fun _ l => l.fill s.ticks s.window chunk) fun x hx => by
      have := Lane.fill_good (t ▸ b.1.lanes.2 x hx) h.window.2 chunk
      exact ⟨t ▸ this.1, le_of_eq (length_of_keys this.2.1)⟩
    refine ⟨c.1, ?_, c.2.2.1.trans t, c.2.2.2.trans (b.2.2.2.trans a.2.2.2)⟩
    exact le_trans c.2.1 (le_trans b.2.1 (Nat.add_le_add_right a.2.1 _))
  | tick =>
    have c := Streams.each_good h.ticked (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)) fun x hx => by
      have := Lane.tick_good (h.ticked.lanes.2 x hx) h.window.2 ((look s.busy (ofLex x.1).1).getD 0)
      exact ⟨this.1, le_of_eq (length_of_keys this.2.1)⟩
    exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩
  | take p n total place b =>
    simp only [step, Streams.take]
    split
    · exact ⟨h, le_rfl, rfl, rfl⟩
    rename_i l e
    have a := Lane.take_good (h.lanes.2 _ (mem_of_look e)) h.window.2 (n.as (n.kind % 128)) (128 ≤ n.kind) total place b hx.2
    refine ⟨⟨⟨h.lanes.1.put _ _, fun y hy => ?_⟩, ⟨h.maps.1, h.maps.2.1, h.maps.2.2.put _ _⟩, h.spent, h.window⟩, ?_, rfl, rfl⟩
    · rcases mem_put.1 hy with rfl | ⟨hy, -⟩
      exacts [a.1, h.lanes.2 y hy]
    · have c := length_of_keys a.2.1
      dsimp only at c
      generalize (l.take s.ticks s.window (n.as (n.kind % 128)) (128 ≤ n.kind) total place b).1 = l' at c ⊢
      have d := sum_put h.lanes.1 (toLex (p, (n.as (n.kind % 128)).lane)) l' (·.streams.length)
      have f := length_of_keys (keys_put h.lanes.1 e l')
      simp only [e, Option.map_some, Option.getD_some] at d
      simp only [Streams.entries, Call.adds]; omega
  | serve p n d a =>
    have c := Streams.draw_le n d (s.earned + saved) (min 16 a.count) a.place a.again (s.mark p n) (s.debt p) (Streams.debt_le h p)
    refine ⟨⟨h.lanes, ⟨h.maps.1.put _ _, h.maps.2.1.put _ _, h.maps.2.2⟩, fun y hy => ?_, h.window⟩, ?_, rfl, rfl⟩
    · rcases mem_put.1 hy with rfl | ⟨hy, -⟩
      exacts [c.1, h.spent y hy]
    · simp only [step, Streams.serve, Streams.entries, Call.adds]
      generalize Streams.draw n d (s.earned + saved) (min 16 a.count) a.place a.again (s.mark p n) (s.debt p) = r
      have := length_put_le h.maps.1 (toLex (p, n)) r.2.1
      have := length_put_le h.maps.2.1 p r.2.2
      omega
  | forget held =>
    refine ⟨⟨h.lanes, ⟨h.maps.1.filter _, h.maps.2⟩, h.spent, h.window⟩, ?_, rfl, rfl⟩
    have := List.length_filter_le (fun x : (P ×ₗ Name) × ℕ => held (ofLex x.1).2.piece) s.served
    simp only [step, Streams.forget, Streams.entries, Call.adds]; omega
  | renew n =>
    refine ⟨⟨h.lanes, ⟨h.maps.1.filter _, h.maps.2⟩, h.spent, h.window⟩, ?_, rfl, rfl⟩
    exact Nat.add_le_add_right (Nat.add_le_add_left (List.length_filter_le ..) _) _
  | close =>
    refine ⟨⟨⟨h.lanes.1.filter _, fun y hy => h.lanes.2 y (List.mem_filter.1 hy).1⟩,
      ⟨h.maps.1, h.maps.2.1.filter _, by simp [Rises, step, Streams.close]⟩,
      fun y hy => h.spent y (List.mem_filter.1 hy).1, h.window⟩, ?_, rfl, rfl⟩
    show s.close.entries ≤ s.entries
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (List.length_filter_le ..) (sum_filter_le ..)) _)
      (List.length_filter_le ..)

theorem run_good {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) :
    (run s xs).1.Good B ∧ (run s xs).1.entries ≤ s.entries + (xs.map (·.adds)).sum ∧
      (run s xs).1.ticks = s.ticks + xs.countP (·.isTick) ∧ (run s xs).1.window = s.window := by
  induction xs generalizing s with
  | nil => simpa [run] using h
  | cons x xs ih =>
    have a := step_good h (hx x (by simp))
    have b := ih a.1 fun y hy => hx y (List.mem_cons_of_mem _ hy)
    refine ⟨b.1, ?_, ?_, b.2.2.2.trans a.2.2.2⟩
    · have := a.2.1; have := b.2.1
      simp only [run, List.map_cons, List.sum_cons]; omega
    · have := a.2.2.1; have := b.2.2.1
      simp only [run, List.countP_cons]; omega

theorem run_log (s : Streams P) (xs : List (Call P)) : (run s xs).2.map (·.1) = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [run, ih]
theorem run_append (s : Streams P) (xs ys : List (Call P)) :
    run s (xs ++ ys) = ((run (run s xs).1 ys).1, (run s xs).2 ++ (run (run s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [run, ih]

/-- The property holds of the specification's runs from each good state with the window of the code. -/
def Holds (Φ : Property) : Prop := ∀ (P : Type) [LinearOrder P] (B : ℕ) (s : Streams P) (xs : List (Call P)),
  s.Good B → s.window = 2 ^ 20 → (∀ x ∈ xs, x.Fits B) → Φ P B s (run s xs).2 (run s xs).1

end Refine.ChainStreams.Spec
