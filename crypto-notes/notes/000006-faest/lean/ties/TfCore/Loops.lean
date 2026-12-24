import Aeneas
/-! # Loops

Aeneas writes a loop as `loop body state`. A loop `for i in a..b` carries its range in the state. Each lemma asks for one
turn (hs) and for the end (hd), and hands over the equation on the range's next, to rewrite with after unfolding the body.
A `while` loop takes Aeneas's own loop.spec_decr_nat. -/
namespace TfCore
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
variable {σ β : Type} {ty : UScalarTy}
abbrev Stretch (ty : UScalarTy) := core.ops.range.Range (UScalar ty)
/-- The instance steps by one. -/
def ByOne (inst : core.iter.range.Step (UScalar ty)) : Prop := ∀ it : Stretch ty, core.iter.range.IteratorRange.next inst it
  ⦃ (o : Option (UScalar ty)) (it' : Stretch ty) => (if it.start.val < it.end.val then o = some it.start ∧ it'.start.val = it.start.val + 1
    else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄
theorem steps8 : ByOne core.iter.range.StepU8 := core.iter.range.IteratorRange.next_U8_spec
theorem steps16 : ByOne core.iter.range.StepU16 := core.iter.range.IteratorRange.next_U16_spec
theorem steps32 : ByOne core.iter.range.StepU32 := core.iter.range.IteratorRange.next_U32_spec
theorem stepsSize : ByOne core.iter.range.StepUsize := core.iter.range.IteratorRange.next_Usize_spec
/-- A loop on a range a..b of any unsigned type, with a state. I k s holds before the turn k, and a turn may end the loop.
A range whose start is past its end runs no turn. -/
theorem span_loop {inst : core.iter.range.Step (UScalar ty)} (hi : ByOne inst)
    (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (a b : UScalar ty) (s : σ)
    (h0 : I a.val s)
    (hs : ∀ (i : UScalar ty) it it' s, a.val ≤ i.val → i.val < b.val → core.iter.range.IteratorRange.next inst it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next inst it = ok (none, it') → I (max a.val b.val) s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ max a.val b.val ∧ I x.1.start.val x.2) _ _ _ ?_
    ⟨rfl, le_rfl, le_max_left .., h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (hi it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show max a.val b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
/-- The same with no state. -/
theorem span_scan {inst : core.iter.range.Step (UScalar ty)} (hi : ByOne inst)
    (body : Stretch ty → Result (ControlFlow (Stretch ty) β)) (I : ℕ → Prop) (post : β → Prop) (a b : UScalar ty) (h0 : I a.val)
    (hs : ∀ (i : UScalar ty) it it', a.val ≤ i.val → i.val < b.val → core.iter.range.IteratorRange.next inst it = ok (some i, it') →
      I i.val → body it ⦃ r => (r = cont it' ∧ I (i.val + 1)) ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it', core.iter.range.IteratorRange.next inst it = ok (none, it') → I (max a.val b.val) →
      body it ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body ⟨a, b⟩ ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.start.val)
    (fun x => x.end = b ∧ a.val ≤ x.start.val ∧ x.start.val ≤ max a.val b.val ∧ I x.start.val) _ _ _ ?_
    ⟨rfl, le_rfl, le_max_left .., h0⟩
  rintro it ⟨h1, h2, h3, h4⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (hi it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' h2 ‹_› e h4) ?_
    rintro _ (⟨rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by omega, by omega, e1 ▸ h⟩, by omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' e (by rwa [show max a.val b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

/-! ## Ranges of usize, with no early end -/
abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
/-- A loop on a range a..b with a state. I k s holds before the turn k. -/
theorem index_loop (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
/-- A loop for i in a..n whose state meets I i before the turn i. -/
theorem range_loop (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2)
    _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
/-- A loop that writes place i of an array at turn i, with a value that meets P i. A turn may read the places that the
loop has not written, which hold their first values, and those that it has written, which meet P. -/
theorem fill_loop {T : Type} [Inhabited T] {N : Usize} (body : Span × Array T N → Result (ControlFlow (Span × Array T N) (Array T N)))
    (P : ℕ → T → Prop) (a b : Usize) (s : Array T N) (hab : a.val ≤ b.val) (hb : b.val ≤ N.val)
    (hs : ∀ (i : Usize) it it' (x : Array T N), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      (∀ j, a.val ≤ j → j < i.val → P j x.val[j]!) → (∀ j, j < a.val ∨ i.val ≤ j → x.val[j]! = s.val[j]!) →
      body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (∀ j, a.val ≤ j → j < b.val → P j r.val[j]!) ∧ ∀ j, j < a.val ∨ b.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ (∀ j, a.val ≤ j → j < k → P j x.val[j]!) ∧
    ∀ j, j < a.val ∨ k ≤ j → x.val[j]! = s.val[j]!) _ a b s hab ⟨le_rfl, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x h0 hi e h1 h2) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hl : i.val < x.val.length := by have := x.property; omega
    refine ⟨_, rfl, by omega, fun j hj hj' => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j hj (by omega)
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨-, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h1, h2⟩
/-- A loop that folds g over a..b, as read through abs. J k s is any further invariant, such as a range. -/
theorem fold_loop {α : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (abs : σ → α) (g : α → ℕ → α)
    (J : ℕ → σ → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : J a.val s)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → J i.val x →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ abs x' = g (abs x) i.val ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => abs r = (List.range' a.val (b.val - a.val)).foldl g (abs s) ∧ J b.val r ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ abs x = (List.range' a.val (k - a.val)).foldl g (abs s) ∧ J k x) _ a b s hab
    ⟨le_rfl, by simp, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    refine spec_mono (hs i it it' x h1 hi e h3) ?_
    rintro _ ⟨x', rfl, e', h'⟩
    refine ⟨_, rfl, by omega, ?_, h'⟩
    rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.foldl_concat, ← h2, e']
    congr 1; omega
  · rintro it it' x e ⟨-, h2, h3⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2, h3⟩
/-- A loop that runs to its end and clears a flag where the test p fails. -/
theorem all_loop (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (p : ℕ → Prop) (a b : Usize) (s : Bool)
    (hab : a.val ≤ b.val)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ (x' = true ↔ x = true ∧ p i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => r = true ↔ s = true ∧ ∀ j, a.val ≤ j → j < b.val → p j ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ (x = true ↔ s = true ∧ ∀ j, a.val ≤ j → j < k → p j)) _ a b s hab
    ⟨le_rfl, by simp; omega⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x h1 hi e) ?_
    rintro _ ⟨x', rfl, e'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [e', h2]
    refine ⟨fun ⟨⟨u, v⟩, w⟩ => ⟨u, fun j hj hj' => ?_⟩, fun ⟨u, v⟩ => ⟨⟨u, fun j hj hj' => v j hj (by omega)⟩, v _ h1 (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with c | rfl
    exacts [v j hj c, w]
  · rintro it it' x e ⟨-, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2⟩
end TfCore
