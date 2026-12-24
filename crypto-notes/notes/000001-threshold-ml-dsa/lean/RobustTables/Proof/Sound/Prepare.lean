import RobustTables.Proof.Sound.PrepareRoots

/-! # Progress: one batch, from its steps -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {b : Name}

theorem mem_subsets {A K : Finset ℕ} {n : ℕ} (h : n ≤ #A) (hK : K ∈ (subsets A n).support) : K ⊆ A ∧ #K = n := by
  have ne : (A.powersetCard n).Nonempty := powersetCard_nonempty.2 h
  rw [subsets, dif_pos ne, PMF.mem_support_uniformOfFinset_iff] at hK
  exact mem_powersetCard.1 hK
/-- An ideal step ends with an event on a cheater, or changes nothing. -/
theorem runs_settleWork {K r} (h : Runs C C' Q key g Z (settle b K).run u r u') :
    Inside Z b u u' ∧ ((∃ e, r = .error e ∧ e.On C (X.crew b)) ∨ r = .ok () ∧ Quiet g Z u u') := by
  obtain ⟨a, w, h1, h2⟩ := path_run_lift_bind.1 h
  rcases runs_settle h1 with ⟨rfl, q⟩ | ⟨y, rfl, hy, q⟩
  · obtain ⟨rfl, rfl⟩ := h2
    exact ⟨quiet_inside q b, .inr ⟨rfl, q⟩⟩
  · obtain ⟨rfl, rfl⟩ := h2
    have e : Inside Z b u (u.1, u.2.1.note ∅ (.spoil b), u.2.2) := by
      refine ⟨.of_eq rfl ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;> simp only [Front.note] <;> split <;> simp +contextual
    refine ⟨e.trans (quiet_inside q b), .inl ⟨_, rfl, ?_⟩⟩
    unfold Event.On Event.all
    split <;> simpa using hy
theorem Unheld.quiet (h : Unheld b u.2) (q : Quiet g Z u u') : Unheld b u'.2 :=
  ⟨q.front ▸ h.named, q.held ▸ h.marks, q.held ▸ h.committed, q.front ▸ h.summed, q.front ▸ h.chosen, q.front ▸ h.spoiled⟩
theorem Readied.quiet (h : Readied C b u.2) (q : Quiet g Z u u') : Readied C b u'.2 :=
  ⟨q.front ▸ h.stage, q.front ▸ h.named, q.held ▸ h.others, q.held ▸ h.marks, q.held ▸ h.committed, q.front ▸ h.summed, q.front ▸ h.chosen⟩
theorem Rooted.later {j r} (h : Rooted C' key g b j r u.2) (i : Sane C key u.2) (l : Later u.2 u'.2) (e : Same Z u u')
    (n : ∀ y ∈ X.items b, u.2.1.names (some y) ≠ none) : Rooted C' key g b j r u'.2 := by
  refine ⟨fun a ha => ?_, by rw [e.1]; exact h.2⟩
  rw [e.1, later_honest l i (n _ (mem_attempts.1 (mem_leaves.1 ha).1))]; exact h.1 a ha
theorem true_told {j c} (t : Told g Z u u') (h : Firm.Sent' u.2 j (.inl c) ∧ True' C' key g u.2 j (.inl c)) :
    Firm.Sent' u'.2 j (.inl c) ∧ True' C' key g u'.2 j (.inl c) := by
  obtain ⟨T, sub, q⟩ := t
  obtain ⟨V, e, -⟩ := q.vault
  refine ⟨by unfold Firm.Sent'; rw [q.front]; exact sub j h.1, ?_⟩
  have := h.2
  cases c <;> simp only [True', q.front, e] at this ⊢ <;> exact this
theorem truth_told (t : Told g Z u u') (a j) : g.truth C' u'.2.1 u'.2.2.2 a j = g.truth C' u.2.1 u.2.2.2 a j := by
  obtain ⟨T, -, q⟩ := t
  obtain ⟨V, e, -⟩ := q.vault
  rw [q.front, e]; rfl

theorem round_with {S : Finset p.Party} {r : X.Round} {x} {P : (p.Party → Option r.Answer) → Prop} (h : Runs C C' Q key g Z (round S r).run u x u')
    (spec : ∀ a, Runs C C' Q key g Z (order (.round S r)) u a u' → P a) (all : ∀ a, P a → ∀ j ∈ S \ C, a j ≠ none) :
    ∃ a, P a ∧ ((∃ e, x = .error e ∧ e.On C S) ∨ ∃ m, x = .ok m ∧ ∀ j ∈ S, a j = some (m j)) := by
  obtain ⟨a, h, w⟩ := runs_roundWork h
  exact ⟨a, spec a h, w (all a (spec a h))⟩
variable (C C' key g Z) in
/-- How a batch has ended. -/
def Closed (b : Name) (size : ℕ) (r : Except (Event p) (List Stock)) (u : Both' Z) : Prop :=
  match r with | .error e => e.On C (X.crew b) | .ok x => Given C C' key g Z b size x u
/-- The part of a batch from the answers to (A2) on. -/
theorem after_sums (k : Keeps) (k' : KeepsNet) (ex : Examines) (tk : Takes) {ε : ℝ} (fine : X.Fine C C' ε) {K : Finset Name} {s : Salt} {slot : Name → X.R.Slot}
    {roots : p.Party → Dig} {o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)} {y : p.Party → Name → X.Sums} {a₀ T₀ r}
    (i : Firm.Set C key g Z u) (sub : K ⊆ (X.attempts b).toFinset) (named : ∀ y ∈ X.items b, u.2.1.names (some y) ≠ none)
    (slots : ∀ a ∈ X.attempts b, slot a = (u.2.1.at' (some (.attempt a))).slot) (passed : Passed C b K u.2.1) (others : Others C b u.2.2.1)
    (waits : ∀ x ∈ X.attempts b, x ∉ K → Waiting C b x u.2.2.1) (stood : u.1.roots b = (a₀, T₀)) (hT₀ : g.Holds T₀) (asked : ∀ z, T₀ z ≠ none → u.1.asked z ≠ none)
    (got : ∀ j ∈ X.crew b, a₀ j = some (roots j)) (rooted : ∀ j ∈ X.crew b \ C, Rooted C' key g b j (roots j) u.2)
    (opened : ∀ j ∈ X.crew b \ C, ∀ x ∈ X.leaves b j,
      if x ∈ K then (o j).2 x = ((u.2.1.formed j x).1, g.truth C' u.2.1 u.2.2.2 x j) else (o j).1 x = u.2.1.formed j x)
    (told : ∀ j ∈ X.crew b \ C, ∀ x ∈ K, Firm.Sent' u.2 j (.inl (.sums x K s (y j x))) ∧ True' C' key g u.2 j (.inl (.sums x K s (y j x))))
    (h : Runs C C' Q key g Z (do
      K.toList.forM fun a => examine (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)
      let again : p.Party → Dig ← does (each p.N fun j => rootOf key.1.2 b K j (o j))
      raise { named := {j ∈ X.crew b | again j ≠ roots j} }
      ((X.attempts b).filter (· ∉ K)).mapM fun a => do
        let x := X.stocked key.1.2 a fun j => ((o j).1 a).2
        orders (.notice (X.crew b) (.take a x.w)); pure x : X.Work (List Stock)).run u r u') :
    Inside Z b u u' ∧ Closed C C' key g Z b #K r u' := by
  have loop {r v} (h1 : Runs C C' Q key g Z (K.toList.forM fun a => examine (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)).run u r v) :
      Told g Z u v ∧ ∀ e, r = .error e → e.On C (X.crew b) :=
    path_run_forM (I := Told g Z u) (fun a ha w r w' t hp => by
      have aK := mem_toList.1 ha
      have ab := List.mem_toFinset.1 (sub aK)
      have f : w.2.1.chosen = u.2.1.chosen ∧ w.2.1.stage = u.2.1.stage ∧ w.2.1.at' = u.2.1.at' := by
        obtain ⟨T, -, q⟩ := t; rw [q.front]; exact ⟨rfl, rfl, rfl⟩
      rw [slots a ab, ← f.2.2] at hp
      have := ex p X C C' Q ε key g Z fine b K s a _ _ w r w' aK ab (by unfold Passed; rw [f.1, f.2.1]; exact passed) (fun j hj => by
        have m := mem_sdiff.1 hj
        have := opened j (mem_sdiff.2 ⟨members_crew fine.ok ab m.1, m.2⟩) a (mem_leaves.2 ⟨ab, m.1⟩)
        rw [if_pos aK] at this
        rw [this, truth_told t]) (fun j hj => true_told t (told j hj a aK)) hp
      exact ⟨t.trans this.1, this.2⟩) h1 (Quiet.refl u).told
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h1, rfl⟩ | ⟨_, v, h1, h⟩
  · exact ⟨told_inside (loop h1).1 b, (loop h1).2 e rfl⟩
  have t := (loop h1).1
  obtain ⟨iv, -, -, av⟩ := i.runs k k' fine h1
  replace h := path_run_lift_bind.1 h
  obtain ⟨again, _, h2, h⟩ := h
  obtain ⟨e, ag⟩ := path_each_still (P := fun j r => Again C g v.1.asked key.1.2 b K j (o j) r) (fun j a t hp => runs_rootOf hp) h2
  obtain rfl := e.symm
  have hon (j) (hj : j ∈ X.crew b \ C) : again j = roots j := again_honest (ag j) (rooted j hj) (opened j hj)
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h3, rfl⟩ | ⟨_, _, h3, h⟩
  · obtain ⟨rfl, ⟨e', ne⟩ | ⟨e', -⟩⟩ := runs_raise h3
    · cases e'
      refine ⟨told_inside t b, ne, fun j hj => ?_⟩
      simp only [Event.all, union_empty, mem_filter] at hj
      exact mem_inter.2 ⟨hj.1, by_contra fun n => hj.2 (hon j (mem_sdiff.2 ⟨hj.1, n⟩))⟩
    · cases e'
  obtain ⟨e, ⟨e', -⟩ | ⟨-, none⟩⟩ := runs_raise h3
  · cases e'
  obtain rfl := e.symm
  have all (j) (hj : j ∈ X.crew b) : again j = roots j := by
    by_contra n
    have : j ∈ Event.all { named := {j ∈ X.crew b | again j ≠ roots j} } := mem_union_left _ (mem_filter.2 ⟨hj, n⟩)
    rw [none] at this; exact notMem_empty _ this
  have held : v.2.2.1 = u.2.2.1 := by obtain ⟨T, -, q⟩ := t; exact q.held
  have mem {a} (ha : a ∈ (X.attempts b).filter (· ∉ K)) : a ∈ X.attempts b ∧ a ∉ K := by simpa using ha
  obtain ⟨rfl, i₂, s₂, f₂, m₂, -⟩ := runs_takes (f := fun a => X.stocked key.1.2 a fun j => ((o j).1 a).2) k k' tk fine ((nodup_attempts fine.ok b).filter _)
    (fun a ha => (mem ha).1) iv (fun a ha => held ▸ waits a (mem ha).1 (mem ha).2) h
  have lat : Later u.2 u'.2 := (i.runs k k' fine (path_bind.2 ⟨_, _, h1, h⟩ : Runs C C' Q key g Z (_ >>= fun _ => _) u _ u')).2.1
  have same := (told_same t).trans s₂
  refine ⟨(told_inside t b).trans i₂, ⟨K, rfl, by rw [List.map_map]; exact List.map_id' _⟩, fun x hx => ?_, fun x hx n j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact f₂ a ha
  · rw [m₂ j x fun a _ => n a, held]; exact others x hx n j hj
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ab, aK⟩ := mem ha
    intro m cl
    refine stocked_congr _ a fun j hj => ?_
    have jb := members_crew fine.ok ab hj
    by_cases c : j ∈ C
    · obtain ⟨leaves, salt, d, r, e₁, e₂, -, e₃, e₄⟩ := cl j (mem_inter.2 ⟨hj, c⟩)
      have eb : X.batch (.attempt (X.stocked key.1.2 a fun j => ((o j).1 a).2).attempt) = b := (batch_attempt fine.ok).1 ab
      rw [eb] at e₁ e₂ e₃ e₄
      rw [same.2, stood] at e₁ e₂ e₄
      have er : r = again j := by rw [all j jb]; exact Option.some.inj (e₁.symm.trans (got j jb))
      exact again_known (ag j) c aK iv.net.holds hT₀ (fun z n => av z (asked z n)) (er ▸ e₂) e₃ e₄
    · have jh := mem_sdiff.2 ⟨jb, c⟩
      have la := mem_leaves.2 ⟨ab, hj⟩
      have := opened j jh a la
      rw [if_neg aK] at this
      rw [this, (rooted j jh).1 a la]
      exact (later_honest lat i.sane (named _ (mem_attempts.1 ab)) j).symm

theorem prepares_of_steps (k : Keeps) (k' : KeepsNet) (ex : Examines) (mk : Makes) (lk : Locks) (rd : Readies) (op : Opens) (sm : Sums) (tk : Takes) : Prepares := by
  intro p X C C' Q ε key g Z fine b size u r u' i fresh hs cap h
  have bud : Budget b (u.2.2.1.desk.book.tries + (X.attempts b).length) u.2 :=
    Nat.add_le_add_left ((card_filter_le _ _).trans (List.toFinset_card_le _)) _
  replace h := path_run_lift_bind.1 h
  obtain ⟨slot, u₁, h₁, h⟩ := h
  obtain ⟨n₁, un₁, st₁, fx₁, sl₁⟩ := mk p X C C' Q ε key g Z fine b u slot u₁ i fresh h₁
  have i₁ := (i.runs k k' fine h₁).1
  suffices main : Inside Z b u₁ u' ∧ Closed C C' key g Z b size r u' from
    have n := n₁.trans main.1
    ⟨n.apart, le_trans (Nat.le_add_right _ _) (n.1.budget _ bud), fun y hy => (i₁.runs k k' fine h).2.2.1 (fx₁ y hy), main.2⟩
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₂, rfl⟩ | ⟨_, u₂, h₂, h⟩
  · obtain ⟨n, ⟨_, e', ev⟩ | ⟨e', -⟩⟩ := runs_settleWork h₂ <;> cases e'
    exact ⟨n, ev⟩
  obtain ⟨n₂, ⟨_, e', -⟩ | ⟨-, q₂⟩⟩ := runs_settleWork h₂
  · cases e'
  obtain ⟨i₂, l₂, -⟩ := i₁.runs k k' fine h₂
  have lock {x v} (h₃ : Runs C C' Q key g Z (round (X.crew b) (.lock b)).run u₂ x v) :=
    round_with h₃ (fun a => lk p X C C' Q ε key g Z fine b u₂ a v i₂ (un₁.quiet q₂) (q₂.front ▸ st₁))
      fun a s j hj => (s.2.2.2 j hj).2.elim fun _ e => e.1 ▸ Option.some_ne_none _
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₃, rfl⟩ | ⟨roots, u₃, h₃, h⟩
  · obtain ⟨a, s, ⟨_, e', ev⟩ | ⟨_, e', -⟩⟩ := lock h₃ <;> cases e'
    exact ⟨n₂.trans s.1, ev⟩
  obtain ⟨a₀, ⟨n₃, un₃, stood, st₃⟩, ⟨_, e', -⟩ | ⟨_, e', got⟩⟩ := lock h₃ <;> cases e'
  obtain ⟨i₃, l₃, -⟩ := i₂.runs k k' fine h₃
  replace h := path_run_lift_bind.1 h
  obtain ⟨_, u₄, h₄, h⟩ := h
  obtain ⟨n₄, s₄, rd₄⟩ := rd p X C C' Q ε key g Z fine b u₃ u₄ i₃ un₃ (fun j hj => (st₃ j hj).1) h₄
  obtain ⟨i₄, -⟩ := i₃.runs k k' fine h₄
  replace h := path_run_lift_bind.1 h
  obtain ⟨K, _, h₅, h⟩ := h
  obtain ⟨hK, e⟩ := path_sample.1 h₅
  obtain rfl := e.symm
  obtain ⟨sub, rfl⟩ := mem_subsets (by rwa [List.toFinset_card_of_nodup (nodup_attempts fine.ok b)]) hK
  have n₄' := (n₂.trans n₃).trans n₄
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₆, rfl⟩ | ⟨_, u₆, h₆, h⟩
  · obtain ⟨n, ⟨_, e', ev⟩ | ⟨e', -⟩⟩ := runs_settleWork h₆ <;> cases e'
    exact ⟨n₄'.trans n, ev⟩
  obtain ⟨n₆, ⟨_, e', -⟩ | ⟨-, q₆⟩⟩ := runs_settleWork h₆
  · cases e'
  obtain ⟨i₆, -⟩ := i₄.runs k k' fine h₆
  have n₆' := n₄'.trans n₆
  have opens {x v} (h₇ : Runs C C' Q key g Z (round (X.crew b) (.opens b K)).run u₆ x v) :=
    round_with h₇ (fun a => op p X C C' Q ε key g Z fine b K u₆ a v i₆ (rd₄.quiet q₆) sub (le_trans ((n₁.trans n₆').1.budget _ bud) cap))
      fun a s j hj => (s.2.2.2.2.2.2 j hj).elim fun _ e => e.1 ▸ Option.some_ne_none _
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₇, rfl⟩ | ⟨o, u₇, h₇, h⟩
  · obtain ⟨a, s, ⟨_, e', ev⟩ | ⟨_, e', -⟩⟩ := opens h₇ <;> cases e'
    exact ⟨n₆'.trans s.1, ev⟩
  obtain ⟨a₇, ⟨n₇, s₇, ps₇, ot₇, wt₇, sm₇, op₇⟩, ⟨_, e', -⟩ | ⟨_, e', got₇⟩⟩ := opens h₇ <;> cases e'
  obtain ⟨i₇, -⟩ := i₆.runs k k' fine h₇
  replace h := path_run_lift_bind.1 h
  obtain ⟨s, _, h₈, h⟩ := h
  obtain ⟨-, e⟩ := path_sample.1 h₈
  obtain rfl := e.symm
  have n₇' := n₆'.trans n₇
  have sums {x v} (h₉ : Runs C C' Q key g Z (round (X.crew b) (.sums K s)).run u₇ x v) :=
    round_with h₉ (fun a => sm p X C C' Q ε key g Z fine b K s u₇ a v ps₇ sub sm₇)
      fun a s j hj => (s.2.2.2.2 j hj).elim fun _ e => e.1 ▸ Option.some_ne_none _
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₉, rfl⟩ | ⟨y, u₉, h₉, h⟩
  · obtain ⟨a, s, ⟨_, e', ev⟩ | ⟨_, e', -⟩⟩ := sums h₉ <;> cases e'
    exact ⟨n₇'.trans s.1, ev⟩
  obtain ⟨a₉, ⟨n₉, s₉, w₉, ps₉, tl₉⟩, ⟨_, e', -⟩ | ⟨_, e', got₉⟩⟩ := sums h₉ <;> cases e'
  obtain ⟨i₉, l₉, -⟩ := i₇.runs k k' fine h₉
  obtain ⟨-, l₃₉, -, a₃₉⟩ := i₃.runs k k' fine (path_bind.2 ⟨_, _, h₄, path_bind.2 ⟨_, _, h₆, path_bind.2 ⟨_, _, h₇, h₉⟩⟩⟩ :
    Runs C C' Q key g Z (_ >>= fun _ => _ >>= fun _ => _ >>= fun _ => _) u₃ _ u₉)
  have s₃₉ := ((s₄.trans (quiet_same q₆)).trans s₇).trans s₉
  have keep {s t : X.State} (l : Later s t) (n : ∀ y ∈ X.items b, s.1.names (some y) ≠ none) : ∀ y ∈ X.items b, t.1.names (some y) ≠ none := fun y hy => by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (n y hy); rw [l.names _ m e]; exact Option.some_ne_none _
  have nm₇ : ∀ y ∈ X.items b, u₇.2.1.names (some y) ≠ none := keep (i₆.runs k k' fine h₇).2.1 (rd₄.quiet q₆).named
  have fin := after_sums (slot := slot) (roots := roots) (o := o) (y := y) (a₀ := a₀) (T₀ := u₃.1.asked) k k' ex tk fine i₉ sub (keep l₃₉ un₃.named)
    (fun a ha => by
      have m := mem_attempts.1 ha
      rw [sl₁ a ha, later_at l₃₉ (un₃.named _ m), later_at l₃ ((un₁.quiet q₂).named _ m), later_at l₂ (un₁.named _ m)])
    ps₉ (w₉ ▸ ot₇) (w₉ ▸ wt₇) (by rw [s₃₉.2, stood]) i₃.net.holds a₃₉ got
    (fun j hj => by
      obtain ⟨-, r, e, rt⟩ := st₃ j hj
      cases (got j (mem_sdiff.1 hj).1).symm.trans e
      exact rt.later i₃.sane l₃₉ s₃₉ un₃.named)
    (fun j hj x hx => by
      obtain ⟨r, e, op⟩ := op₇ j hj
      cases (got₇ j (mem_sdiff.1 hj).1).symm.trans e
      rw [s₉.1, later_truth l₉ i₇.sane (nm₇ _ (mem_attempts.1 (mem_leaves.1 hx).1))]
      exact op x hx)
    (fun j hj x hx => by
      obtain ⟨r, e, tl⟩ := tl₉ j hj
      cases (got₉ j (mem_sdiff.1 hj).1).symm.trans e
      exact tl x hx) h
  exact ⟨(n₇'.trans n₉).trans fin.1, fin.2⟩

end RobustTables.Sound.Batch
