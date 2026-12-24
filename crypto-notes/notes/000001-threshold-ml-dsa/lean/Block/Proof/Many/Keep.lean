import Block.Proof.Many.Tidy
/-! # A step keeps the game with many keys tidy -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {x : Command τ ⊕ In} {s : Option ℕ} {w : Cfg G Q} {r : Res × World Keys}

theorem next_self : (next w i n x r).state i = r.1.2 := update_self ..
theorem next_ne {j} (h : j ≠ i) : (next w i n x r).state j = w.state j := update_of_ne h ..
variable (T : Tidy bad w) (R : Runs w.log i n x s) (d : Did G Q bad i n x s (w.state i) w.shared r)
include T R d
/-- A step that does something belongs to a run that a command started. -/
theorem began (h : r.1.1.2 ≠ [] ∨ r.1.2.runs n ≠ none) : ∃ c, (x = .inl c ∨ x.isRight ∧ w.log.Started i n c ∧ (w.state i).runs n ≠ none) ∧ session c = s := by
  cases x with
  | inl c => exact ⟨c, .inl rfl, R.within c (.inl rfl)⟩
  | inr y =>
    cases e : (w.state i).runs n with
    | none => obtain ⟨a, b⟩ := d.idle rfl e; exact h.elim (· a |>.elim) fun h => (h (b ▸ e)).elim
    | some ρ => obtain ⟨c, st, -⟩ := T.runs _ _ _ e; exact ⟨c, .inr ⟨rfl, st, nofun⟩, R.within c (.inr st)⟩
theorem Tidy.next : Tidy bad (next w i n x r) := by
  have nm : (Many.next w i n x r).shared.1.1.named = w.shared.1.1.named := d.moved.named
  have ct : (Many.next w i n x r).shared.1.1.count = w.shared.1.1.count := d.moved.count
  have now {c} (h : x = .inl c ∨ x.isRight ∧ w.log.Started i n c ∧ (w.state i).runs n ≠ none) : (Many.next w i n x r).log.Started i n c :=
    started_add.2 (h.symm.imp (·.2.1) fun e => ⟨rfl, rfl, e⟩)
  refine ⟨corrupt_add.trans T.corrupt, nm ▸ T.fit, ct ▸ T.cap, fun sid c N h => ?_, fun sid h => ?_, fun a j h => ?_, fun j sid h => ?_,
    fun j => ?_, fun j k c c' a a' => ?_, fun j k ρ e => ?_, fun j k y e => ?_, fun v h z => ?_,
    fun v h z => T.coined v (d.moved.coins ▸ h) (d.undrawn z)⟩
  · rw [nm] at h; rw [ct]; exact (d.number (.inr (.inr ⟨c, N, h⟩))).trans_lt (T.numbered _ _ _ h)
  · refine d.ours.2 ?_
    by_cases was : w.shared.1.1.drawn sid = none
    swap; · exact (d.number (.inr (.inl was))).symm ▸ T.rooted _ was
    by_cases e : s = some sid
    swap; · exact (h ((d.moved.prep _ e).drawn.trans was)).elim
    rcases d.drew with y | ⟨o, t, N, e', nm, -, rd, -, y⟩
    · exact (h ((y.2 _ e).2 was)).elim
    cases e.symm.trans e'
    have v : r.2.1.2.number sid = w.shared.1.2.number (t.old.getD sid) := by rw [y]; exact update_self ..
    show Ours (r.2.1.2.number sid) _ _
    rw [v]
    cases t with
    | keygen => exact .born nm rfl
    | reshare => exact .next nm rfl (T.rooted _ (rd _ _ e nm was _ rfl))
    | batch => exact .next nm rfl (T.rooted _ (rd _ _ e nm was _ rfl))
  · have was := d.undrawn h
    refine (congrFun ?_ j).trans (T.counted a j was)
    by_cases e : s = some a.1.sid
    exacts [(d.still _ e was h).2.2.2.counted a rfl, (d.moved.board _ e).counted a rfl]
  · have was := d.undrawn h; have c := T.clean j sid was
    by_cases e' : j = i
    swap; · rwa [next_ne e']
    subst e'; rw [next_self]
    by_cases e : s = some sid
    · rcases (d.still _ e was h).2.1 with y | ⟨-, t, hd, y⟩ <;> rw [y]
      · exact c
      · refine ⟨c.1, c.2, fun k ρ a b => ?_⟩
        by_cases e'' : k = n
        · subst e''; simp only [Machine.set, update_self] at a; cases a; exact ⟨_, _, rfl⟩
        · exact c.3 k ρ ((update_of_ne e'' ..).symm.trans a) b
    · refine ⟨(part_stored (d.edit.1 _ e)).trans c.1, (part_loaded (d.edit.1 _ e)).trans c.2, fun k ρ a b => ?_⟩
      by_cases e'' : k = n
      · subst e''; exact (e ((d.within ρ a).symm.trans b)).elim
      · exact c.3 k ρ ((d.edit.2 k e'').symm.trans a) b
  · rw [nm]
    by_cases e : j = i
    · subst e; rw [next_self]; exact d.facts
    · rw [next_ne e]; exact T.facts j
  · rcases started_add.1 a with b | ⟨rfl, rfl, b⟩ <;> rcases started_add.1 a' with b' | ⟨h₁, h₂, b'⟩
    · exact T.once _ _ _ _ b b'
    · subst h₁ h₂; exact (R.fresh (b' ▸ rfl) _ b).elim
    · exact (R.fresh (b ▸ rfl) _ b').elim
    · exact Sum.inl.inj (b.symm.trans b')
  · by_cases h : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := h
      rw [next_self] at e
      obtain ⟨c, b, sc⟩ := began T R d (.inr (e ▸ nofun))
      exact ⟨c, now b, sc.trans (d.within ρ e).symm⟩
    · have : (w.state j).runs k = some ρ := by
        by_cases e' : j = i
        · subst e'; rw [next_self] at e; exact (d.edit.2 k fun e'' => h ⟨rfl, e''⟩).symm.trans e
        · rwa [next_ne e'] at e
      obtain ⟨c, st, sc⟩ := T.runs _ _ _ this
      exact ⟨c, started_add.2 (.inl st), sc⟩
  · have e₀ := noted_add.1 e; clear e
    rcases e₀ with e | ⟨rfl, rfl, e⟩
    · obtain ⟨c, st, a, b⟩ := T.noted _ _ _ e
      exact ⟨c, started_add.2 (.inl st), fun sid h z => a sid h (d.undrawn z), b⟩
    · have ne : r.1.1.2 ≠ [] := List.ne_nil_of_mem e
      obtain ⟨c, b, sc⟩ := began T R d (.inl ne)
      refine ⟨c, now b, fun sid h z => ne (d.still _ (sc.symm.trans h) (d.undrawn z) z).1, fun z h => ?_,
        fun k h => sc.trans_ne ((d.release y e).2 k h)⟩
      obtain ⟨q, rfl, mem⟩ := (d.release y e).1 z h
      rcases b with b | ⟨b, -⟩
      exacts [⟨q, (Sum.inl.inj b).symm, mem⟩, nomatch b]
  · refine T.joined v ?_ (d.undrawn z)
    by_cases e : s = some (home v)
    · exact (d.still _ e (d.undrawn z) z).2.2.1 ▸ h
    · exact ((d.moved.prep _ e).joined v rfl).1 h
omit d in
/-- One step in the game with many keys and in another world that agrees on its session. -/
theorem step_sim {σ' : Type} {D' : Kind σ'} {m' : Machine} {w' : World σ'} (e : Meets (all G Q bad) D' s n (w.state i) m' w.shared w') :
    Sim (fun r r' => Did G Q bad i n x s (w.state i) w.shared r ∧ Ends w.shared.1.1.named i s n (w.state i) m' (Signs i x) r.1 r'.1 ∧
        InStep (all G Q bad) D' s (Reads s w.shared.1.1) w.shared w' r.2 r'.2)
      (((w.state i).step i n x).serve (host (all G Q bad) Q bad i) w.shared) ((m'.step i n x).serve (host D' Q bad i) w') := by
  have main : Stepped (all G Q bad) D' Q bad i s n (w.state i) m' w.shared w' (Signs i x) ((w.state i).step i n x) (m'.step i n x) := by
    cases x with
    | inl c => exact step_start e (T.sound i) (T.idle (R.fresh rfl)) c (R.within c (.inl rfl)) fun _ _ a => R.fits _ _ (a ▸ rfl)
    | inr y => exact step_message e (T.sound i) (T.within R) y
  have still : Leaves (fun r => ∀ sid, s = some sid → w.shared.1.1.drawn sid = none → Still sid n x (w.state i) w.shared r)
      (((w.state i).step i n x).serve (host (all G Q bad) Q bad i) w.shared) := by
    by_cases h : ∃ sid, s = some sid ∧ w.shared.1.1.drawn sid = none
    · obtain ⟨sid, rfl, h⟩ := h
      exact (still_step all_drawn (T.clean i sid h) x (fun y e => R.within y (.inl e)) (T.within R)).mono fun _ a _ e _ => by cases e; exact a
    · exact Leaves.of_forall (fun _ sid a b => (h ⟨sid, a, b⟩).elim) _
  have idle : Leaves (fun r : Res × World Keys => x.isRight → (w.state i).runs n = none → r.1.1.2 = [] ∧ r.1.2 = w.state i)
      (((w.state i).step i n x).serve (host (all G Q bad) Q bad i) w.shared) := by
    cases x with
    | inl => exact Leaves.of_forall (fun _ => nofun) _
    | inr y =>
      by_cases h : (w.state i).runs n = none
      · simp only [Machine.step, h]; exact fun _ _ => ⟨rfl, rfl⟩
      · exact Leaves.of_forall (fun _ _ a => (h a).elim) _
  refine ((main.leaves still).leaves idle).mono fun r r' ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨⟨a.2.1.left, a.2.1.facts, a.2.1.within, a.2.2, b.left, ?_, c, d⟩, a, b⟩
  exact b.drew.imp (fun y => ⟨y.1, y.2.2⟩) fun ⟨o, t, N, y₁, y₂, y₃, y₄, y₅, y₆, _⟩ => ⟨o, t, N, y₁, y₂, y₃, y₄, y₅, y₆⟩
end Block.Many
