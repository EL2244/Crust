import MoulinCores.Proof.Wire.Invariant

/-! # The board follows the desk through each step -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {N : Counts} {key : Key} {W W' : Desk R} {V V' : Vault p}
  {y y' : Name → p.Party → Vec 5 Fq} {Bd : Board R} {j : p.Party} {l : Label}

theorem Kept.sound (k : Kept C N W V y) : W.book.Sound C := let ⟨_, h⟩ := k.inv; h.sound
theorem Sent.passed {B : Book p} (hs : B.Sound C) (h : Sent B j l) : B.status j l.attempt.1 = .passed := by
  cases l with
  | top a m => exact hs.tops a j (by rw [show B.tops a j = _ from h]; simp)
  | stage a s v => exact hs.opens_passed (a := a) (s := s) (by rw [show B.opens a s j = _ from h]; simp)
  | release a v => exact hs.releases_passed (a := a) (by rw [show B.releases a j = _ from h]; simp)
/-- The kit of a label that reads one was opened by its sender. -/
theorem Sent.kit {B : Book p} (hs : B.Sound C) (h : Sent B j l) (hm : l.Masks (p := p)) :
    ∃ v, B.opens l.attempt p.last j = some v ∧ v.kit = l.kit := by
  cases l with
  | top a m => exact hm.elim
  | stage a s v => obtain rfl : s = p.last := hm; exact ⟨v, h, rfl⟩
  | release a v => exact ⟨_, (hs.releases a j v h).1.2.2.1 p.last (Nat.lt_succ_self _), View.cut_kit v⟩

/-- A sender is an honest signer of a rounded attempt. -/
theorem Kept.sender (k : Kept C N W V y) (h : Sent W.book j l) :
    l.attempt ∈ W.book.rounded ∧ l.attempt ∈ W.book.started ∧ ∃ r, W.book.Tries l.attempt r ∧ j ∈ r.honest C := by
  obtain ⟨s, i⟩ := k.inv
  have pa := h.passed i.sound
  obtain ⟨r, tr⟩ : ∃ r, W.book.Tries l.attempt r := by
    cases l with
    | top a m => exact k.topped a j (by rw [show W.book.tops a j = _ from h]; simp)
    | stage a s v => obtain ⟨-, -, -, -, r, tr, -⟩ := i.sound.opens a s j v h; exact ⟨r, tr⟩
    | release a v => obtain ⟨-, r, tr, -⟩ := i.sound.releases a j v h; exact ⟨r, tr⟩
  have := (i.sound.passed j _ pa).2 _ r tr
  exact ⟨this, i.linked.rounded this, r, tr, i.sound.honest tr.1 (by simp [pa])⟩

theorem Still.fixedOf (st : Still W V y W' V' y') {a} (h : a ∈ W.book.rounded) : fixedOf key W' V' a = fixedOf key W V a := by
  obtain ⟨x, -, z⟩ := st.tries a h
  simp only [Outer.fixedOf, x, z]

/-- The job of a label under which someone has sent stays as it is. -/
theorem Still.job (st : Still W V y W' V' y') (k : Kept C N W V y) (h : Sent W.book j l) {r} (hr : W.book.At l.attempt.1 r) :
    jobOf key W' V' y' r l = jobOf key W V y r l := by
  have hs := k.sound
  obtain ⟨ro, sta, r', tr, hj⟩ := k.sender h
  obtain rfl := hr.unique tr.1
  have pa := h.passed hs
  obtain ⟨t₁, t₂, t₃⟩ := st.tries _ ro
  obtain ⟨r', tr', -, pn, -⟩ := k.plans _ sta
  obtain rfl := hr.unique tr'.1
  obtain ⟨c₁, c₂, -⟩ := hs.carried hr (l := j) (by simp [pa]) (Request.carries_nonce tr.2.1 tr.2.2)
  have n₀ := st.named none (k.named j _ pa).2
  have n₁ := st.named _ (k.named j _ pa).1
  have n₂ := st.named _ (k.named j _ c₁).1
  have v₁ := st.nonces _ c₂
  have mk : (W'.setting r l).marks = (W.setting r l).marks := by
    cases l with
    | release a v => exact congrArg (Option.getD · _) (st.marks a v (k.marks a j v h))
    | _ => rfl
  simp only [Desk.setting] at mk
  simp only [Item.batch_nonce] at n₂
  by_cases hm : l.Masks (p := p)
  · obtain ⟨v, o, e⟩ := h.kit hs hm
    obtain ⟨-, -, -, -, r', -, -, f⟩ := hs.opens _ _ j v o
    have n₃ := st.named _ (k.named j _ (f rfl).1.1).1
    have v₂ := st.kits _ (k.kits _ j v o)
    simp only [Item.batch_kit, e] at n₃ v₂
    simp only [jobOf, if_pos hm, Desk.setting, Desk.holds, t₁, t₂, t₃, pn, n₀, n₁, n₂, n₃, v₁, v₂, mk]
  · simp only [jobOf, if_neg hm, Desk.setting, Desk.holds, t₁, t₂, t₃, pn, n₀, n₁, n₂, v₁, mk]

theorem jobOf_crew (r : Request p) : (jobOf key W V y r l).setting.crew = r.crew := by
  simp only [jobOf]; split_ifs <;> rfl
theorem jobOf_lead (r : Request p) : (jobOf key W V y r l).setting.lead = W.lead l.attempt := by
  simp only [jobOf]; split_ifs <;> rfl

variable {round : Option Name} {sends : Option (p.Party × Label)}
theorem Matches.unfixed (m : Matches key W V y Bd) (ch : Change W.book W'.book round sends) {a} (h : round = some a) : Bd.fixed a = none := by
  rw [m.fixed, if_neg (ch.new a h).1]
theorem Matches.fixed_after (m : Matches key W V y Bd) (st : Still W V y W' V' y') (ch : Change W.book W'.book round sends) (a : Name) :
    (afterFix key W' V' Bd round).fixed a = if a ∈ W'.book.rounded then some (fixedOf key W' V' a) else none := by
  by_cases e : round = some a
  · subst e; rw [if_pos ((ch.rounded a).2 (.inr rfl))]; simp [afterFix]
  · have : (afterFix key W' V' Bd round).fixed a = Bd.fixed a := by
      cases round with
      | none => rfl
      | some a' => exact update_of_ne (fun x => e (by rw [x])) ..
    rw [this, m.fixed]
    by_cases x : a ∈ W.book.rounded
    · rw [if_pos x, if_pos ((ch.rounded a).2 (.inl x)), st.fixedOf x]
    · rw [if_neg x, if_neg fun z => ((ch.rounded a).1 z).elim x e]
theorem afterFix_notes : (afterFix key W V Bd round).toNotes = Bd.toNotes := by cases round <;> rfl
theorem afterFix_jobs : (afterFix key W V Bd round).jobs = Bd.jobs := by cases round <;> rfl
theorem Matches.old_job (m : Matches key W V y Bd) (k : Kept C N W V y) (st : Still W V y W' V' y')
    (ch : Change W.book W'.book round sends) {J} (h : Bd.jobs l = some J) :
    ∃ j r, Sent W'.book j l ∧ W'.book.At l.attempt.1 r ∧ J = jobOf key W' V' y' r l := by
  obtain ⟨j, r, a, b, c⟩ := m.jobs l J h
  exact ⟨j, r, (ch.sent j l).2 (.inl a), st.requests _ _ b, c.trans (st.job k a b).symm⟩

/-- A step with no message. -/
theorem Matches.quiet (m : Matches key W V y Bd) (k : Kept C N W V y) (st : Still W V y W' V' y') (ch : Change W.book W'.book round none) :
    Matches key W' V' y' (afterFix key W' V' Bd round) where
  fixed := m.fixed_after st ch
  who l j := by
    rw [show (afterFix key W' V' Bd round).who = Bd.who from congrArg Notes.who afterFix_notes, m.who, ch.sent]; simp
  jobs l J h := m.old_job k st ch (afterFix_jobs (key := key) (W := W') (V := V') (round := round) ▸ h)
/-- A step with a message rounds nothing. The board allows the message, and follows the desk after it. -/
theorem Matches.send (m : Matches key W V y Bd) (k : Kept C N W V y) (k' : Kept C N W' V' y') (st : Still W V y W' V' y')
    (ch : Change W.book W'.book round (some (j, l))) : round = none ∧ ∃ r, W'.book.At l.attempt.1 r ∧
      Bd.Allows C (.send j l (jobOf key W' V' y' r l)) ∧ ∀ M : Notes R, M.who = update Bd.who l (insert j (Bd.who l)) →
        Matches key W' V' y' { Bd with toNotes := M, jobs := update Bd.jobs l (some (jobOf key W' V' y' r l)) } := by
  obtain rfl : round = none := by
    cases round with
    | none => rfl
    | some a => exact nomatch (ch.new a rfl).2
  have now : Sent W'.book j l := (ch.sent j l).2 (.inr rfl)
  obtain ⟨ro, -, r, tr, hj⟩ := k'.sender now
  have fx := m.fixed_after st ch
  refine ⟨rfl, r, tr.1, ⟨by rw [jobOf_crew]; exact hj, fun e => ch.once j l rfl ((m.who l j).1 e), (fx _).trans (if_pos ro),
    jobOf_lead r, ?_⟩, fun M hM => ⟨fx, fun l' j' => ?_, fun l' J h => ?_⟩⟩
  · cases e : Bd.jobs l with
    | none => exact .inl rfl
    | some J =>
      obtain ⟨-, r', -, b, c⟩ := m.old_job k st ch e
      rw [c, b.unique tr.1]; exact .inr rfl
  · show j' ∈ M.who l' ↔ _
    rw [hM, ch.sent]
    by_cases e : l' = l
    · subst e; rw [update_self, mem_insert, m.who]; simp [or_comm, eq_comm]
    · rw [update_of_ne e, m.who]; simp [Ne.symm e]
  · by_cases e : l' = l
    · subst e
      obtain rfl : jobOf key W' V' y' r l' = J := by simpa using h
      exact ⟨j, r, now, tr.1, rfl⟩
    · exact m.old_job k st ch (by simpa [e] using h)
/-- The weights wait for the same event on the desk and on the board. -/
theorem Matches.answers (m : Matches key W V y Bd) (z : Hash R) : Bd.Allows C (.hash z) ↔ W.Answers z := by
  cases z with
  | weights a v => show Bd.fixed a ≠ none ↔ a ∈ W.book.rounded; rw [m.fixed]; split_ifs with h <;> simp [h]
  | _ => rfl
theorem Matches.first : Matches key ({} : Desk R) {} 0 {} := ⟨fun _ => by simp, fun l j => by cases l <;> simp [Sent], fun _ _ => nofun⟩

end MoulinCores.Wire.Outer
