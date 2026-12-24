import MoulinCores.Proof.Wire.Ends.Sem

/-! # The last board and the translator make up one message and give one answer to Check -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer Reader
open Relay (Known All)
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {N : Counts} {key : Key} {W : Desk R}
  {V : Vault p} {y : Name → p.Party → Vec 5 Fq} {q : Request p} {j : p.Party} {l : Label R}

theorem job_at (h : Masks l) : jobOf key W V y q l = jobAt key W V y (W.crew q l) l.attempt (q.nonce l.attempt.2) l.kit := if_pos h
theorem job_named (h : Masks l) : (jobOf key W V y q l).named = W.points l.attempt (q.nonce l.attempt.2) l.kit := by rw [job_at h]; rfl
theorem job_low (c : Chal) : (jobOf key W V y q l).base.low c = V.low key l.attempt c := by
  simp only [Wire.Job.low, Job.base, jobOf_fixed]; rfl
theorem job_arc : (jobOf key W V y q l).fixed.arc = (V.tries l.attempt).arc := by rw [jobOf_fixed]; rfl
theorem job_lead : (jobOf key W V y q l).fixed.lead = W.lead l.attempt := by rw [jobOf_fixed]; rfl
theorem Held.plan (k : Held C N W V y) {a} (ro : a ∈ W.book.rounded) (hq : W.book.At a.1 q) :
    (V.tries a).plan.nonce = q.nonce a.2 ∧ modq (V.tries a).noise.1 = ∑ j ∈ q.honest C, y a j := by
  obtain ⟨r, tr, -, e₁, -, e₂⟩ := k.kept.plans a (k.kept.started ro)
  obtain rfl := Book.At.unique (B := W.book) tr.1 hq
  exact ⟨e₁, e₂.trans (by rw [k.kept.full a ro r hq])⟩
theorem job_masked (k : Held C N W V y) (ro : l.attempt ∈ W.book.rounded) (hq : W.book.At l.attempt.1 q) (h : Masks l) {v : View}
    (hv : l.kit = v.kit) : (jobOf key W V y q l).base.masked v.chal = V.masked key l.attempt v := by
  simp only [Wire.Job.masked, job_at h, Job.base, jobAt, fixedOf, Vault.masked, statistic, hv, (k.plan ro hq).1]
theorem job_verdict (k : Held C N W V y) {a v e} (h : W.book.releases a j = some v) (hq : W.book.At a.1 q) :
    (jobOf key W V y q (.answer a v e)).base.verdict C v =
      if (V.kits v.kit).Passes p.k v.mask then some (modq ((V.tries a).noise.1 + scale v.chal key.2.1)) else none := by
  have now : Sent W.book j (down (R := R) (.answer a v e)) := h
  have c : ((jobOf key W V y q (.answer a v e)).base.cell.val : ℤ) = (V.kits v.kit).cell := by
    rw [job_at (l := .answer a v e) trivial]; exact congrArg Nat.cast (Nat.mod_eq_of_lt (cell_lt _))
  have s : p.signers (jobOf key W V y q (.answer a v e)).base.setting.crew = p.signers q.crew :=
    (congrArg p.signers (jobOf_crew q)).trans (k.signers now hq)
  rw [Wire.Job.verdict, c, s, modq_add, modq_scale, (k.plan (a := a) (k.sender now hq).1 hq).2, job_at (l := .answer a v e) trivial]
  exact if_congr Iff.rfl rfl rfl
theorem masked_cut (a : Name) (v : View) : V.masked key a (v.cut p p.last) = V.masked key a v := by
  simp only [Vault.masked, View.cut_kit, View.cut_chal]

/-- When all honest signers have opened the last stage on one view, the top and the low part have shown. -/
theorem known_last (ok : p.Ok) {B : Book p} {arc low mask} (k : Known C key B V arc low mask) (hs : B.Sound C) {a r v} (hr : B.At a.1 r)
    (h : All C B (p.signers r.crew) (.stage a p.last v)) : arc a = (V.tries a).arc ∧ low a = V.low key a v.chal :=
  ⟨k.settled a r v.msg hr fun l hl => (hs.opens a _ l v (h l hl)).2.1, funext fun i => k.read a r i (v.cut p _) hr fun l hl =>
    (hs.opens a _ l v (h l (opener_honest ok hl))).2.2.2.1 _ (ok.stages _)⟩

theorem notes_same (J : Job R) (M : Notes R) (l : Label R) :
    (J.notes M l).who = M.who ∧ (J.notes M l).sent = M.sent ∧ (J.notes M l).set = M.set := by cases l <;> exact ⟨rfl, rfl, rfl⟩
theorem known_low {m m' : Named R} (c a s v O) (e₁ : m.holds.point = m'.holds.point) (e₂ : m.holds.s₂ = m'.holds.s₂) :
    (known panel C C' c m (.stage a s v) O).1 = (known panel C C' c m' (.stage a s v) O).1 := by
  simp only [known, Prod.fst_sum, term, Rings.weighted, Rings.Outputs.zip, Rings.Outputs.low, e₁, e₂]
theorem known_top {m m' : Named R} (c a msg O) (e₁ : m.holds.top = m'.holds.top) :
    known panel C C' c m (.top a msg) O = known panel C C' c m' (.top a msg) O := by
  simp only [known, term, Rings.weighted, Rings.Outputs.zip, e₁]

/-- At the last Answer the two sides agree on whether `D` and `e` are true. -/
theorem opens_eq (ok : p.Ok) (hC : #C ≤ p.f) (h : Held C N W V y) {M M' : Notes R} {a v e} (now : W.book.releases a j = some v)
    (hq : W.book.At a.1 q) (sent : M.sent = M'.sent) (k : Known C key W.book V M'.arc M'.low M'.mask)
    (all : All C W.book (p.signers q.crew) (.release a v)) (c m x) :
    opensOf panel C C' c m ((jobOf key W V y q (.answer a v e)).notes M (.answer a v e)) x (.answer a v e) =
      opensOf panel C C' c m M' x (.answer a v e) := by
  have ro := (h.sender (l := .answer a v e) now hq).1
  have z := (k.released ok hC h.sound hq all).2.2
  simp only [opensOf, Notes.opening, Job.notes, update_self, job_masked h (l := .answer a v e) ro hq trivial rfl, sent, z, Label.attempt]

/-- The two rules for the message agree. -/
theorem msg_eq (ok : p.Ok) (hC : #C ≤ p.f) (h : Held C N W V y) {M M' : Notes R} (now : Sent W.book j (down l)) (hq : W.book.At l.attempt.1 q)
    (who : M.who = M'.who) (sent : M.sent = M'.sent) (k : Known C key W.book V M'.arc M'.low M'.mask)
    (all : ∀ O, (O \ C).erase j ⊆ M'.who l → All C W.book O (down l))
    (top : ∀ a m, l = .top a m → ∀ i, j ∈ p.openers q.crew (p.slot i) → All C W.book (p.openers q.crew (p.slot i)) (.top a m) →
      M'.arc a i = (V.tries a).arc i) : let J := jobOf key W V y q l
    msgOf panel C C' J.crew J.fixed.lead J.named (J.notes M l) j l =
      msgOf panel C C' (W.crew q l) (W.lead l.attempt) (W.points l.attempt (q.nonce l.attempt.2) l.kit) M' j l := by
  intro J
  funext d ξ u
  have w : (J.notes M l).who = M'.who := (notes_same ..).1.trans who
  have s : (J.notes M l).sent = M'.sent := (notes_same ..).2.1.trans sent
  have ro := (h.sender now hq).1
  simp only [msgOf, w, s, J, jobOf_crew, job_lead]
  cases l with
  | top a m =>
    funext e
    rw [show W.crew q (.top a m) = q.crew from rfl]
    simp only [Label.hide, Label.gather]
    refine ite_congr rfl (fun h₁ => ?_) fun _ => rfl
    by_cases h₂ : (p.openers q.crew (p.slot e.1) \ C).erase j ⊆ M'.who (.top a m)
    · have := top a m rfl e.1 h₁ (all _ h₂)
      rw [if_pos h₂, if_pos h₂, known_top (m' := W.points a (q.nonce a.2) 0) _ _ _ _ (by rw [jobOf]; split_ifs <;> rfl)]
      simp only [Notes.total, Job.notes, update_self, Pi.sub_apply, Rings.digitsOf, this, job_arc, Label.attempt, Label.kit]
    · rw [if_neg h₂, if_neg h₂]
  | stage a t v =>
    rw [show W.crew q (.stage a t v) = q.crew from rfl]
    simp only [Label.hide, Label.gather]
    refine Prod.ext (funext fun i => ite_congr rfl (fun h₁ => ?_) fun _ => rfl) (ite_congr rfl (fun h₁ => ?_) fun _ => rfl)
    · by_cases h₂ : (p.openers q.crew (p.slot i) \ C).erase j ⊆ M'.who (.stage a t v)
      · obtain ⟨rfl, -⟩ := h₁
        have := k.read a q i v hq (all _ h₂)
        rw [if_pos h₂, if_pos h₂]
        simp only [Notes.total, Job.notes, update_self, Prod.fst_sub, Pi.sub_apply, this, job_low, Label.attempt]
        rw [known_low (m' := W.points a (q.nonce a.2) v.kit) _ _ _ _ _ (by rw [jobOf]; split_ifs <;> rfl) (by rw [jobOf]; split_ifs <;> rfl)]
        rfl
      · rw [if_neg h₂, if_neg h₂]
    · subst h₁
      by_cases h₂ : (p.signers q.crew \ C).erase j ⊆ M'.who (.stage a p.last v)
      · obtain ⟨z₁, z₂⟩ := known_last ok k h.sound hq (all _ h₂)
        have z₃ : M'.mask a = V.masked key a v := k.masked a q v hq (all _ h₂)
        replace z₁ : M'.arc a = (V.tries a).arc := z₁
        replace z₂ : M'.low a = V.low key a v.chal := z₂
        simp only [if_pos h₂, Notes.total, Job.notes, update_self, z₁, z₂, z₃, job_low, job_arc,
          job_masked h (l := .stage a p.last v) ro hq rfl rfl, job_named (l := .stage a p.last v) rfl, Label.attempt, Label.kit]
      · simp only [if_neg h₂]
  | «open» a v => rfl
  | answer a v e =>
    simp only [Label.gather, job_named (l := .answer a v e) trivial]
    by_cases c : (p.signers (W.crew q (.answer a v e)) \ C).erase j ⊆ M'.who (.answer a v e)
    · have al := all _ c
      rw [h.signers now hq] at al
      rw [opens_eq ok hC h now hq sent k al]
      rfl
    · simp only [if_neg c]

/-- The two tests agree, and outside `C⁺` *true* means true values. -/
theorem check_eq (ok : p.Ok) (h : Held C N W V y) {Bd : Record R} {M M' : Notes R} (m : Follows key W V y Bd M.who) {a v v₀ t}
    (hv : W.book.opens a p.last j = some v₀) (e₁ : v.chal = v₀.chal) (e₂ : v.kit = v₀.kit) (who : M.who = M'.who) (sent : M.sent = M'.sent)
    (k : Known C key W.book V M'.arc M'.low M'.mask) :
    ((∃ v₀ J, Bd.last a j = some v₀ ∧ Bd.jobs (.stage a p.last v₀) = some J ∧
        (J.notes M (.stage a p.last v₀)).Checks panel C C' J.crew J.fixed.lead J.named a j v₀ v t) ↔ okOf panel C C' W M' W.book t a j v) ∧
      (okOf panel C C' W M' W.book t a j v → j ∉ C' → v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal) := by
  have now : Sent W.book j (down (R := R) (.stage a p.last v₀)) := hv
  obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (m.filed _ j ((m.sent (.stage a p.last v₀) j trivial).2 now))
  obtain ⟨-, r, -, hr, rfl⟩ := m.jobs _ J hJ
  have kn (c : p.signers r.crew \ C ⊆ M'.who (.stage a p.last v₀)) := known_last (a := a) ok k h.sound hr fun i hi =>
    (m.sent (.stage a p.last v₀) i trivial).1 (who ▸ c hi)
  have o : okOf panel C C' W M' W.book t a j v ↔ M'.Checks panel C C' r.crew (W.lead a) (W.points a (r.nonce a.2) v.kit) a j v₀ v t :=
    ⟨fun ⟨r', w, a₁, a₂, a₃⟩ => by
      obtain rfl := Book.At.unique (B := W.book) a₁ hr
      obtain rfl := Option.some.inj (a₂.symm.trans hv)
      exact a₃, fun z => ⟨r, v₀, hr, hv, z⟩⟩
  rw [o]
  refine ⟨⟨fun ⟨w, J, a₁, a₂, a₃⟩ => ?_, fun z => ⟨v₀, _, (m.last a j).trans hv, hJ, ?_⟩⟩, fun z n => ?_⟩
  · obtain rfl := Option.some.inj (a₁.symm.trans ((m.last a j).trans hv))
    obtain rfl := Option.some.inj (a₂.symm.trans hJ)
    simp only [Notes.Checks, Job.notes, update_self, who, sent, jobOf_crew, job_named (l := .stage a p.last w) rfl, job_arc, job_low,
      job_lead, Label.attempt, Label.kit, Desk.crew] at a₃
    obtain ⟨z₁, z₂⟩ := kn a₃.1
    simp only [Notes.Checks, z₁, z₂, e₂]
    exact a₃
  · obtain ⟨z₁, z₂⟩ := kn z.1
    simp only [Notes.Checks, Job.notes, update_self, who, sent, jobOf_crew, job_named (l := .stage a p.last v₀) rfl, job_arc, job_low,
      job_lead, Label.attempt, Label.kit, Desk.crew]
    simp only [Notes.Checks, z₁, z₂, e₂] at z
    exact z
  · obtain ⟨z₁, z₂⟩ := kn z.1
    have u := z.2
    rw [if_neg n] at u
    exact ⟨z₁ ▸ u.1, by rw [e₁, ← z₂]; exact u.2.1⟩

def Agrees (B B' : Book p) : Prop := ∀ a, B'.agreed a = B.agreed a ∨ ∃ j v, B.phase j a = some (.releasing, v)
/-- A step changes the agreed view of an attempt only at a Release. -/
theorem agreed_stays {B : Book p} (x : Call p) : Outer.Ends (fun o => Agrees B o.2) (Book.step C N x B) := by
  cases x with
  | key => simp only [Book.step, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]; exact ⟨fun _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩
  | propose | restart => exact fun _ => .inl rfl
  | drop j z => simp only [Book.step, Outer.Ends.pure_iff]; split <;> exact fun _ => .inl rfl
  | act n x =>
    simp only [Book.step]
    split
    swap
    · exact fun _ => .inl rfl
    cases x with
    | join | fail | pass | spoil =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff]
      exact ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩
    | nonce | kit | block | start | enter | round | showBlock | showDither =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ _ _ => .inl rfl, fun _ _ => .inl rfl⟩
    | top =>
      simp only [Book.act, ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
      exact ⟨fun _ => ⟨fun _ _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩, fun _ _ => .inl rfl⟩
    | hear =>
      simp only [Book.act]
      split
      · simp only [challengeOf, digest, Outer.Ends.seq_iff, ends_hash, Outer.Ends.pure_iff]
        intro _ _ _ o
        split_ifs <;> exact fun _ => .inl rfl
      · exact fun _ => .inl rfl
    | «open» =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        exact ⟨fun _ _ => ⟨fun _ _ _ _ => .inl rfl, fun _ _ => .inl rfl⟩, fun _ _ => .inl rfl⟩
      · exact fun _ => .inl rfl
    | tell =>
      simp only [Book.act]
      split
      · simp only [Outer.Ends.pure_iff]
        split_ifs <;> exact fun _ => .inl rfl
      · exact fun _ => .inl rfl
    | release i j =>
      simp only [Book.act]
      split
      · next v e =>
        simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, Outer.Ends.seq_iff, ends_vault]
        refine ⟨fun c => ⟨fun _ t => ?_, fun _ _ => .inl rfl⟩, fun _ _ => .inl rfl⟩
        show Agrees _ _
        intro a
        by_cases x : a = (n, i)
        · exact .inr ⟨j, v, x ▸ e⟩
        · split_ifs
          · exact .inl (update_of_ne x ..)
          · exact .inl rfl
      · exact fun _ => .inl rfl
    | ask =>
      simp only [Book.act]
      split
      · simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.pure_iff, ends_vault]
        exact ⟨fun _ _ _ => .inl rfl, fun _ _ => .inl rfl⟩
      · exact fun _ => .inl rfl
    | close => exact fun _ => .inl rfl

end MoulinCores.Wire.First.Ends
