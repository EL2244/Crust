import MoulinCores.Proof.Wire.Relay.Known

/-! # The last board and the translator make up one message -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Finset Function Classical Outer Reader
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {N : Counts} {key : Key} {W W' : Desk R} {V V' : Vault p}
  {y y' : Name → p.Party → Vec 5 Fq} {q : Request p} {j : p.Party}

theorem frame {round sends} (k : Kept C N W V y) (st : Still W V y W' V' y') (ch : Change W.book W'.book round sends) :
    Frame key W.book V W'.book V' sends where
  requests := st.requests
  rounded a h := (ch.rounded a).2 (.inl h)
  sent := ch.sent
  tries a h := (st.tries a h).1
  sender j l h := let ⟨x, _, r, z, _⟩ := k.sender h; ⟨x, r, z.1⟩
  masked a j w h := by
    obtain ⟨ro, sta, r, tr, -⟩ := k.sender h
    obtain ⟨r', tr', -, pn, -⟩ := k.plans _ sta
    obtain rfl := tr.1.unique tr'.1
    have pa := h.passed k.sound
    have c := (k.sound.carried tr.1 (l := j) (by rw [pa]; simp) (Request.carries_nonce tr.2.1 tr.2.2)).2.1
    have e : (V.tries a).plan.nonce = r.nonce a.2 := pn
    simp only [Vault.masked, (st.tries a ro).1, e, st.nonces (r.nonce a.2) c, st.kits _ (k.kits a j w h)]

theorem job_low (l : Label) (c : Chal) : (jobOf key W V y q l).low c = V.low key l.attempt c := rfl
theorem job_masked {l : Label} (h : l.Masks (p := p)) {v : View} (hv : l.kit = v.kit) :
    (jobOf key W V y q l).masked v.chal = V.masked key l.attempt v := by
  simp only [Job.masked, jobOf, if_pos h, Vault.masked, statistic, hv]
theorem job_setting {l : Label} (h : l.Masks (p := p)) : (jobOf key W V y q l).setting = W.setting q l := if_pos h
theorem job_marks (l : Label) : (jobOf key W V y q l).setting.marks = (W.setting q l).marks := by
  simp only [jobOf]; split_ifs <;> rfl
theorem cell_lt (κ : Kit) : κ.cell < 64 := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by norm_num))
theorem job_verdict (k : Kept C N W V y) {a v} (ro : a ∈ W.book.rounded) (hq : W.book.At a.1 q) :
    (jobOf key W V y q (.release a v)).verdict C v =
      if (V.kits v.kit).Passes p.k v.mask then some (modq ((V.tries a).noise.1 + scale v.chal key.2.1)) else none := by
  obtain ⟨s, i⟩ := k.inv
  obtain ⟨r, -, -, -, -, e⟩ := k.plans a (i.linked.rounded ro)
  rw [k.full a ro q hq] at e
  have c : ((jobOf key W V y q (.release a v)).cell.val : ℤ) = (V.kits v.kit).cell :=
    congrArg Nat.cast ((congrArg Fin.val (if_pos trivial)).trans (Nat.mod_eq_of_lt (cell_lt _)))
  rw [Job.verdict, c, jobOf_crew, modq_add, modq_scale, e]
  exact if_congr Iff.rfl rfl rfl

/-- The two rules for the message agree. -/
theorem msg_eq (ok : p.Ok) (hC : #C ≤ p.f) (hs : W.book.Sound C) {M M' : Notes R} {l : Label} (hq : W.book.At l.attempt.1 q) (who : M.who = M'.who)
    (sent : M.sent = M'.sent) (k : Known C key W.book V M'.arc M'.low M'.mask)
    (all : ∀ O, (O \ C).erase j ⊆ M'.who l → All C W.book O l)
    (top : ∀ a m, l = .top a m → ∀ i, j ∈ p.openers q.crew (p.slot i) → All C W.book (p.openers q.crew (p.slot i)) l →
      M'.arc a i = (V.tries a).arc i) :
    msgOf C C' (jobOf key W V y q l).setting ((jobOf key W V y q l).notes M l) j l = msgOf C C' (W.setting q l) M' j l := by
  funext sχ u
  have w : ((jobOf key W V y q l).notes M l).who = M'.who := by cases l <;> exact who
  have s : ((jobOf key W V y q l).notes M l).sent = M'.sent := by cases l <;> exact sent
  simp only [msgOf, w, s, jobOf_crew]
  cases l with
  | top a m =>
    funext e
    simp only [Label.hide, Label.gather, show (W.setting q (.top a m)).crew = q.crew from rfl]
    split_ifs with h h'
    · have := top a m rfl e.1 h (all _ h')
      simp only [Notes.total, Job.notes, update_self, Pi.sub_apply, Finset.sum_apply, Rings.digitsOf, this,
        show (jobOf key W V y q (.top a m)).setting = _ from if_neg not_false]
      rfl
    · rfl
    · rfl
  | stage a t v =>
    simp only [Label.hide, Label.gather, show (W.setting q (.stage a t v)).crew = q.crew from rfl]
    refine Prod.ext (funext fun i => ?_) ?_ <;> dsimp only <;> split_ifs with h h' <;> try rfl
    · obtain ⟨rfl, -⟩ := h
      have := k.read a q i v hq (all _ h')
      simp only [Notes.total, Job.notes, update_self, Prod.fst_sub, Prod.fst_sum, Pi.sub_apply, Finset.sum_apply, this, job_low]
      congr 2
      refine sum_congr rfl fun i _ => ?_
      simp only [jobOf]; split_ifs <;> rfl
    · subst h
      have := k.masked a q v hq (all _ h')
      simp only [Notes.total, Job.notes, update_self, Prod.snd_sub, this, job_masked (l := .stage a p.last v) rfl rfl,
        job_setting (l := .stage a p.last v) rfl, Label.attempt]
  | release a v =>
    simp only [Label.gather, show (W.setting q (.release a v)).crew = q.crew from rfl, job_setting (l := .release a v) trivial]
    split_ifs with h
    · obtain ⟨x, x', z⟩ := k.released ok hC hs (a := a) hq (all _ h)
      simp only [Notes.total, Notes.opened, Job.notes, update_self, x, x', z, job_low, job_masked (l := .release a v) trivial rfl, Label.attempt,
        show (jobOf key W V _ q (.release a v)).fixed.arc = (V.tries a).arc from rfl]
    · rfl

end MoulinCores.Wire.Relay
