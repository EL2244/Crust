import Gyre.Async.Proof.Runs.RunNet

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

section Arrivals

structure Arr (P A : Type) where
  rpid : ℕ
  idx : ℕ
  q : P
  fr : Frame P A

def Arr.adds (a : Arr P A) (pid : ℕ) : List (Fact P A) := if a.rpid = pid then [.got a.fr.sid a.fr.src a.fr.pay] else []

structure ArrOk (c : Ctx K A P) (σ : State P A) (a : Arr P A) : Prop where
  recv : ∃ x sh, σ.running a.rpid = some x ∧ c.live x a.fr.sid = some (a.fr.dst, sh) ∧
    x.frame a.fr.sid a.fr.src a.fr.pay.name = none ∧ ∃ ev, σ.net[a.idx]? = some ev ∧ ev.x = (x.party, .frame a.fr) ∧
    ev.p = a.q
  src : a.fr.src ≠ a.fr.dst
  party : a.fr.sid.party a.fr.src = some a.q
  lives : a.fr.sid.life a.fr.src = some a.fr.srcLife ∧ a.fr.sid.life a.fr.dst = some a.fr.dstLife
  stmt : ∀ st, a.fr.pay ≠ .stmt st
  deal : a.fr.pay.dealerHd = none

theorem arrOk_after {σ σ1 : State P A} {a a' : Arr P A} (h : ArrOk c σ a')
    (h1 : ∀ pid, σ1.running pid = (σ.running pid).map (addMem (a.adds pid))) (hn : σ1.net = σ.net)
    (hr : (a.rpid, a.fr.sid, a.fr.src, a.fr.pay.name) ≠ (a'.rpid, a'.fr.sid, a'.fr.src, a'.fr.pay.name)) :
    ArrOk c σ1 a' := by
  have hj : ∀ pid, ∀ y ∈ a.adds pid, ∀ s j sh, y ≠ .joined s j sh := by
    intro pid y hy s j sh e
    unfold Arr.adds at hy
    split at hy
    · rw [List.mem_singleton] at hy
      subst hy
      cases e
    · simp at hy
  obtain ⟨x, sh, hx, hlive, hfirst, ev, hnet, hto, hp⟩ := h.recv
  refine ⟨⟨addMem (a.adds a'.rpid) x, sh, by rw [h1, hx]; rfl, by rw [live_addMem (hj _)]; exact hlive, ?_, ev,
    by rw [hn]; exact hnet, by rw [hto]; rfl, hp⟩, h.src, h.party, h.lives, h.stmt, h.deal⟩
  refine frame_addMem_none hfirst fun pay hpay => ?_
  unfold Arr.adds at hpay
  split at hpay
  · rename_i e1
    rw [List.mem_singleton] at hpay
    obtain ⟨e2, e3, e4⟩ := Fact.got.inj hpay
    intro hnm
    exact hr (by rw [e1, e2, e3, ← e4, hnm])
  · simp at hpay

end Arrivals

section Deals

theorem arrive_deal_frame {σ : State P A} {pid idx : ℕ} {x : Proc P A} {fr : Frame P A} {ev : Ev P (P × Msg P A)}
    {sh : Share A} {H : Header P A} {key item : List A} (hx : σ.running pid = some x) (hnet : σ.net[idx]? = some ev)
    (hto : ev.x = (x.party, .frame fr)) (hpay : fr.pay = .deal H key item)
    (hlive : c.live x fr.sid = some (fr.dst, sh)) (hsrc : fr.src ≠ fr.dst) (hparty : fr.sid.party fr.src = some ev.p)
    (hlives : fr.sid.life fr.src = some fr.srcLife ∧ fr.sid.life fr.dst = some fr.dstLife)
    (hframe : x.frame fr.sid fr.src fr.pay.name = none) (hhd : x.firstHd fr.sid H.b fr.src = none) :
    c.step Faults.none (.arrive pid idx) σ =
      some (σ.add pid x { facts := [.first fr.sid fr.src H, .got fr.sid fr.src fr.pay] }) := by
  rw [step_arrive hx hnet (by rw [hto])]
  congr 2
  rw [hto]
  simp only [Ctx.take, Ctx.takeFrame, hlive, Option.any_some, hparty, hlives, Faults.none, Bool.false_or,
    decide_true, Bool.true_and, ne_eq, hsrc, not_false_eq_true, and_self]
  rcases fr with ⟨sid, src, srcLife, dst, dstLife, pay⟩
  simp only at hpay hframe hhd ⊢
  subst hpay
  simp [hframe, hhd, Pay.dealerHd]

structure DJob (P A : Type) where
  spid : ℕ
  rpid : ℕ
  s : Sid P A
  j : ℕ
  l : ℕ
  H : Header P A
  key : List A
  item : List A

def DJob.pay (jb : DJob P A) : Pay P A := .deal jb.H jb.key jb.item

def DJob.fr (jb : DJob P A) : Frame P A := ⟨jb.s, jb.j, (jb.s.life jb.j).getD 0, jb.l, (jb.s.life jb.l).getD 0, jb.pay⟩

def DJob.adds (jb : DJob P A) (pid : ℕ) : List (Fact P A) :=
  (if jb.rpid = pid then [.first jb.s jb.j jb.H, .got jb.s jb.j jb.pay] else []) ++
    (if jb.spid = pid then [.sent jb.s jb.l jb.pay] else [])

structure DJobOk (c : Ctx K A P) (σ : State P A) (jb : DJob P A) : Prop where
  ne : jb.spid ≠ jb.rpid
  positions : jb.j ≠ jb.l
  sender : ∃ x, σ.running jb.spid = some x ∧ (∃ sh, c.live x jb.s = some (jb.j, sh)) ∧
    x.has (.made jb.s jb.l jb.pay) = true ∧ x.has (.sent jb.s jb.l jb.pay) = false ∧ x.frames jb.s jb.l ≠ [] ∧
    jb.s.party jb.j = some x.party
  receiver : ∃ x, σ.running jb.rpid = some x ∧ (∃ sh, c.live x jb.s = some (jb.l, sh)) ∧
    jb.s.party jb.l = some x.party ∧ x.frame jb.s jb.j jb.pay.name = none ∧ x.firstHd jb.s jb.H.b jb.j = none
  lives : (∃ v, jb.s.life jb.j = some v) ∧ ∃ v, jb.s.life jb.l = some v

theorem firstHd_addMem_none {ys : List (Fact P A)} {x : Proc P A} {s : Sid P A} {b i : ℕ}
    (hx : x.firstHd s b i = none) (hy : ∀ H, Fact.first s i H ∈ ys → H.b ≠ b) :
    (addMem ys x).firstHd s b i = none := by
  unfold Proc.firstHd at *
  simp only [addMem, List.findSome?_append, hx, Option.or_none]
  rw [List.findSome?_eq_none_iff]
  intro y hmem
  cases y <;> try rfl
  rename_i s' i' H
  show (if s' = s ∧ i' = i ∧ H.b = b then some H else none) = none
  split_ifs with e
  · obtain ⟨rfl, rfl, hb⟩ := e
    exact absurd hb (hy H hmem)
  · rfl

theorem dadds_cases {jb : DJob P A} {pid : ℕ} {y : Fact P A} (hy : y ∈ jb.adds pid) :
    (jb.rpid = pid ∧ (y = .first jb.s jb.j jb.H ∨ y = .got jb.s jb.j jb.pay)) ∨
      (jb.spid = pid ∧ y = .sent jb.s jb.l jb.pay) := by
  unfold DJob.adds at hy
  rcases List.mem_append.1 hy with h | h
  · split at h
    · exact .inl ⟨by assumption, by simpa using h⟩
    · simp at h
  · split at h
    · exact .inr ⟨by assumption, List.mem_singleton.1 h⟩
    · simp at h

theorem dJobOk_after {σ σ1 : State P A} {jb jb' : DJob P A} (h : DJobOk c σ jb')
    (h1 : ∀ pid, σ1.running pid = (σ.running pid).map (addMem (jb.adds pid)))
    (hs : (jb.spid, jb.s, jb.l, jb.pay) ≠ (jb'.spid, jb'.s, jb'.l, jb'.pay))
    (hr : (jb.rpid, jb.s, jb.j, jb.pay.name) ≠ (jb'.rpid, jb'.s, jb'.j, jb'.pay.name)) : DJobOk c σ1 jb' := by
  have hj : ∀ pid, ∀ y ∈ jb.adds pid, ∀ s j sh, y ≠ .joined s j sh := by
    intro pid y hy s j sh e
    rcases dadds_cases hy with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> cases e
  obtain ⟨xs, hxs, ⟨shs, hls⟩, hmade, hsent, hgreet, hps⟩ := h.sender
  obtain ⟨xr, hxr, ⟨shr, hlr⟩, hpr, hframe, hhd⟩ := h.receiver
  refine ⟨h.ne, h.positions, ⟨addMem (jb.adds jb'.spid) xs, by rw [h1, hxs]; rfl, ⟨shs, by rw [live_addMem (hj _)]; exact hls⟩,
    by rw [has_addMem, hmade, Bool.or_true], ?_, ?_, hps⟩,
    ⟨addMem (jb.adds jb'.rpid) xr, by rw [h1, hxr]; rfl, ⟨shr, by rw [live_addMem (hj _)]; exact hlr⟩, hpr, ?_, ?_⟩,
    h.lives⟩
  · rw [has_addMem, hsent, Bool.or_false, decide_eq_false_iff_not]
    intro hm
    rcases dadds_cases hm with ⟨-, e | e⟩ | ⟨e1, e⟩
    · cases e
    · cases e
    · obtain ⟨e2, e3, e4⟩ := Fact.sent.inj e
      exact hs (by rw [e1, e2, e3, e4])
  · rw [frames_addMem]
    intro e
    exact hgreet (List.append_eq_nil_iff.1 e).2
  · refine frame_addMem_none hframe fun pay hp => ?_
    rcases dadds_cases hp with ⟨e1, e | e⟩ | ⟨-, e⟩
    · cases e
    · obtain ⟨e2, e3, e4⟩ := Fact.got.inj e
      intro hn
      exact hr (by rw [e1, ← e2, ← e3, ← e4, hn])
    · cases e
  · refine firstHd_addMem_none hhd fun H hH => ?_
    rcases dadds_cases hH with ⟨e1, e | e⟩ | ⟨-, e⟩
    · obtain ⟨e2, e3, e4⟩ := Fact.first.inj e
      intro hb
      apply hr
      rw [e1, ← e2, ← e3]
      simp [DJob.pay, Pay.name, ← e4, hb]
    · cases e
    · cases e

end Deals

end JoinRun
end Gyre.Async
