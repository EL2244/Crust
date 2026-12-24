import Gyre.Async.Proof.Runs.RunStep
import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def stepOfFact : Fact P A → Option (Sid P A × Step)
  | .used s st _ _ | .king s st _ | .opened s st _ | .proved s st .. | .proofEchoed s st .. | .proofHeld s st ..
  | .endsOn s st .. | .ends s st .. | .tookCheck s st .. | .took s st .. => some (s, st)
  | .digestEchoed dg | .digestHeld dg | .tookSums dg => some (dg.sid, dg.st)
  | .got s _ pay | .made s _ pay | .sent s _ pay => pay.name.2.1.map fun st => (s, st)
  | _ => none

def Fresh (x : Proc P A) (s : Sid P A) (st : Step) : Prop := ∀ y ∈ x.mem, stepOfFact y ≠ some (s, st)

theorem running_lt {σ : State P A} {pid : ℕ} {x : Proc P A} (hx : σ.running pid = some x) : pid < σ.procs.length := by
  unfold State.running at hx
  rcases h : σ.procs[pid]? with _ | z
  · simp [h] at hx
  · exact (List.getElem?_eq_some_iff.1 h).1

theorem had_add {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (hx : σ.running pid = some x) {y : Fact P A}
    (hy : y ∈ r.facts) : (σ.add pid x r).Had y := by
  have hlt : pid < σ.procs.length := by
    unfold State.running at hx
    rcases h : σ.procs[pid]? with _ | z
    · simp [h] at hx
    · exact (List.getElem?_eq_some_iff.1 h).1
  refine ⟨{ x with mem := r.facts ++ x.mem }, ?_, List.mem_append_left _ hy⟩
  simp only [State.add]
  exact List.mem_iff_getElem.2 ⟨pid, by simpa using hlt, by simp⟩

theorem had_add_inv {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (hx : σ.running pid = some x)
    {y : Fact P A} (h : (σ.add pid x r).Had y) : y ∈ r.facts ∨ σ.Had y := by
  obtain ⟨z, hz, hy⟩ := h
  simp only [State.add] at hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hlt : i < σ.procs.length := by simpa using hi
  by_cases e : i = pid
  · subst e
    have hxi : σ.procs[i] = x := by
      unfold State.running at hx
      rw [List.getElem?_eq_getElem hlt] at hx
      exact (Option.some.inj (Option.filter_eq_some_iff.1 hx).1)
    simp only [List.getElem_set_self] at hy
    rcases List.mem_append.1 hy with h | h
    · exact .inl h
    · exact .inr ⟨σ.procs[i], List.getElem_mem hlt, hxi ▸ h⟩
  · simp only [List.getElem_set_ne (Ne.symm e)] at hy
    exact .inr ⟨σ.procs[i], List.getElem_mem hlt, hy⟩

def loud : Fact P A → Bool
  | .echoed (.deal ..) | .tookSums _ | .tookCheck .. | .took .. => true
  | _ => false

theorem noLuck_add {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (hx : σ.running pid = some x)
    (hL : c.NoLuck σ) (hr : ∀ y ∈ r.facts, loud y = false) : c.NoLuck (σ.add pid x r) := by
  refine ⟨fun s b sts h => ?_, fun dg h => ?_, fun s st j pf h => ?_, fun s st j k Ds pf xs h => ?_⟩
  · rcases had_add_inv hx h with h | h
    · exact absurd (hr _ h) (by simp [loud])
    · exact hL.1 s b sts h
  · rcases had_add_inv hx h with h | h
    · exact absurd (hr _ h) (by simp [loud])
    · exact hL.2.1 dg h
  · rcases had_add_inv hx h with h | h
    · exact absurd (hr _ h) (by simp [loud])
    · exact hL.2.2.1 s st j pf h
  · rcases had_add_inv hx h with h | h
    · exact absurd (hr _ h) (by simp [loud])
    · exact hL.2.2.2 s st j k Ds pf xs h

theorem findSome_eq_of_unique {α β : Type} {l : List α} {f : α → Option β} {b : β} (hmem : ∃ a ∈ l, f a = some b)
    (huniq : ∀ a ∈ l, ∀ b', f a = some b' → b' = b) : l.findSome? f = some b := by
  induction l with
  | nil => obtain ⟨a, ha, -⟩ := hmem; simp at ha
  | cons a l ih =>
    rw [List.findSome?_cons]
    cases hfa : f a with
    | none =>
      simp only
      refine ih ?_ (fun a' ha' b' hb' => huniq a' (List.mem_cons_of_mem _ ha') b' hb')
      obtain ⟨a', ha', hb⟩ := hmem
      rcases List.mem_cons.1 ha' with rfl | h
      · rw [hfa] at hb; cases hb
      · exact ⟨a', h, hb⟩
    | some b' =>
      simp only
      rw [huniq a List.mem_cons_self b' hfa]

def Quiet (c : Ctx K A P) (y : Fact P A) : Prop :=
  loud y = false ∨ (∃ dg, y = .tookSums dg ∧ ¬ c.LuckySums dg) ∨
    (∃ s st j pf, y = .tookCheck s st j pf ∧ ¬ c.LuckyCheck s st j pf) ∨
    (∃ s st j k Ds pf xs, y = .took s st j k Ds pf xs ∧ ¬ c.LuckyVec s st j k Ds pf xs) ∨
    ∃ s b sts, y = .echoed (.deal s b sts) ∧ ∀ d ∈ Ctx.counted Faults.none s b sts, ¬ c.Lucky s d.1 d.2

theorem noLuck_add_quiet {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}
    (hx : σ.running pid = some x) (hL : c.NoLuck σ) (hr : ∀ y ∈ r.facts, Quiet c y) : c.NoLuck (σ.add pid x r) := by
  refine ⟨fun s b sts h => ?_, fun dg h => ?_, fun s st j pf h => ?_, fun s st j k Ds pf xs h => ?_⟩
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with e | ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨s', b', sts', e, hq⟩
      · simp [loud] at e
      · cases e
      · cases e
      · cases e
      · cases e; exact hq
    · exact hL.1 s b sts h
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with e | ⟨_, e, hq⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
      · simp [loud] at e
      · cases e; exact hq
      · cases e
      · cases e
      · cases e
    · exact hL.2.1 dg h
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with e | ⟨_, e, _⟩ | ⟨_, _, _, _, e, hq⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
      · simp [loud] at e
      · cases e
      · cases e; exact hq
      · cases e
      · cases e
    · exact hL.2.2.1 s st j pf h
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with e | ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, hq⟩ | ⟨_, _, _, e, _⟩
      · simp [loud] at e
      · cases e
      · cases e
      · cases e; exact hq
      · cases e
    · exact hL.2.2.2 s st j k Ds pf xs h

section Frames

variable {c : Ctx K A P}

theorem send_frame {σ : State P A} {pid : ℕ} {x : Proc P A} {s : Sid P A} {j l : ℕ} {sh : Share A} {pay : Pay P A}
    (hx : σ.running pid = some x) (hlive : c.live x s = some (j, sh)) (hmade : x.has (.made s l pay) = true)
    (hsent : x.has (.sent s l pay) = false) (hgreet : x.frames s l ≠ []) :
    c.step Faults.none (.loc pid (.send s l pay)) σ =
      some (σ.add pid x { facts := [.sent s l pay], posts := (framed s j l pay).toList }) := by
  refine step_loc hx ?_
  simp [Ctx.act, Ctx.actSend, hlive, hmade, hsent, hgreet, Faults.none]

theorem arrive_frame {σ : State P A} {pid idx : ℕ} {x : Proc P A} {fr : Frame P A} {ev : Ev P (P × Msg P A)}
    {sh : Share A} (hx : σ.running pid = some x) (hnet : σ.net[idx]? = some ev) (hto : ev.x = (x.party, .frame fr))
    (hlive : c.live x fr.sid = some (fr.dst, sh)) (hsrc : fr.src ≠ fr.dst) (hparty : fr.sid.party fr.src = some ev.p)
    (hlives : fr.sid.life fr.src = some fr.srcLife ∧ fr.sid.life fr.dst = some fr.dstLife)
    (hstmt : ∀ st, fr.pay ≠ .stmt st) (hdeal : fr.pay.dealerHd = none) (hfirst : x.frame fr.sid fr.src fr.pay.name = none) :
    c.step Faults.none (.arrive pid idx) σ = some (σ.add pid x { facts := [.got fr.sid fr.src fr.pay] }) := by
  rw [step_arrive hx hnet (by rw [hto])]
  congr 2
  rw [hto]
  simp only [Ctx.take, Ctx.takeFrame, hlive, Option.any_some, hparty, hlives, Faults.none, Bool.false_or,
    decide_true, Bool.true_and, ne_eq, hsrc, not_false_eq_true, and_self]
  rcases fr with ⟨sid, src, srcLife, dst, dstLife, pay⟩
  simp only at hstmt hdeal hfirst ⊢
  cases pay <;> simp_all [Pay.dealerHd]

structure Job (P A : Type) where
  spid : ℕ
  rpid : ℕ
  s : Sid P A
  j : ℕ
  l : ℕ
  pay : Pay P A

def Job.fr (jb : Job P A) : Frame P A := ⟨jb.s, jb.j, (jb.s.life jb.j).getD 0, jb.l, (jb.s.life jb.l).getD 0, jb.pay⟩

def Job.adds (jb : Job P A) (pid : ℕ) : List (Fact P A) :=
  (if jb.rpid = pid then [.got jb.s jb.j jb.pay] else []) ++ (if jb.spid = pid then [.sent jb.s jb.l jb.pay] else [])

def addMem (ys : List (Fact P A)) (x : Proc P A) : Proc P A := { x with mem := ys ++ x.mem }

structure JobOk (c : Ctx K A P) (σ : State P A) (jb : Job P A) : Prop where
  ne : jb.spid ≠ jb.rpid
  positions : jb.j ≠ jb.l
  sender : ∃ x, σ.running jb.spid = some x ∧ (∃ sh, c.live x jb.s = some (jb.j, sh)) ∧
    x.has (.made jb.s jb.l jb.pay) = true ∧ x.has (.sent jb.s jb.l jb.pay) = false ∧ x.frames jb.s jb.l ≠ [] ∧
    jb.s.party jb.j = some x.party
  receiver : ∃ x, σ.running jb.rpid = some x ∧ (∃ sh, c.live x jb.s = some (jb.l, sh)) ∧
    jb.s.party jb.l = some x.party ∧ x.frame jb.s jb.j jb.pay.name = none
  lives : (∃ v, jb.s.life jb.j = some v) ∧ ∃ v, jb.s.life jb.l = some v
  stmt : ∀ st, jb.pay ≠ .stmt st
  deal : jb.pay.dealerHd = none

theorem addMem_addMem (ys zs : List (Fact P A)) (x : Proc P A) : addMem ys (addMem zs x) = addMem (ys ++ zs) x := by
  simp [addMem]

theorem addMem_nil (x : Proc P A) : addMem [] x = x := by simp [addMem]

theorem live_addMem {ys : List (Fact P A)} (hy : ∀ y ∈ ys, ∀ s j sh, y ≠ .joined s j sh) (x : Proc P A)
    (s : Sid P A) : c.live (addMem ys x) s = c.live x s := by
  unfold Ctx.live
  have hc : c.current (addMem ys x) s = c.current x s := rfl
  rw [hc]
  split
  · simp only [addMem, Proc.joinedAt, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hmem => ?_), Option.none_or]
    cases y <;> first | rfl | exact absurd rfl (hy _ hmem _ _ _)
  · rfl

theorem has_addMem (ys : List (Fact P A)) (x : Proc P A) (y : Fact P A) :
    (addMem ys x).has y = (decide (y ∈ ys) || x.has y) := by
  simp [addMem, Proc.has]

theorem frames_addMem (ys : List (Fact P A)) (x : Proc P A) (s : Sid P A) (h : ℕ) :
    (addMem ys x).frames s h = (ys.filterMap fun y => match y with
      | .got s' h' pay => if s' = s ∧ h' = h then some pay else none
      | _ => none) ++ x.frames s h := by
  simp only [addMem, Proc.frames, List.filterMap_append]
  rfl

theorem frame_addMem_none {ys : List (Fact P A)} {x : Proc P A} {s : Sid P A} {h : ℕ} {nm : Name}
    (hx : x.frame s h nm = none) (hy : ∀ pay, Fact.got s h pay ∈ ys → pay.name ≠ nm) :
    (addMem ys x).frame s h nm = none := by
  unfold Proc.frame at *
  rw [frames_addMem, List.find?_append, hx, Option.or_none, List.find?_eq_none]
  intro pay hp
  obtain ⟨y, hy', hyp⟩ := List.mem_filterMap.1 hp
  cases y <;> simp only [reduceCtorEq] at hyp
  rename_i s' h' pay'
  split_ifs at hyp with e
  · obtain ⟨rfl, rfl⟩ := e
    cases hyp
    simpa using hy pay hy'

theorem adds_cases {jb : Job P A} {pid : ℕ} {y : Fact P A} (hy : y ∈ jb.adds pid) :
    (jb.rpid = pid ∧ y = .got jb.s jb.j jb.pay) ∨ (jb.spid = pid ∧ y = .sent jb.s jb.l jb.pay) := by
  unfold Job.adds at hy
  rcases List.mem_append.1 hy with h | h
  · split at h
    · exact .inl ⟨by assumption, List.mem_singleton.1 h⟩
    · simp at h
  · split at h
    · exact .inr ⟨by assumption, List.mem_singleton.1 h⟩
    · simp at h

theorem jobOk_after {σ σ1 : State P A} {jb jb' : Job P A} (h : JobOk c σ jb')
    (h1 : ∀ pid, σ1.running pid = (σ.running pid).map (addMem (jb.adds pid)))
    (hs : (jb.spid, jb.s, jb.l, jb.pay) ≠ (jb'.spid, jb'.s, jb'.l, jb'.pay))
    (hr : (jb.rpid, jb.s, jb.j, jb.pay.name) ≠ (jb'.rpid, jb'.s, jb'.j, jb'.pay.name)) : JobOk c σ1 jb' := by
  have hj : ∀ pid, ∀ y ∈ jb.adds pid, ∀ s j sh, y ≠ .joined s j sh := by
    intro pid y hy s j sh e
    rcases adds_cases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases e
  obtain ⟨xs, hxs, ⟨shs, hls⟩, hmade, hsent, hgreet, hps⟩ := h.sender
  obtain ⟨xr, hxr, ⟨shr, hlr⟩, hpr, hfirst⟩ := h.receiver
  refine ⟨h.ne, h.positions, ⟨addMem (jb.adds jb'.spid) xs, by rw [h1, hxs]; rfl, ⟨shs, by rw [live_addMem (hj _)]; exact hls⟩,
    by rw [has_addMem, hmade, Bool.or_true], ?_, ?_, hps⟩,
    ⟨addMem (jb.adds jb'.rpid) xr, by rw [h1, hxr]; rfl, ⟨shr, by rw [live_addMem (hj _)]; exact hlr⟩, hpr, ?_⟩,
    h.lives, h.stmt, h.deal⟩
  · rw [has_addMem, hsent, Bool.or_false, decide_eq_false_iff_not]
    intro hm
    rcases adds_cases hm with ⟨-, e⟩ | ⟨e1, e⟩
    · cases e
    · obtain ⟨e2, e3, e4⟩ := Fact.sent.inj e
      exact hs (by rw [e1, e2, e3, e4])
  · rw [frames_addMem]
    intro e
    exact hgreet (List.append_eq_nil_iff.1 e).2
  · refine frame_addMem_none hfirst fun pay hp => ?_
    rcases adds_cases hp with ⟨e1, e⟩ | ⟨-, e⟩
    · obtain ⟨e2, e3, e4⟩ := Fact.got.inj e
      intro hn
      exact hr (by rw [e1, ← e2, ← e3, ← e4, hn])
    · cases e

theorem frame_of_unique {x : Proc P A} {s : Sid P A} {h : ℕ} {pay : Pay P A} (hm : Fact.got s h pay ∈ x.mem)
    (hu : ∀ pay', Fact.got s h pay' ∈ x.mem → pay'.name = pay.name → pay' = pay) : x.frame s h pay.name = some pay := by
  unfold Proc.frame
  have hin : pay ∈ x.frames s h := by
    unfold Proc.frames
    exact List.mem_filterMap.2 ⟨_, hm, by show (if s = s ∧ h = h then some pay else none) = some pay; simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun pay' : Pay P A => decide (pay'.name = pay.name))).2 ⟨pay, hin, by simp⟩)
  rw [hp]
  have h1 := List.mem_of_find?_eq_some hp
  have h2 := List.find?_some hp
  obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.1 h1
  cases y <;> simp only [reduceCtorEq] at hyp
  rename_i s' h' pay'
  split_ifs at hyp with e
  · obtain ⟨rfl, rfl⟩ := e
    cases hyp
    exact congrArg some (hu p hy (by simpa using h2))

end Frames

end JoinRun
end Gyre.Async
