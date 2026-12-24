import Model.PL.All
namespace E2E.PL
open MM Classical Skel Skel.Dist Skel.Prog

def Same (P P' : Proc) : Prop := P'.p = P.p ∧ P'.hd = P.hd ∧ P'.name = P.name ∧ P'.i = P.i ∧ P'.run = P.run

inductive Eff (U : Setup) (named : Bool) (s : World) (q : Cmd) (t : World) : Prop
  | same : t.procs = s.procs → t.disk = s.disk → t.runs = s.runs → t.log = s.log → t.appr ⊆ s.appr → Eff U named s q t
  | put (h P P') : s.procs[h]? = some P → Same P P' → t.procs = s.procs.set h P' → t.disk = s.disk → t.runs = s.runs →
      t.log = s.log → t.appr = s.appr → Eff U named s q t
  | approve (p a) : ¬ (named = true ∧ a.set = none) → t.procs = s.procs → t.disk = s.disk → t.runs = s.runs →
      t.log = .approved p a :: s.log → t.appr = (p, a) :: s.appr → Eff U named s q t
  | task (P : Proc) : (U.com P.p.1).cor P.p.2 = false → Admit U s P.p P.hd P.name → P.run = none →
      (P.hd.kind = .batch → P.i = oldId P.p.2) → t.procs = s.procs ++ [P] → t.disk = s.disk → t.runs = s.runs →
      t.log = s.log → t.appr = s.appr → Eff U named s q t
  | first (h P P' n ns) : s.procs[h]? = some P → P'.p = P.p → P'.hd = P.hd → P'.name = P.name → P'.i = P.i →
      P'.run = some (n, ns) → t.procs = s.procs.set h P' → t.disk = s.disk →
      (t.runs = s.runs ∨ t.runs = s.runs ++ [⟨P.hd, P.name, ns⟩]) → t.runs[n]? = some ⟨P.hd, P.name, ns⟩ →
      t.log = s.log → t.appr = s.appr → Eff U named s q t
  | look (r : Rid) : HeadForm U r.hd → t.procs = s.procs → t.disk = s.disk → t.runs = s.runs ++ [r] → t.log = s.log → t.appr = s.appr → Eff U named s q t
  | write (h P P' n k d) : s.procs[h]? = some P → Same P P' → s.disk P.p = none → t.procs = s.procs.set h P' →
      t.disk = upd s.disk P.p (some d) → t.runs = s.runs → t.log = .wrote n P.p k :: s.log → t.appr = s.appr →
      Eff U named s q t
  | begin (h P P' n ns cs I M) : q = .request h I M → s.procs[h]? = some P → Same P P' → P.run = some (n, ns) →
      P.hd.kind = .batch → Admits s P M → t.procs = s.procs.set h P' → t.disk = s.disk → t.runs = s.runs →
      t.log = .begun n P.i cs I M :: (if M.head? = some 255 then [.approved P.p ⟨P.name, M, some P.hd.W⟩] else []) ++ s.log →
      t.appr = s.appr → Eff U named s q t

abbrev Ok (U : Setup) (named : Bool) (s : World) (q : Cmd) (T : CP) : Prop := All (fun r => Eff U named s q r.2) T

section
variable {U : Setup} {cap : Caps} {E : Env} {named : Bool} {s : World} {q : Cmd} {h : Nat} {P : Proc}
local notation "OK" => Ok U named s q

theorem ok_same (a : Ans) : OK (.ret (a, s) : CP) := Eff.same rfl rfl rfl rfl (List.Subset.refl _)
theorem ok_askVec {c : VQ} {k : Vec → CP} (hk : ∀ v, OK (k v)) : OK (askVec c k) := fun a => by
  cases a <;> first | exact All.fail _ | exact hk _
theorem ok_askOut {c : VQ} {k : RunOut → CP} (hk : ∀ v, OK (k v)) : OK (askOut c k) := fun a => by
  cases a <;> first | exact All.fail _ | exact hk _
variable (hP : s.procs[h]? = some P)
include hP

set_option hygiene false in
local macro "put_step" : tactic =>
  `(tactic| (refine Eff.put h P _ hP ?_ rfl rfl rfl rfl rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

theorem ok_refuse (j : Option Id) : OK (refuse s h P j) := by put_step
theorem ok_onOk {v : Verdict} {k : (Id → Vec) → CP} (hk : ∀ e, OK (k e)) : OK (onOk s h P v k) := by
  cases v
  · exact ok_refuse hP none
  · exact ok_refuse hP (some _)
  · exact hk _

theorem ok_write (n ns cs k d) : OK (write U s h P n ns cs k d) := by
  unfold write
  split
  · exact ok_refuse hP _
  · next hd =>
    intro _
    refine Eff.write h P _ n k _ hP ?_ (Classical.not_not.1 hd) rfl rfl rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ok_passed (n ns cs first) : OK (passed U cap s h P n ns cs first) := by
  unfold passed
  split
  · split
    · exact All.fail _
    · put_step
  · split
    · exact All.fail _
    · exact ok_askVec fun _ => by put_step
  · split
    · exact ok_write hP ..
    · exact All.fail _
theorem ok_lastEcho (n cs x) : OK (lastEcho U s h P n cs x) := by
  unfold lastEcho
  refine ok_onOk hP fun _ => ?_
  split
  · put_step
  · exact All.fail _
theorem ok_keygenPost (n ns cs x) : OK (keygenPost U E s h P n ns cs x) := by
  unfold keygenPost
  dsimp only
  split
  · split
    · exact ok_refuse hP _
    · exact ok_askVec fun _ => by put_step
  split
  · exact ok_onOk hP fun _ => ok_askVec fun _ => by put_step
  split
  · exact ok_onOk hP fun _ => ok_askVec fun _ => by put_step
  split
  · refine ok_onOk hP fun _ => ?_
    split
    · exact ok_refuse hP _
    · exact ok_write hP ..
  · exact ok_lastEcho hP ..
theorem ok_batchPost (n cs x) : OK (batchPost U s h P n cs x) := by
  unfold batchPost
  dsimp only
  split
  · exact ok_onOk hP fun _ => by put_step
  split
  · exact ok_onOk hP fun _ => by put_step
  · exact ok_same _
theorem ok_coordinator (n ns o) : OK (coordinator U cap s h P n ns o) := by
  unfold coordinator
  split
  · exact ok_passed hP ..
  · exact ok_same _
theorem ok_online (n cs k t φ x) : OK (online U E s h P n cs k t φ x) := by
  unfold online
  dsimp only
  split
  · exact ok_same _
  split
  · put_step
  split
  · exact ok_onOk hP fun _ => ok_askVec fun _ => by put_step
  split
  · refine ok_onOk hP fun _ => All.bind' _ fun L => ?_
    split
    · put_step
    · exact ok_askVec fun _ => by put_step
  · exact ok_onOk hP fun _ => ok_askVec fun _ => All.bind' _ fun _ => by put_step
theorem ok_keyed (t j x) : OK (keyed s h t j x) := by
  unfold keyed
  rw [hP]
  dsimp only
  split
  · split
    · exact ok_same _
    · refine ok_askVec fun _ => ?_
      split
      · exact ok_same _
      · put_step
  · exact ok_same _
theorem ok_begin {n ns} (hr : P.run = some (n, ns)) (cs k I M) (hq : q = .request h I M) : OK (begin U s h P n cs k I M) := by
  unfold begin
  split
  · exact ok_same _
  · next c =>
    have c := Classical.not_not.1 c
    refine All.bind' _ fun μ => Eff.begin h P _ n ns cs I M hq hP ?_ hr c.1 c.2.2.1 rfl rfl rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ok_firstReply (ns intact known) : OK (firstReply U cap s h P ns intact known) := by
  unfold firstReply
  dsimp only
  split
  · exact ok_refuse hP _
  split
  · next n hn =>
    obtain ⟨hl, e, _⟩ := List.idxOf?_eq_some_iff.1 hn
    refine ok_askOut fun _ => Eff.first h P _ n ns hP ?_ ?_ ?_ ?_ ?_ rfl rfl (Or.inl rfl)
      ((List.getElem?_eq_getElem hl).trans (congrArg some e)) rfl rfl <;> rfl
  split
  · exact All.fail _
  · refine fun _ a => ?_
    cases a <;> try exact All.fail _
    refine Eff.first h P _ s.runs.length ns hP ?_ ?_ ?_ ?_ ?_ rfl rfl (Or.inr rfl) List.getElem?_concat_length rfl rfl <;> rfl
end

theorem ctrl_eff (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (q : Cmd) :
    All (fun r => Eff U named s q r.2) (ctrl U cap E named s q) := by
  cases q with
  | hash x => exact All.bind' _ fun _ => ok_same _
  | okRun p a => exact Eff.same rfl rfl rfl rfl (List.Subset.refl _)
  | approve p a =>
    simp only [ctrl]
    split
    · exact ok_same _
    · next c => exact Eff.approve p a (fun x => c (Or.inr x)) rfl rfl rfl rfl rfl
  | withdraw p a => exact Eff.same rfl rfl rfl rfl (List.filter_sublist.subset)
  | holds r b => exact Eff.same rfl rfl rfl rfl (List.Subset.refl _)
  | peek hd name ns i link known =>
    simp only [ctrl, preview]
    split
    · exact ok_same _
    next c =>
    split
    · exact ok_askOut fun _ => ok_same _
    split
    · exact All.fail _
    · refine fun _ a => ?_
      cases a <;> try exact All.fail _
      exact Eff.look ⟨hd, name, ns⟩ (Classical.not_not.1 c) rfl rfl rfl rfl rfl
  | task p hd name =>
    simp only [ctrl]
    split
    · exact ok_same _
    · next c =>
      have c := Classical.not_not.1 c
      have hi : hd.kind = .batch → (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = oldId p.2 :=
        fun e => if_neg fun x => by rw [e] at x; cases x.1
      split
      · refine Eff.task _ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl <;> first | exact c.2.1 | exact c.2.2 | exact hi | rfl
      · split
        · refine Eff.task _ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl <;> first | exact c.2.1 | exact c.2.2 | exact hi | rfl
        · exact ok_same _
  | drop h =>
    simp only [ctrl]
    split
    · next P hP =>
      refine Eff.put h P _ hP ?_ rfl rfl rfl rfl rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ok_same _
  | first h ns intact known =>
    simp only [ctrl]
    split
    · next P hP =>
      split
      · exact ok_same _
      · exact ok_firstReply hP ..
    · exact ok_same _
  | fin h =>
    simp only [ctrl]
    split
    · next P hP =>
      split
      · exact ok_askOut fun _ => ok_coordinator hP ..
      · exact ok_same _
    · exact ok_same _
  | reply h x =>
    simp only [ctrl]
    split
    · next P hP =>
      split
      · exact ok_askOut fun _ => ok_coordinator hP ..
      · split
        · exact ok_keygenPost hP ..
        · exact ok_batchPost hP ..
        · exact ok_lastEcho hP ..
      · exact ok_same _
    · exact ok_same _
  | request h I M =>
    simp only [ctrl]
    split
    · next P hP =>
      split
      · next hr _ _ => exact ok_begin hP hr _ _ _ _ rfl
      · exact ok_same _
    · exact ok_same _
  | phase h t x =>
    simp only [ctrl]
    split
    · next P hP =>
      split
      · split
        · exact ok_same _
        · exact ok_online hP ..
      · exact ok_same _
    · exact ok_same _
  | free h t j x =>
    show Ok U named s _ (keyed s h t j x)
    cases hP : s.procs[h]? with
    | some P => exact ok_keyed hP ..
    | none => unfold keyed; rw [hP]; exact ok_same _

end E2E.PL
