import Gyre.Async.Witness.Control.BaseHold

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def usedAll (σ : St) : List (Sd × Step × ℕ × Pub ℕ Z) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun y => match y with
    | .used s st run pub => some (s, st, run, pub)
    | _ => none

theorem had_of_usedAll {σ : St} {u : Sd × Step × ℕ × Pub ℕ Z} (h : u ∈ usedAll σ) :
    σ.Had (.used u.1 u.2.1 u.2.2.1 u.2.2.2) := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h
    exact ⟨x, hx, hy⟩
  · cases h

theorem prescribed_give {bad : List ℕ} {σ : St} {s : Sd} {pub : Pub ℕ Z}
    (h : (par bad).Prescribed Faults.none σ s .give pub) :
    ∃ D, σ.Had (.held (.deal s 1 D)) ∧ pub = ⟨[D], [], none, []⟩ := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  obtain ⟨hl, ⟨hd, hm, ha⟩, hn, -⟩ := h
  obtain ⟨D, rfl⟩ := List.length_eq_one_iff.1 hl
  simp only [Step.needs, reduceCtorEq, if_false] at hm ha
  subst hm ha
  have e : (par bad).needsOn Faults.none s D [] vals .give = some (0, []) := by
    cases hk : s.hd.kind <;>
      simp [Ctx.needsOn, Ctx.needs, Ctx.needList, Step.attemptNo, Ctx.servedBy, par, small, hk]
  simp only [Pub.deal, List.headD_cons, e, Option.some.injEq, Prod.mk.injEq] at hn
  obtain rfl := List.map_eq_nil_iff.1 hn.2.symm
  exact ⟨D, hd 0 D rfl, rfl⟩

theorem heldAll_of_had {σ : St} {e : Entry ℕ Z} (h : σ.Had (.held e)) : e ∈ heldAll σ := by
  obtain ⟨x, hx, hy⟩ := h
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, hy, rfl⟩⟩

def gives (s : Sd) (a : ℕ) (js : List ℕ) : List Ac := js.map fun j => .loc a (.out (.give s j))

def unheldDeals : List (St → List Ac) :=
  allState g4 [0, 1, 2] 4 ++
    [fun σ => [.read 0 0 (dealA σ g4 [0, 1, 2] [4]), .read 1 0 (dealB σ g4 [0, 1, 2] 4)] ++
      gives g4 0 [3] ++ gives g4 1 [3]]

def twoDealsB (σ : St) : Bool :=
  (usedAll σ).any fun u => (usedAll σ).any fun v => decide (u.1 = v.1) &&
    (u.2.2.2.deals[0]?).any fun D => (v.2.2.2.deals[0]?).any fun D' =>
      decide ((Ctx.counted Faults.none u.1 1 D).length ≠ (Ctx.counted Faults.none u.1 1 D').length)

theorem not_pointsTrue_deals (σ : St) (h : twoDealsB σ = true) : ¬ one3.PointsTrue Faults.none σ := fun hP => by
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
  obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨e, D, hD, D', hD', hne⟩ := h
  exact (hP u.1).2 (.inl ⟨_, _, _, _, _, _, had_of_usedAll hu, e ▸ had_of_usedAll hv,
    .inl ⟨0, D, D', hD, hD', fun k => hne (k ▸ rfl)⟩⟩)

theorem pointsTrue_needs_dealGate : one3.Fails (Faults.only .noDealGate) (one3.PointsTrue Faults.none) :=
  fails (ps := unheldDeals) (t := twoDealsB) (by decide +kernel) not_pointsTrue_deals

def doneSays (σ : St) : ℕ × Stmt ℕ Z :=
  let z := goodSays σ g4 4 [0, 1, 2]
  (4, { z.2 with about := z.2.about.modify 0 fun y => y.map fun u => { u with done := true } })

def lagRun : List (St → List Ac) :=
  [fun _ => starts [0, 1, 2] ++ joins g4 [0, 1, 2], fun _ => deals g4 [0, 1, 2],
    fun σ => [0, 1, 2].flatMap fun a => sendAs g4 3 4 a (.stmt (doneSays σ).2) ::
      tests σ g4 a (if a = 2 then [1] else [0, 1, 2]),
    fun _ => [0, 1].map fun a => .loc a (.deal (.ask g4 1 1)),
    fun _ => [1, 2].map fun h => .loc 0 (.deal (.answer g4 1 h)),
    fun _ => [0, 1].flatMap fun a => [.loc a (.deal (.forward g4 1 1 3)), .loc a (.deal (.state g4 1))],
    fun σ => echoes g4 (.deal 1) (.deal g4 1 (saidBy σ g4 [0, 1, 2] ++ [doneSays σ])) [0, 1, 2],
    fun _ => holds g4 (.deal 1) [2] ++ gives g4 2 [1]]

def falseGiveB (σ : St) : Bool :=
  σ.net.any fun y => decide (y.p = 2) && match y.x.2 with
    | .give s j v => decide (s = g4) && (heldAll σ).all fun e => match e with
      | .deal _ _ D => decide (v ≠ one3.giveVals Faults.none g4 ⟨[D], [], none, []⟩ j (one3.truePt g4 3))
      | _ => true
    | _ => false

theorem not_pointsTrue_give (σ : St) (h : falseGiveB σ = true) : ¬ one3.PointsTrue Faults.none σ := fun hP => by
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, h⟩ := h
  split at h
  · rename_i s j v hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    refine (hP g4).1 (.inr ⟨y, hy, j, v, hm, fun ⟨_, i, pub, hi, hpub, hv⟩ => ?_⟩)
    obtain ⟨D, hD, rfl⟩ := prescribed_give hpub
    obtain rfl : i = 3 := by
      rw [hp] at hi
      rcases i with _ | _ | _ | _ | _ | i <;> simp [g4, keygen, Sid.party, Sid.committee, Committee.party, committee1] at hi ⊢
    exact of_decide_eq_true (h _ (heldAll_of_had hD)) hv
  · cases h

theorem pointsTrue_needs_points : one3.Fails (Faults.only .gateWithoutPoints) (one3.PointsTrue Faults.none) :=
  fails (ps := lagRun) (t := falseGiveB) (by decide +kernel) not_pointsTrue_give

def toAcks : List (St → List Ac) :=
  upToStates g4 [0, 1, 2] ++ deciding (fun _ => g4) (.deal 1) (fun σ => dealA σ g4 [0, 1, 2] [4]) ++
    giving (fun _ => g4) 3

def fixWithout (σ : St) (j : ℕ) : Entry ℕ Z :=
  .fix g4 ((acksOf σ g4).filter (·.1 ≠ j) ++ [(4, 0, [(0, 0), (0, 0), (0, 0)])])

def unheldFixes : List (St → List Ac) :=
  toAcks ++ [fun σ => [0, 1].flatMap fun a => [sendAs g4 3 4 a .hello, .read a 0 (fixWithout σ (3 - a)),
    ar a (.toKings g4 .coms)]]

def revealedB (σ : St) (j : ℕ) : Bool :=
  (usedAll σ).any fun u => decide (u.1 = g4 ∧ u.2.1 = .coms ∧ j ∈ unacked g4 (u.2.2.2.acks.getD []))

theorem three_known {σ : St} (h2 : revealedB σ 2 = true) (h3 : revealedB σ 3 = true) :
    ∀ j ∈ [2, 3, 4], one3.Knows Faults.none σ (.share g4 j) := by
  have k : ∀ {j}, revealedB σ j = true → one3.Knows Faults.none σ (.share g4 j) := fun h => by
    obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
    obtain ⟨e1, e2, e3⟩ := of_decide_eq_true h
    exact .shareOpened (e1 ▸ e2 ▸ had_of_usedAll hu) e3
  exact List.forall_mem_cons.2 ⟨k h2, List.forall_mem_cons.2 ⟨k h3,
    List.forall_mem_singleton.2 (.sharePosition (by decide))⟩⟩

theorem unheldFixes_checks : playK one3 (Faults.only .noFixGate) unheldFixes State.init
    (fun σ => noLuckIn one3 σ && (joinedB σ g4 && revealedB σ 2 && revealedB σ 3)) = true := by
  decide +kernel

theorem keyHidden_needs_fixGate : one3.Fails (Faults.only .noFixGate) (one3.KeyHidden Faults.none) :=
  fails unheldFixes_checks fun σ h hK => by
    simp only [Bool.and_eq_true] at h
    have hj := joinedB_sound h.1.1
    exact (hK g4 rfl hj).1 (.valOfShares (s := g4) (js := [2, 3, 4]) hj (by decide) (by decide) (by decide)
      (three_known h.1.2 h.2))

theorem sharesTotal_needs_fixGate : one3.Fails (Faults.only .noFixGate) (one3.SharesTotal Faults.none) :=
  fails unheldFixes_checks fun σ h hS => by
    simp only [Bool.and_eq_true] at h
    exact absurd (hS g4 [2, 3, 4] (joinedB_sound h.1.1) (by decide) (by decide) (three_known h.1.2 h.2)) (by decide)

def taskLackB (σ : St) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .used s .. => !x.has (.ok (.task s.hd.kind s.hd.tag s.out s.committee s.hd.target))
    | _ => false

theorem not_ownApproval_task (σ : St) (h : taskLackB σ = true) : ¬ σ.OwnApproval := fun hO => by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  split at h
  · simp [Proc.has, (hO x hx _ _ _ _ hy).1] at h
  · cases h

theorem ownApproval_needs_task : one3.Fails (Faults.only .joinUnapproved) State.OwnApproval :=
  fails (ps := [fun _ => starts [0, 1, 2] ++ joinWith [.committee committee1] g3 [0, 1, 2]] ++ dealing (fun _ => g3) ++
    [fun _ => gives g3 0 [2]]) (t := taskLackB) (by decide +kernel) not_ownApproval_task

end ControlBase

end Gyre.Async
