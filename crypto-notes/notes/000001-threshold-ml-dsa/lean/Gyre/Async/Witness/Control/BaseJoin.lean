import Gyre.Async.Witness.Control.BaseKit
import Gyre.Async.Witness.Model.Run

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def keygen (r : Committee ℕ) (ls : List (Option ℕ)) (num : ℕ := 1) : Sd := ⟨⟨0, .keygen, r, 5, num, ls⟩, []⟩

def g3 : Sd := keygen committee1 [some 0, some 1, some 2, none]

def g4 : Sd := keygen committee1 [some 0, some 1, some 2, some 9]

def dealtAll (σ : St) : List (ℕ × Sd × List (List Z) × ℕ) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun y => match y with
    | .dealt s k H => some (x.party, s, k, H.b)
    | _ => none

def twiceB (σ : St) : Bool :=
  (dealtAll σ).any fun u => (dealtAll σ).any fun v =>
    decide (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.2 = v.2.2.2 ∧ u.2.2.1 ≠ v.2.2.1)

theorem mem_dealtAll {σ : St} {u : ℕ × Sd × List (List Z) × ℕ} (h : u ∈ dealtAll σ) :
    ∃ x ∈ σ.procs, x.party = u.1 ∧ ∃ H, .dealt u.2.1 u.2.2.1 H ∈ x.mem ∧ H.b = u.2.2.2 := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h
    exact ⟨x, hx, rfl, _, hy, rfl⟩
  · cases h

theorem not_oneDealing (σ : St) (h : twiceB σ = true) : ¬ σ.OneDealing := fun hO => by
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
  obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
  obtain ⟨x, hx, px, H, hH, bH⟩ := mem_dealtAll hu
  obtain ⟨y, hy, py, H', hH', bH'⟩ := mem_dealtAll hv
  exact h4 (hO x hx y hy (by rw [px, py, h1]) _ _ _ _ _ hH (h2 ▸ hH') (by rw [bH, bH', h3])).1

def againRun : List (St → List Ac) :=
  [fun _ => starts [0] ++ joins g3 [0] ++ [dealAt g3 0 1 0, .stop 0] ++ starts [0] ++ joins g3 [1] ++ [dealAt g3 1 1 1]]

theorem oneDealing_needs_freshLife : one3.Fails (Faults.only .lifeNotFresh) State.OneDealing :=
  fails (ps := againRun) (t := twiceB) (by decide +kernel) not_oneDealing

theorem oneDealing_needs_life : one3.Fails (Faults.only .joinAnyLife) State.OneDealing :=
  fails (ps := againRun) (t := twiceB) (by decide +kernel) not_oneDealing

theorem oneDealing_needs_position : one3.Fails (Faults.only .joinAnyPosition) State.OneDealing :=
  fails (ps := [fun _ => starts [0, 0] ++ joins g3 [0, 1] ++ deals g3 [0, 1]]) (t := twiceB) (by decide +kernel)
    not_oneDealing

def dealSentB (σ : St) (q : ℕ) (s : Sd) (i l : ℕ) : Bool :=
  σ.net.any fun y => decide (y.x.1 = q) && match y.x.2 with
    | .frame fr => decide (fr.sid = s ∧ fr.src = i ∧ fr.dst = l) && match fr.pay with
      | .deal H .. => decide (H.b = 1)
      | _ => false
    | _ => false

theorem dealSent_sound {c : Ctx Z Z ℕ} {σ : St} {q : ℕ} {s : Sd} {i l : ℕ} (hq : c.cor q = true)
    (h : dealSentB σ q s i l = true) : c.Knows Faults.none σ (.key s 1 i l) := by
  obtain ⟨⟨pid, p, q', m⟩, hy, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨rfl, h1⟩ := h1
  cases m with
  | frame fr =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨rfl, rfl, rfl⟩, hp⟩ := h1
    cases hpay : fr.pay with
    | deal H key item =>
      simp only [hpay, decide_eq_true_eq] at hp
      exact hp ▸ Ctx.Knows.dealShown (c := c) (F := Faults.none) (σ := σ) ⟨_, hy, rfl⟩ hq hpay
    | _ => simp [hpay] at hp
  | _ => simp at h1

abbrev two : Ctx Z Z ℕ := par [2, 3]

def gTwo : Sd := keygen committee1 [some 0, some 1, some 8, some 9]

def twoRun (ys : List (Task ℕ Z)) : List (St → List Ac) :=
  [fun _ => starts [0, 1] ++ joinWith ys gTwo [0, 1],
    fun _ => [sendAs gTwo 2 3 0 .hello, sendAs gTwo 3 4 0 .hello] ++ deals gTwo [0]]

def twoB (σ : St) : Bool := joinedB σ gTwo && dealSentB σ 2 gTwo 1 3 && dealSentB σ 3 gTwo 1 4

theorem not_keyHidden_two (σ : St) (h : twoB σ = true) : ¬ two.KeyHidden Faults.none σ := fun hK => by
  simp only [twoB, Bool.and_eq_true] at h
  have hj := joinedB_sound h.1.1
  have hd : two.Knows Faults.none σ (.dealing gTwo 1 1) := .dealingOfPts (ls := [3, 4]) (by decide) (by decide)
    (List.forall_mem_cons.2 ⟨.ptOfKey (dealSent_sound rfl h.1.2) (by decide),
      List.forall_mem_singleton.2 (.ptOfKey (dealSent_sound rfl h.2) (by decide))⟩)
  have hp : two.Knows Faults.none σ (.pairs gTwo) := .pairsOfPts (ls := [1, 2]) (by decide) (by decide)
    fun l _ => .sptOfPt (b := 1) (i := 1) (by decide) (.ptOfDealing hd)
  exact (hK gTwo rfl hj).1 (.valOfPairs (s := gTwo) hj hp)

theorem keyHidden_needs_few : two.Fails (Faults.only .approveAnyCommittee) (two.KeyHidden Faults.none) :=
  fails (ps := twoRun (approvals gTwo)) (t := twoB) (by decide +kernel) not_keyHidden_two

theorem keyHidden_needs_committees : two.Fails (Faults.only .taskAnyCommittee) (two.KeyHidden Faults.none) :=
  fails (ps := twoRun [.task .keygen 5 none committee1 committee1]) (t := twoB) (by decide +kernel) not_keyHidden_two

theorem keyHidden_needs_approval : two.Fails (Faults.only .joinUnapproved) (two.KeyHidden Faults.none) :=
  fails (ps := twoRun []) (t := twoB) (by decide +kernel) not_keyHidden_two

theorem dealingsHidden_needs_private : one3.Fails (Faults.only .sendAnyParty) (one3.DealingsHidden Faults.none) :=
  fails (ps := [fun _ => starts [0, 1] ++ joins g3 [0, 1], fun _ => deals g3 [0]]) (t := fun σ => dealSentB σ 3 g3 1 2)
    (by decide +kernel) fun _ h hD => (hD g3 1 1 2 (by decide) (by decide) (by decide)).2 (dealSent_sound rfl h)

def gFew : Sd := keygen committee1 [some 0, some 1, none, none]

theorem not_joinedOk_few (σ : St) (h : joinedB σ gFew = true) : ¬ one3.JoinedOk σ := fun hJ =>
  absurd (hJ gFew (joinedB_sound h)).2.2.1 (by decide)

theorem joinedOk_needs_members : one3.Fails (Faults.only .openFew) one3.JoinedOk :=
  fails (ps := [fun _ => starts [0] ++ joins gFew [0]]) (t := (joinedB · gFew)) (by decide +kernel) not_joinedOk_few

theorem joinedOk_needs_open : one3.Fails (Faults.only .joinClosed) one3.JoinedOk :=
  fails (ps := [fun _ => starts [0] ++ (approvals gFew).map (.approve 0) ++ [.loc 0 (.join gFew)]])
    (t := (joinedB · gFew)) (by decide +kernel) not_joinedOk_few

def builtHd (i : ℕ) : Header ℕ Z := one3.mkHeader g4 i [] ((g4.cyc i).take 1) (keysFor g4 (10 + i)) []

def falseHd : Header ℕ Z :=
  { builtHd 1 with roots := (builtHd 1).roots.modify 3 fun r => r.modify 0 fun lf => { lf with part := lf.part + 1 } }

def forgedDeal : Entry ℕ Z := .deal g4 1 ([1, 2, 3, 4].map fun j => (j, ⟨g4, 1, j, (g4.life j).getD 0, 1,
  [if j = 4 then none else some ⟨falseHd, true, true⟩, some ⟨builtHd 2, true, false⟩, none,
    some ⟨builtHd 4, true, false⟩]⟩))

def forgedRun : List (St → List Ac) :=
  [fun _ => starts [0, 1, 2] ++ joins g4 [0, 1, 2], fun _ => echoes g4 (.deal 1) forgedDeal [0, 1, 2],
    fun _ => holds g4 (.deal 1) [1] ++ [sendAs g4 3 4 1 (.complaint 1 1 ((Ctx.rootOf falseHd 4).take 2)),
      .loc 1 (.deal (.confirm g4 1 1 4))]]

def namedB (σ : St) : Bool := anyB σ (· = .failed g4 1 1 0)

theorem not_neverFails (σ : St) (h : namedB σ = true) : ¬ one3.NeverFails σ := fun hN => by
  obtain ⟨y, hy, e⟩ := anyB_sound h
  exact absurd (hN.1 _ _ _ _ (of_decide_eq_true e ▸ hy)).1 (by decide)

theorem neverFails_needs_signatures : one3.Fails (Faults.only .dealUnsigned) one3.NeverFails :=
  fails (ps := forgedRun) (t := namedB) (by decide +kernel) not_neverFails

theorem neverFails_needs_entryTest : one3.Fails (Faults.only .readUntested) one3.NeverFails :=
  fails (ps := forgedRun) (t := namedB) (by decide +kernel) not_neverFails

end ControlBase

end Gyre.Async
