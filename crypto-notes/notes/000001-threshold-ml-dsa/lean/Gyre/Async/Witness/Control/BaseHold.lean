import Gyre.Async.Witness.Control.BaseJoin

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def dealA (σ : St) (s : Sd) (as js : List ℕ) : Entry ℕ Z := .deal s 1 (dealSts σ s as js)

def upToStates (s : Sd) (ps : List ℕ) : List (St → List Ac) :=
  [fun _ => starts ps ++ joins s (List.range ps.length)] ++ stated (fun _ => s) (List.range ps.length)

def positionHd (s : Sd) (j : ℕ) : Header ℕ Z := one3.mkHeader s j [] ((s.cyc j).take 1) (keysFor s (10 + j)) []

def positionDeals (s : Sd) (j a : ℕ) : Ac :=
  sendAs s 3 j a (.deal (positionHd s j) (Ctx.keyOf (keysFor s (10 + j)) (positionOf s a))
    (one3.mkItem s j [] ((s.cyc j).take 1) (keysFor s (10 + j)) [] (positionOf s a)))

def allState (s : Sd) (ps : List ℕ) (j : ℕ) : List (St → List Ac) :=
  let as := List.range ps.length
  [fun _ => starts ps ++ joins s as, fun _ => as.map (positionDeals s j) ++ deals s as,
    fun σ => as.flatMap fun a => .loc a (.deal (.good s j (positionHd s j))) :: tests σ s a as]

def dealB (σ : St) (s : Sd) (as : List ℕ) (j : ℕ) : Entry ℕ Z :=
  let z := (goodSays σ s j as).2
  .deal s 1 (saidBy σ s as ++ [(j, { z with count := 2, about := z.about.set (j - 1) (some ⟨positionHd s j, true, false⟩) })])

def split (s : Sd) (A B : St → Entry ℕ Z) (xs ys : List ℕ) (fs : List (ℕ × ℕ)) : List (St → List Ac) :=
  [fun σ => echoes s (.deal 1) (A σ) xs ++ echoes s (.deal 1) (B σ) ys ++
      fs.flatMap fun z => [sendAs s z.1 z.2 (xs.headD 0) (.echo (A σ)), sendAs s z.1 z.2 (ys.headD 0) (.echo (B σ))],
    fun _ => holds s (.deal 1) [xs.headD 0, ys.headD 0]]

def splitRun (s : Sd) (ps : List ℕ) (j : ℕ) (xs ys : List ℕ) (fs : List (ℕ × ℕ)) : List (St → List Ac) :=
  allState s ps j ++ split s (dealA · s (List.range ps.length) [j]) (dealB · s (List.range ps.length) j) xs ys fs

def s1On (s : Sd) (D : Stmts ℕ Z) : Z := one3.wires Faults.none s ⟨[D], [], none, []⟩ (one3.truePt s 0) (.a 1 0 0)

def apartB (σ : St) : Bool :=
  (heldAll σ).any fun e => (heldAll σ).any fun e' => match e, e' with
    | .deal s b D, .deal s' b' D' => decide (s = s' ∧ b = 1 ∧ b' = 1 ∧ (D.map (·.1)).Pairwise (· < ·) ∧
        (D'.map (·.1)).Pairwise (· < ·) ∧
        (Ctx.counted Faults.none s 1 D).map (·.1) ≠ (Ctx.counted Faults.none s 1 D').map (·.1) ∧ s1On s D ≠ s1On s D')
    | _, _ => false

theorem splitB_of_apart {σ : St} (h : apartB σ = true) : splitB σ = true := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  obtain ⟨e', he', h⟩ := List.any_eq_true.1 h
  refine List.any_eq_true.2 ⟨e, he, List.any_eq_true.2 ⟨e', he', ?_⟩⟩
  split at h
  · obtain ⟨rfl, rfl, rfl, -, -, -, k⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨rfl, fun x => k (by cases x; rfl)⟩
  · cases h

theorem not_oneDecision_apart (σ : St) (h : apartB σ = true) : ¬ σ.OneDecision :=
  not_oneDecision σ (splitB_of_apart h)

theorem oneDecision_needs_quorum : one3.Fails (Faults.only .holdShort) State.OneDecision :=
  fails (ps := splitRun g4 [0, 1, 2] 4 [0] [1] [(3, 4)]) (t := apartB) (by decide +kernel) not_oneDecision_apart

theorem oneDecision_needs_sender : one3.Fails (Faults.only .frameAnySender) State.OneDecision :=
  fails (ps := splitRun g4 [0, 1, 2] 4 [0] [1] [(3, 3), (3, 4)]) (t := apartB) (by decide +kernel)
    not_oneDecision_apart

theorem oneDecision_needs_authentic : one3.Fails (Faults.only .injectAny) State.OneDecision :=
  fails (ps := splitRun g4 [0, 1, 2] 4 [0] [1] [(2, 3), (3, 4)]) (t := apartB) (by decide +kernel)
    not_oneDecision_apart

def echoBoth (σ : St) : List Ac :=
  echoes g4 (.deal 1) (dealA σ g4 [0, 1, 2] [4]) [1] ++ [.loc 1 (.send g4 1 (.echo (dealA σ g4 [0, 1, 2] [4])))] ++
  echoes g4 (.deal 1) (dealB σ g4 [0, 1, 2] 4) [1] ++ [.loc 1 (.send g4 3 (.echo (dealB σ g4 [0, 1, 2] 4)))]

theorem oneDecision_needs_oneEcho : one3.Fails (Faults.only .echoAgain) State.OneDecision :=
  fails (ps := allState g4 [0, 1, 2] 4 ++ [echoBoth] ++
    split g4 (dealA · g4 [0, 1, 2] [4]) (dealB · g4 [0, 1, 2] 4) [0] [2] [(3, 4)]) (t := apartB)
    (by decide +kernel) not_oneDecision_apart

def gLow : Sd := keygen ⟨[0, 1, 3], 1, 2⟩ [some 0, some 1, some 9]

theorem oneDecision_needs_t : one3.Fails (Faults.only .committeeLowT) State.OneDecision :=
  fails (ps := splitRun gLow [0, 1] 3 [0] [1] [(3, 3)]) (t := apartB) (by decide +kernel) not_oneDecision_apart

def committee5 : Committee ℕ := ⟨[0, 1, 2, 4, 3], 1, 3⟩

def gMany : Sd := keygen committee5 [some 0, some 1, some 2, some 3, some 9]

theorem oneDecision_needs_fewMembers : one3.Fails (Faults.only .openMany) State.OneDecision :=
  fails (ps := splitRun gMany [0, 1, 2, 4] 5 [0, 1] [2, 3] [(3, 5)]) (t := apartB) (by decide +kernel)
    not_oneDecision_apart

def gFour : Sd := keygen committee5 [some 0, some 1, some 2, some 3, none]

def lateState : List (St → List Ac) :=
  [fun _ => starts [0, 1, 2, 4] ++ joins gFour [0, 1, 2, 3], fun _ => deals gFour [0, 1, 2],
    fun σ => tests σ gFour 0 [1, 2] ++ deals gFour [3],
    fun σ => tests σ gFour 0 [3] ++ [1, 2, 3].flatMap fun a => tests σ gFour a [0, 1, 2, 3]]

def dealEarly (σ : St) : Entry ℕ Z :=
  .deal gFour 1 ((σ.sigs.filterMap fun y => match y.x with
    | .stmt st => if st.position = 1 ∧ st.count = 1 then some (1, st) else none
    | _ => none) ++ saidBy σ gFour [1, 2, 3])

theorem oneDecision_needs_hash : one3.Fails (Faults.only .echoAnyHash) State.OneDecision :=
  fails (ps := lateState ++ split gFour (dealA · gFour [0, 1, 2, 3] []) dealEarly [0] [1, 2] []) (t := apartB)
    (by decide +kernel) not_oneDecision_apart

theorem oneDecision_needs_members :
    one3.Fails (fun g => Faults.only .frameAnyLife g || Faults.only .holdAnyPosition g) State.OneDecision :=
  fails (ps := lateState ++ split gFour (dealA · gFour [0, 1, 2, 3] []) dealEarly [0, 1] [2, 3] [(3, 5)])
    (t := apartB) (by decide +kernel) not_oneDecision_apart

end ControlBase

end Gyre.Async
