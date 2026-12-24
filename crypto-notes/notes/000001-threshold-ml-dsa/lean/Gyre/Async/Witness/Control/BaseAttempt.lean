import Gyre.Async.Witness.Control.BaseStage

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def twoMsgsB (τ : St) : Bool :=
  (usedAll τ).any fun u => (usedAll τ).any fun v =>
    decide (u.1 = v.1 ∧ u.2.1.attemptNo = some 0 ∧ v.2.1.attemptNo = some 0 ∧ u.2.2.2.msgs ≠ v.2.2.2.msgs)

theorem msgGate_keygen : keygenRun (Faults.only .noMsgGate) = true := by decide +kernel

theorem msgGate_reshare : reshareRun (Faults.only .noMsgGate) false = true := by decide +kernel

theorem msgGate_sign : signRun (Faults.only .noMsgGate) false none [] [fun _ => [6, 7].flatMap fun a =>
    [.read a 0 (.msg (sign false none) 1 (a - 1)), ar a (.showPts (sign false none) (.w 0))]] twoMsgsB = true := by
  decide +kernel

theorem oneChallenge_needs_msgGate : one3.Fails (Faults.only .noMsgGate) State.OneChallenge :=
  fails_of_sign msgGate_keygen msgGate_reshare msgGate_sign fun σ τ _ h hI hO => by
    obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
    obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
    obtain ⟨e, h1, h2, h3⟩ := of_decide_eq_true h
    exact h3 (hO _ 0 _ _ _ _ _ _ h1 h2 (had_graft_right hI (had_of_usedAll hu))
      (e ▸ had_graft_right hI (had_of_usedAll hv))).2.1

def blindB (τ : St) : Bool := (usedAll τ).any fun u => decide (u.2.1 = .psi 0 ∧ u.2.2.2.vals = [])

theorem values_keygen : keygenRun (Faults.only .gateWithoutValues) = true := by decide +kernel

theorem values_reshare : reshareRun (Faults.only .gateWithoutValues) true = true := by decide +kernel

theorem values_sign : signRun (Faults.only .gateWithoutValues) true none []
    ([fun _ => [6, 7, 8].map fun a => .approve a (.msg (keyOf true) 5)] ++
      decides (sign true none) (.msg 1) (fun _ => .msg (sign true none) 1 5) [6, 7, 8] ++
      [fun _ => [ar 6 (.toKings (sign true none) (.psi 0))]]) blindB = true := by
  decide +kernel

theorem oneChallenge_needs_values : one3.Fails (Faults.only .gateWithoutValues) State.OneChallenge :=
  fails_of_sign values_keygen values_reshare values_sign fun σ τ _ h hI hO => by
    obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
    obtain ⟨e1, e2⟩ := of_decide_eq_true h
    have k := had_graft_right hI (had_of_usedAll hu)
    have ht : u.2.1.attemptNo = some 0 := e1 ▸ rfl
    obtain ⟨xs, hx⟩ := (hO _ 0 _ _ _ _ _ _ ht ht k k).2.2.2.1 (by rw [e1]; decide)
    simp [e2] at hx

def twoValuesB (τ : St) : Bool :=
  (usedAll τ).any fun u => (usedAll τ).any fun v => decide (u.1 = v.1 ∧ u.2.1 = .psi 0 ∧ v.2.1 = .psi 0) &&
    u.2.2.2.vals.any fun y => v.2.2.2.vals.any fun y' => decide (y.1 = y'.1 ∧ y.2.headD 0 ≠ y'.2.headD 0)

def firstMsg (m : ℕ) (l : Option ℕ := none) : List (St → List Ac) :=
  [fun _ => [6, 7, 8].map fun a => .approve a (.msg (keyOf false) m)] ++
    decides (sign false l) (.msg 1) (fun _ => .msg (sign false l) 1 m) [6, 7, 8]

theorem shown_keygen : keygenRun (Faults.only .readShown) = true := by decide +kernel

theorem shown_reshare : reshareRun (Faults.only .readShown) false = true := by decide +kernel

theorem shown_sign : signRun (Faults.only .readShown) false none [] (firstMsg 5 ++
    [fun _ => [6, 7, 8].map fun a => ar a (.showPts (sign false none) (.w 0)),
      fun _ => [ar 7 (.showDec (sign false none) (.w 0) [1, 2, 3] 1), ar 6 (.toKings (sign false none) (.psi 0)),
        ar 7 (.toKings (sign false none) (.psi 0))]]) twoValuesB = true := by
  decide +kernel

theorem oneChallenge_needs_taken : one3.Fails (Faults.only .readShown) State.OneChallenge :=
  fails_of_sign shown_keygen shown_reshare shown_sign fun σ τ _ h hI hO => by
    obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
    obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at h
    obtain ⟨e, h1, h2⟩ := of_decide_eq_true h.1
    obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h.2
    obtain ⟨y', hy', h⟩ := List.any_eq_true.1 h
    obtain ⟨e', hne⟩ := of_decide_eq_true h
    exact hne (congrArg (·.headD 0) ((hO _ 0 _ _ _ _ _ _ (h1 ▸ rfl) (h2 ▸ rfl) (had_graft_right hI (had_of_usedAll hu))
      (e ▸ had_graft_right hI (had_of_usedAll hv))).2.2.1 y.1 y.2 y'.2 hy (e' ▸ hy')))

def laterMsgsB (τ : St) : Bool :=
  (usedAll τ).any fun u => (usedAll τ).any fun v =>
    decide (u.1 = v.1 ∧ u.2.1 = .psi 1 ∧ v.2.1 = .psi 1 ∧ valsAt u.2.2.2.vals (.w 1) = valsAt v.2.2.2.vals (.w 1) ∧
      ((u.2.2.2.msg.getD 0 : ℕ) : Z) ≠ (v.2.2.2.msg.getD 0 : ℕ))

theorem settle_keygen : keygenRun (Faults.only .settleEarly) = true := by decide +kernel

theorem settle_reshare : reshareRun (Faults.only .settleEarly) false = true := by decide +kernel

def greetFour (σ : St) : List Ac :=
  [6, 7, 8].flatMap fun a => sendAs s4 3 4 a .hello :: (((σ.procs[a]?).map (·.mem)).getD []).filterMap fun y =>
    match y with
    | .made s 4 (.deal H key item) => some (.loc a (.send s 4 (.deal H key item)))
    | _ => none

def settlePhases (ks : List ℕ) : List (St → List Ac) :=
  [greetFour] ++ firstMsg 5 (some 99) ++
  [fun _ => [6, 7, 8].map fun a => ar a (.showPts s4 (.w 0)),
    fun _ => [6, 7, 8].flatMap fun a => [ar a (.showDec s4 (.w 0) [1, 2, 3] 1), ar a (.toKings s4 (.psi 0))],
    fun _ => [6, 7, 8].map fun a => ar a (.king s4 (.psi 0) [1, 2, 3] 1),
    fun σ => [6, 7, 8].flatMap fun a =>
      [ar a (.opened s4 (.psi 0) [1, 2, 3] (colsAt σ a s4 (.psi 0))), ar a (.showPts s4 (.lam 0))],
    fun _ => (ks.map fun a => ar a (.showDec s4 (.lam 0) [1, 2, 3] 1)) ++
      [6, 7, 8].map fun a => .approve a (.msg (keyOf false) 6)] ++
  decides s4 (.msg 2) (fun _ => .msg s4 2 6) [6, 7, 8] ++
  [fun _ => [6, 7, 8].map fun a => ar a (.showPts s4 (.w 1)),
    fun _ => [6, 7].flatMap fun a => [ar a (.showDec s4 (.w 1) [1, 2, 3] 1), ar a (.toKings s4 (.psi 1))]]

def sevenFrom (τ : St) (j : ℕ) : Option Z :=
  τ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨_, src, _, _, _, .toKing (.psi 1) xs⟩ => if y.x.1 = 3 ∧ src = j then xs.head? else none
    | _ => none

def challengeAt (τ : St) (a : ℕ) : Option Z :=
  (τ.procs[a]?).bind fun x => x.mem.findSome? fun y => match y with
    | .used _ (.psi 1) _ pub => some ((valsAt pub.vals (.w 1)).headD 0 + (pub.msg.getD 0 : ℕ))
    | _ => none

def readsKey (τ : St) : Bool :=
  ([1, 2, 3].all fun i => dealSentB τ 3 s4 i 4) && (heldAll τ).any fun e => match e with
    | .deal _ 1 D =>
      let x := one3.wires Faults.none s4 ⟨[D], [], none, []⟩ (one3.truePt s4 4)
      (sevenFrom τ 1).any fun y => (sevenFrom τ 2).any fun y' =>
        (challengeAt τ 6).any fun k => (challengeAt τ 7).any fun k' => decide (k ≠ k' ∧
          2 * (4 * y - (x (.a 1 1 1) + k * x (.key 0))) - 3 * (4 * y' - 2 * (x (.a 1 1 1) + k' * x (.key 0))) =
            6 * (k - k') * one3.newVal g2 ⟨2, true, 3⟩ [] (wiresOf g2 0 fun _ => 0) 0)
    | _ => false

theorem settle_sign : signRun (Faults.only .settleEarly) false (some 99) [4] (settlePhases [6])
    (fun τ => laterMsgsB τ && readsKey τ) = true := by
  decide +kernel

theorem oneChallenge_needs_stepEight : one3.Fails (Faults.only .settleEarly) State.OneChallenge :=
  fails_of_sign settle_keygen settle_reshare settle_sign fun σ τ _ h hI hO => by
    obtain ⟨u, hu, h⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 h).1
    obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
    obtain ⟨e, h1, h2, -, h3⟩ := of_decide_eq_true h
    exact h3 (congrArg (fun ms : List ℕ => ((ms.getLast?.getD 0 : ℕ) : Z))
      (hO _ 1 _ _ _ _ _ _ (h1 ▸ rfl) (h2 ▸ rfl) (had_graft_right hI (had_of_usedAll hu))
        (e ▸ had_graft_right hI (had_of_usedAll hv))).2.1)

end ControlBase

end Gyre.Async
