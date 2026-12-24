import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def hsFour (σ : St) : Sd := reshareE (blankE σ) committee1

def reshareWithFour : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.committee committee1),
      .approve a (.task .reshare 6 (some (blankE σ)) committee2 committee1)]) ++
    reading (.opn (hsFour σ)) ++ each fun a => [.loc a (.join (hsFour σ))]] ++
  dealing hsFour ++ giving hsFour 4 ++ deciding hsFour .fix (fun σ => .fix (hsFour σ) (acksOf σ (hsFour σ))) ++
  opening hsFour .coms ++ opening hsFour .rho ++ opening hsFour .pub ++ showing hsFour committee2

def keyedFour (σ : St) : Out ℕ Z := (madeOut σ (hsFour σ)).getD ⟨hsFour σ, ⟨committee1, none, [], []⟩⟩

def ssFour (σ : St) : Sd := ⟨⟨0, .sign, Committee.empty, 7, 1, [some 0, some 1, some 2, some 9]⟩, (keyedFour σ).chain⟩

def fourSends (σ : St) (a : ℕ) (pay : Pay ℕ Z) : Ac := .inject a 3 (.frame ⟨ssFour σ, 4, 9, a + 1, a, pay⟩)

def dealFour (σ : St) : Entry ℕ Z :=
  .deal (ssFour σ) 1 (stmtsAt σ (ssFour σ) 1 [1, 2, 3] ++ [(4, ⟨ssFour σ, 1, 4, 9, 1,
    ([0, 1, 2].map fun a => ((σ.procs[a]?).bind (·.dealtHd (ssFour σ) 1)).map fun H => ⟨H, true, false⟩) ++ [none]⟩)])

def signFour : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.task .sign 7 (some (keyedFour σ)) committee1 Committee.empty),
      .approve a (.msg ((keyedFour σ).body.key.getD (0, 0)) 5)]) ++
    reading (.opn (ssFour σ)) ++ each fun a => [.loc a (.join (ssFour σ))],
    fun σ => each fun a => [fourSends σ a .hello]] ++
  (dealing ssFour).take 2 ++ deciding ssFour (.deal 1) dealFour ++ deciding ssFour (.msg 1) fun σ => .msg (ssFour σ) 1 5

def toSignFour : List (St → List Ac) := keygenPhasesE ++ reshareWithFour ++ signFour

def fourGot (σ : St) (g : ℕ) (st : Step) (h : ℕ) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame fr => if y.x.1 = 3 ∧ fr.sid = ssFour σ ∧ fr.src = h ∧ fr.pay.name = (g, some st, 1, 0) then
        match fr.pay with
        | .toKing _ xs | .fromKing _ _ xs | .shown _ xs => xs.head?
        | _ => none
      else none
    | _ => none

def fourReads (σ : St) (g : ℕ) (st : Step) : Option Z :=
  (fourGot σ g st 1).bind fun y1 => (fourGot σ g st 2).map fun y2 => 2 * y1 - y2

def heldOne (σ : St) (s : Sd) : Option (Stmts ℕ Z) :=
  σ.procs.findSome? fun x => x.mem.findSome? fun y => match y with
    | .held (.deal s' b D) => if s' = s ∧ b = 1 then some D else none
    | _ => none

def fourDealt (σ : St) (i : ℕ) : Option (List Z × List Z) :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, src, _, dst, _, .deal _ key item⟩ =>
      if y.x.1 = 3 ∧ s = ssFour σ ∧ src = i ∧ dst = 4 then some (key, item) else none
    | _ => none

def fourWires (σ : St) : Option (Wire → Z) :=
  if [1, 2, 3].all fun i => (fourDealt σ i).isSome then (heldOne σ (ssFour σ)).map fun D =>
    (ctxE false plan0).wires Faults.none (ssFour σ) ⟨[D], [], none, []⟩ fun i H v =>
      ((fourDealt σ i).map fun d => (ctxE false plan0).ptFrom (ssFour σ) i H 4 d.1 d.2 v).getD 0
  else none

def keyFromSevens (σ : St) (r : ℕ) (m1 m2 : Z) : Option Z :=
  (fourWires σ).bind fun x => (fourReads σ 16 (.w r)).bind fun w =>
    (fourGot σ 10 (.psi r) 1).bind fun y1 => (fourGot σ 10 (.psi r) 2).map fun y2 =>
      17 * (m1 - m2) * (2 * (4 * y1 - (x (.a 1 r 1) + (w + m1) * x (.key 0))) -
        3 * (4 * y2 - 2 * (x (.a 1 r 1) + (w + m2) * x (.key 0))))

def secondMsg (a : ℕ) : List (St → List Ac) :=
  [fun σ => (each fun b => [.approve b (.msg ((keyedFour σ).body.key.getD (0, 0)) 6)]) ++
      reading (.msg (ssFour σ) 2 6) ++ each fun b => [.loc b (.echo (ssFour σ) (.msg 2))],
    fun σ => [.loc a (.hold (ssFour σ) (.msg 2))]]

def sevensFour (r : ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.showPts (ssFour σ) (.w r))],
    fun σ => [0, 1].flatMap fun a =>
      [ar a (.showDec (ssFour σ) (.w r) [1, 2, 3] 1), ar a (.toKings (ssFour σ) (.psi r))]]

def twoSevensB (σ : St) (s : Sd) (r : ℕ) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .used s' st _ pub => σ.procs.any fun x' => x'.mem.any fun y' => match y' with
        | .used s'' st' _ pub' => decide (s' = s ∧ s'' = s ∧ st = .psi r ∧ st' = .psi r ∧
            valsAt pub.vals (.w r) = valsAt pub'.vals (.w r) ∧ ((pub.msg.getD 0 : ℕ) : Z) ≠ (pub'.msg.getD 0 : ℕ))
        | _ => false
    | _ => false

theorem not_oneChallenge_sevens {σ : St} {s : Sd} {r : ℕ} (h : twoSevensB σ s r = true) : ¬ σ.OneChallenge :=
  fun hO => by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  split at h
  · obtain ⟨x', hx', h⟩ := List.any_eq_true.1 h
    obtain ⟨y', hy', h⟩ := List.any_eq_true.1 h
    split at h
    · obtain ⟨rfl, rfl, rfl, rfl, -, h⟩ := of_decide_eq_true h
      exact h (congrArg (fun ms : List ℕ => ((ms.getLast?.getD 0 : ℕ) : Z))
        (hO _ r _ _ _ _ _ _ rfl rfl ⟨x, hx, hy⟩ ⟨x', hx', hy'⟩).2.1)
    · cases h
  · cases h

def twiceTest (σ : St) (r : ℕ) (m1 m2 : Z) : Bool :=
  twoSevensB σ (ssFour σ) r && (twoB σ (ssFour σ) r && originB σ (ssFour σ)) &&
    decide (keyFromSevens σ r m1 m2 = some keygenS1)

theorem twice_oneChallenge {σ : St} {r : ℕ} {m1 m2 : Z} (h : twiceTest σ r m1 m2 = true) : ¬ σ.OneChallenge := by
  simp only [twiceTest, Bool.and_eq_true] at h
  exact not_oneChallenge_sevens h.1.1

theorem twice_keyHidden {c : Ctx Z Z ℕ} {σ : St} {r : ℕ} {m1 m2 : Z} (h : twiceTest σ r m1 m2 = true) :
    ¬ c.KeyHidden Faults.none σ := by
  simp only [twiceTest, Bool.and_eq_true] at h
  exact not_keyHidden_of (.inr (twoReads_of h.1.2.1)) h.1.2.2

end Wit

end Gyre.Async
