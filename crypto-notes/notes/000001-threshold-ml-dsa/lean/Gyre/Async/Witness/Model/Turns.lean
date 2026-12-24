import Gyre.Async.Witness.Control.EndsDef

namespace Gyre.Async

namespace Wit

def ctxR (none8 : ℕ → Bool) (p : Plan) : Ctx Z Z ℕ :=
  { ctxE false p with circ := { circE false p with
      accepts := fun _ _ vals r => !(valsAt vals (.psi r)).isEmpty && p.accepts r
      result := fun _ _ _ vals r => if none8 r then none else (valsAt vals (.lam r)).head? } }

variable {none8 : ℕ → Bool} {p : Plan} {c : Ctx Z Z ℕ} {σ : St}

theorem goodR : (ctxR none8 p).Good := { (goodE : (ctxE false p).Good) with }

theorem preFreeR : PreFree (ctxR none8 p) := (preFreeE : PreFree (ctxE false p))

abbrev ctxSigns : Ctx Z Z ℕ := ctxR (fun _ => false) plan0

def usedB (σ : St) (q : Sd → Step → Pub ℕ Z → Bool) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .used s st _ pub => q s st pub
    | _ => false

theorem usedB_sound {q : Sd → Step → Pub ℕ Z → Bool} (h : usedB σ q = true) :
    ∃ s st run pub, σ.Had (.used s st run pub) ∧ q s st pub = true := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  exact ⟨_, _, _, _, ⟨x, hx, hy⟩, h⟩

def StartedEight (c : Ctx Z Z ℕ) (σ : St) (s : Sd) (r j : ℕ) (b : Bool) : Prop :=
  ∃ run pub, σ.Had (.used s (.lam r) run pub) ∧ pub.msgs.length = j ∧
    (c.trueSignature Faults.none s pub r).isSome = b

def eightB (c : Ctx Z Z ℕ) (σ : St) (s : Sd) (r j : ℕ) (b : Bool) : Bool :=
  usedB σ fun s' st pub => decide (st = .lam r ∧ pub.msgs.length = j) && decide (s' = s) &&
    decide ((c.trueSignature Faults.none s' pub r).isSome = b)

theorem eightB_sound {s : Sd} {r j : ℕ} {b : Bool} (h : eightB c σ s r j b = true) : StartedEight c σ s r j b := by
  obtain ⟨s', st, run, pub, hu, h⟩ := usedB_sound h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, h1⟩, rfl⟩, h2⟩ := h
  exact ⟨run, pub, hu, h1, h2⟩

def twoSignedB (c : Ctx Z Z ℕ) (σ : St) (r r' : ℕ) : Bool :=
  eightB c σ (ssE σ) r 1 true && eightB c σ (ssE σ) r' 1 true

theorem not_oneSignedAttempt {r r' : ℕ} (hne : r ≠ r') (h : twoSignedB c σ r r' = true) :
    ¬ c.OneSignedAttempt Faults.none σ := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨run, pub, hu, hl, hs⟩ := eightB_sound h1
  obtain ⟨run', pub', hu', hl', hs'⟩ := eightB_sound h2
  obtain ⟨sg, hs⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨sg', hs'⟩ := Option.isSome_iff_exists.1 hs'
  exact fun hO => hne (hO _ _ _ _ _ _ _ _ _ hu hu' (hl.trans hl'.symm) hs hs').1

def turnB (c : Ctx Z Z ℕ) (σ : St) (q : Sd → Shape → Pub ℕ Z → Step → ℕ → Bool) : Bool :=
  usedB σ fun s st pub => st.attemptNo.any fun r => q s (c.shape Faults.none s 1 pub.deal) pub st r

theorem not_attemptsInTurn {q : Sd → Shape → Pub ℕ Z → Step → ℕ → Bool} (h : turnB c σ q = true)
    (hq : ∀ s η pub st r, q s η pub st r = true → ¬ c.InTurn s η pub.vals pub.msgs pub.msgs.length st r) :
    ¬ c.AttemptsInTurn Faults.none σ := by
  obtain ⟨s, st, run, pub, hu, h⟩ := usedB_sound h
  obtain ⟨r, hr, h⟩ := (Option.any_eq_true _ _).1 h
  exact fun hT => hq _ _ _ _ _ h (hT.1 s st run pub r hu hr).2.2.2

def frameB (σ : St) (q : ℕ → Frame ℕ Z → Bool) : Bool :=
  σ.net.any fun y => match y.x.2 with
    | .frame fr => q y.p fr
    | _ => false

theorem frameB_sound {q : ℕ → Frame ℕ Z → Bool} (h : frameB σ q = true) :
    ∃ y ∈ σ.net, ∃ fr, y.x.2 = .frame fr ∧ q y.p fr = true := by
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  split at h
  · exact ⟨y, hy, _, ‹_›, h⟩
  · cases h

def showsEight (r : ℕ) : List (St → List Ac) := [fun σ => [ar 0 (.showPts (ssE σ) (.lam r))]]

end Wit

end Gyre.Async
