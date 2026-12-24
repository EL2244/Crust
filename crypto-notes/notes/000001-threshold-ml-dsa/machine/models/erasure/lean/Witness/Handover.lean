import LcMain
set_option linter.unusedSectionVars false
namespace Lc
variable {H D K : Type} {n : Nat} [DecidableEq H] [DecidableEq D] [DecidableEq K]
variable (S : Setting H D K (Fin n)) (o : Opts) (s : St H D K (Fin n))

instance (c : D) : Decidable (isRS S c) := by unfold isRS; infer_instance
instance (h : H) (k : K) (c : D) : Decidable (below S s h k c) := by unfold below; infer_instance
instance (h : H) (c : D) (k : K) : Decidable (holdsFor S s h c k) := by unfold holdsFor; infer_instance
instance (h : H) (c : D) (k : K) : Decidable (otherKey S s h c k) := by unfold otherKey; infer_instance
instance (r : Fin n) (m : Nat) : Decidable (allNew S s r m) := by unfold allNew; infer_instance
instance (r : Fin n) (m : Nat) (W : List H) : Decidable (oldOK S s r m W) := by unfold oldOK; infer_instance
instance (h : H) (c : D) : Decidable (hasSecret S s h c) := by unfold hasSecret; infer_instance
instance (c : D) : Decidable (cleared S s c) := by unfold cleared; infer_instance
instance (h : H) (c : D) : Decidable (exempt S o s h c) := by unfold exempt; infer_instance
instance (h : H) (r : Fin n) (W : List H) : Decidable (writeOK S o s h r W) := by unfold writeOK; infer_instance
instance (r : Fin n) : Decidable (whole S s r) := by unfold whole; infer_instance
instance (r : Fin n) : Decidable (stands S s r) := by unfold stands; infer_instance
instance guardDec : (a : Act H D K (Fin n)) → Decidable (guard S o s a)
  | .apprKG .. | .apprNew .. | .apprOld .. | .admitN .. | .admitO .. | .echoN .. | .echoO .. | .deal ..
  | .store .. | .cut .. | .echoS .. | .mark .. | .report .. | .reportOnly .. | .make .. | .heal .. | .revert .. | .timer ..
  | .admitB .. | .sign .. | .getFile ..
  | .ret1 .. | .ret2 .. | .ret3 .. | .ret4 .. | .endOnly .. | .giveUp .. | .gA .. | .gB .. | .gC ..
  | .crash .. | .damage .. | .lose .. | .loseKey .. | .corrupt .. => by unfold guard; infer_instance

def check (p : St H D K (Fin n) → Bool) : St H D K (Fin n) → List (Act H D K (Fin n)) → Bool
  | s, [] => p s
  | s, a :: l => decide (guard S o s a) && check p (eff S o s a) l

theorem check_reach (p : St H D K (Fin n) → Bool) : ∀ (l : List (Act H D K (Fin n))) (s : St H D K (Fin n)),
    Reach S o s → check S o p s l = true → ∃ t, Reach S o t ∧ p t = true
  | [], s, h, hc => ⟨s, h, hc⟩
  | a :: l, s, h, hc => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact check_reach p l _ (Reach.step s a h hc.1) hc.2

end Lc
namespace Lc.Ex
abbrev A := Act (Fin 7) (Fin 3) (Fin 2) (Fin 4)
abbrev Set' := Setting (Fin 7) (Fin 3) (Fin 2) (Fin 4)

def S : Set' where
  mem := fun c => if c = 0 then [0, 1, 2] else if c = 1 then [3, 4, 5, 6] else [3, 4, 5]
  T := fun _ => 3
  f := fun _ => 1
  ord := fun c => c.val
  tgt := fun r => if r = 1 then 1 else if r = 2 then 2 else 0
  key := fun r => if r = 3 then 1 else 0
  src := fun r => if r = 0 ∨ r = 3 then none else some 0
  fit := fun _ => true
  prot := fun _ => true

theorem wf : S.WF := ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

def prim : Opts :=
  { clearRes := true, gEnd := false, rEnd := false, dmgOn := true, anyOld := false, timer := false, lose := false,
    atomic := false, noMark := false, shareFirst := false, cntFile := false, always := false, recGo := false,
    noRetest := false, lazy := false, weakFile := false }
theorem prim_ok : prim.Primary := by simp [Opts.Primary, prim]
def each (l : List (Fin 7)) (f : Fin 7 → List A) : List A := l.flatMap f
def olds : List (Fin 7) := [0, 1, 2]

def gen (r : Fin 4) (l : List (Fin 7)) : List A :=
  each l (fun h => [.apprKG h r, .admitN h r]) ++ each l (fun h => [.echoN h r]) ++
  each l (fun h => [.store h r [], .echoS h r]) ++ each l (fun h => [.mark h r, .report h r])
def keygen : List A := gen 0 olds ++ each olds (fun h => [.admitB h 0]) ++ [.make 0 [], .sign 0 olds]

def start (r : Fin 4) (news : List (Fin 7)) : List A :=
  each news (fun h => [.apprNew h r 0, .admitN h r]) ++ each olds (fun h => [.apprOld h r 0, .admitO h r 0]) ++
  each news (fun h => [.echoN h r]) ++ each olds (fun h => [.echoO h r 0])
def deals (r : Fin 4) : List A := each olds (fun h => [.deal h r 0 olds]) ++ [.make r olds]
def finish (r : Fin 4) (news signers : List (Fin 7)) : List A :=
  each news (fun h => [.store h r olds, .echoS h r]) ++ each news (fun h => [.mark h r, .report h r, .admitB h r]) ++
  [.sign r signers]
def retire (h : Fin 7) (c : Fin 3) (r : Fin 4) : List A :=
  [.getFile h r, .ret1 h c r, .ret2 h c r, .ret3 h c r, .ret4 h c r]

def move : List A :=
  keygen ++ [.corrupt 5 1 true true] ++ start 1 [3, 4, 6] ++ deals 1 ++ finish 1 [3, 4, 6] [3, 4, 5] ++
  [.getFile 0 1, .ret1 0 0 1, .ret2 0 0 1, .crash 0] ++ retire 0 0 1 ++ retire 1 0 1 ++ retire 2 0 1

theorem full_move : ∃ t, Reach S prim t ∧ (t.kf 1 && decide (stands S t 1) && !decide (whole S t 0) &&
    decide (∀ h ∈ olds, t.share h 0 = none ∧ t.keys h 0 = false ∧ t.erased h 0 = true ∧ t.adv h 0 = false) && t.cap 5 1) = true :=
  check_reach S prim _ move init .init (by decide +kernel)

def SH : Set' := { S with T := fun _ => 2 }
theorem wfH : SH.WF := ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩
theorem move_H : ∃ t, Reach SH { prim with always := true } t ∧ (t.kf 1 && decide (stands SH t 1) &&
    decide (t.share 0 0 = none ∧ t.share 1 0 = none) && t.cnt 5 1 && t.cnt 2 0) = true :=
  check_reach SH _ _ (keygen ++ [.corrupt 5 1 true true] ++ start 1 [3, 4, 6] ++ deals 1 ++
    finish 1 [3, 4, 6] [3, 5] ++ [.corrupt 2 0 true true] ++ retire 0 0 1 ++ retire 1 0 1) init .init (by decide +kernel)

theorem keys_go_without_certificate : ∃ t, Reach S prim t ∧
    (decide (t.keys 3 1 = false ∧ t.adv 3 1 = false) && !t.kf 1 && !t.kf 2 && !t.kf 3) = true :=
  check_reach S prim _ (keygen ++ start 1 [3, 4, 5, 6] ++ [.giveUp 1, .gA 3 1, .gB 3 1]) init .init (by decide +kernel)

#check @Lc.erase_needs_newer
#print axioms full_move
#print axioms move_H
#print axioms keys_go_without_certificate
#print axioms Lc.erase_needs_newer
end Lc.Ex
