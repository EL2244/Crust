import Sponge.Sha
import Small.TopReal
import Small.TopMain
import Lang.LogicRefl
/-! The lowered text of kem_sha on oracles, and what its runs reveal. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- c and then k, as a chain. -/
def Ir.Code.onto : Code → Code → Code
  | .skip, k => k
  | .seq a b, k => a.onto (b.onto k)
  | .ite c a b x y, k => .seq (.ite c a b (x.onto .skip) (y.onto .skip)) k
  | c, k => .seq c k
theorem andThen_assoc (x : Out) (f g : Ir.St → Out) : (x.andThen f).andThen g = x.andThen fun s => (f s).andThen g := by
  rcases x with _ | ⟨t, _ | _, s⟩
  · rfl
  · show Out.andThen ((f s).map _) g = ((f s).andThen g).map _
    rcases f s with _ | ⟨t', _ | _, s'⟩
    · rfl
    · show (g s').map _ = ((g s').map _).map _
      cases g s' <;> simp
    · rfl
  · rfl
theorem andThen_nil (s : Ir.St) (k : Ir.St → Out) : Out.andThen (some ([], false, s)) k = k s := by
  show (k s).map _ = _
  cases k s <;> rfl
theorem andThen_skip (x : Out) : (x.andThen fun s => some ([], false, s)) = x := by
  rcases x with _ | ⟨t, _ | _, s⟩
  · rfl
  · show some (t ++ [], false, s) = _
    rw [List.append_nil]
  · rfl
variable {E : Env} {en : Fn → Nat → Ir.St → Out} {fp fr : Nat}
theorem exec_seq' (a b : Code) : exec E en fp fr (.seq a b) = fun s => (exec E en fp fr a s).andThen (exec E en fp fr b) :=
  funext fun _ => by rw [Ir.exec]
theorem exec_skip' : exec E en fp fr .skip = fun s => some ([], false, s) := funext fun _ => by rw [Ir.exec]
theorem exec_onto (c : Code) : ∀ k, exec E en fp fr (c.onto k) = exec E en fp fr (.seq c k) := by
  induction c with
  | skip => intro k; funext s; rw [Code.onto, exec_seq', exec_skip']; exact (andThen_nil ..).symm
  | seq a b iha ihb =>
    intro k; funext s
    rw [Code.onto, iha, exec_seq', ihb, exec_seq' (.seq a b), exec_seq' a b, exec_seq' b k]
    exact (andThen_assoc ..).symm
  | ite c a b x y ihx ihy =>
    intro k; funext s
    have e : ∀ z, exec E en fp fr (.seq z .skip) = exec E en fp fr z := fun z => by
      funext s; rw [exec_seq', exec_skip']; exact andThen_skip _
    have hx := (ihx .skip).trans (e x)
    have hy := (ihy .skip).trans (e y)
    rw [Code.onto, exec_seq', exec_seq']
    simp only [Ir.exec, hx, hy]
  | _ => intro k; rfl

def atVar (v : Nat) : Ref := ⟨some v, none, 0, 0⟩
/-- The call of a hash function on a and b. -/
def callTwo (f : Nat) (k : Code) : Code := .seq (.ins (.lea 10 (atVar 6))) (.seq (.ins (.lea 11 (atVar 8))) (.seq (.ins (.lea 12 (atVar 4)))
  (.seq (.call f [.var 0, .var 10, .var 7, .var 11, .var 9, .var 12, .var 5] none) k)))
def pairTest (r d : Nat) (x y : Code) : Code := .seq (.ins (.set .eq 10 (.var 1) (.lit r))) (.seq (.ins (.set .eq 11 (.var 2) (.lit d)))
  (.seq (.ins (.alu .and 32 12 (.var 10) (.var 11))) (.seq (.ite .ne (.var 12) (.lit 0) x y) .skip)))
def askCall (t : Nat) : Code := .seq (.ins (.lea 10 (atVar 4))) (.seq (.ins (.lea 11 (atVar 6))) (.seq (.ins (.lea 12 (atVar 8)))
  (.seq (.call (key "kem_ask") [.var 0, .lit t, .var 10, .var 5, .var 11, .var 7, .var 12, .var 9] none) .skip)))
def hkey (d : Dom) (n : Nat) : Nat := key (hasher d n).head.name
def shaRest : Code := pairTest 136 31 (callTwo (hkey .shake256 2) .skip) (pairTest 136 6 (callTwo (hkey .shake256 2) (askCall 0))
  (pairTest 72 6 (callTwo (hkey .shake256 2) (askCall 1)) (.seq (.ins (.alu .div 64 10 (.var 3) (.var 3))) (.seq (.ins (.mov 3 (.var 10))) .skip))))
def shaBody : Code := .seq (.ins (.mov 3 (.lit 0))) (.seq (.ins (.set .eq 10 (.var 1) (.lit 168))) (.seq (.ins (.set .eq 11 (.var 2) (.lit 31)))
  (.seq (.ins (.alu .and 32 12 (.var 10) (.var 11))) (.seq (.ins (.set .lt 13 (.var 7) (.lit 168))) (.seq (.ins (.alu .and 32 14 (.var 12) (.var 13)))
  (.seq (.ins (.alu .sub 64 15 (.lit 168) (.var 7))) (.seq (.ins (.set .lt 16 (.var 9) (.var 15))) (.seq (.ins (.alu .and 32 17 (.var 14) (.var 16)))
  (.seq (.ite .ne (.var 17) (.lit 0) (callTwo (hkey .shake128 2) .skip) shaRest) .skip)))))))))
def askBody : Code := .seq (.zero 16 176) (.seq (.ins (.put 1 ⟨none, none, 0, 184⟩ (.var 1))) (.seq (.ins (.lea 8 ⟨none, none, 0, 16⟩))
  (.seq (.ins (.lea 9 (atVar 4))) (.seq (.ins (.lea 10 (atVar 6))) (.seq (.ins (.lea 11 (atVar 2)))
  (.seq (.call (hkey .shake128 3) [.var 0, .var 8, .lit 169, .var 9, .var 5, .var 10, .var 7, .var 11, .var 3] none) .skip))))))
def lastPart : Code → Code × Code | .seq z r => (z, r.onto .skip) | c => (c, c)
theorem sha_form {C : Cfg} {g : Nat} (hv : C.vec KCode.Ora.kem_sha = none) (hg : C.gap.lookup (key KCode.Ora.kem_sha.head.name) = some g) :
    (fnOf C KCode.Ora.kem_sha).map (fun q => (q.ps, q.res, q.frame, lastPart q.body)) =
      some ([0, 1, 2, 4, 5, 6, 7, 8, 9], .lit 0, g + 0, if g < g + 0 then .zero g (g + 0 - g) else .skip, shaBody) := by
  unfold fnOf lowFn frameOf
  rw [hv, hg]
  kernel_rfl
theorem ask_form {C : Cfg} (hv : C.vec KCode.Ora.kem_ask = none) (hg : C.gap.lookup (key KCode.Ora.kem_ask.head.name) = some 16) :
    (fnOf C KCode.Ora.kem_ask).map (fun q => (q.ps, q.res, q.frame, q.body.onto .skip)) = some ([0, 1, 2, 3, 4, 5, 6, 7], .lit 0, 192, askBody) := by
  unfold fnOf lowFn frameOf
  rw [hv, hg]
  kernel_rfl

variable {s : Ir.St} {k : Code} {r : Events × Bool × Ir.St}
theorem quiet_inv {i : Ins} (hi : i.loud = false) (h : exec E en fp fr (.seq (.ins i) k) s = some r) :
    ∃ x, i.run E.base fp s = some x ∧ exec E en fp fr k x.1 = some r := by
  rw [exec_seq'] at h
  simp only [Ir.exec, hi] at h
  cases e : i.run E.base fp s with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; exact ⟨x, rfl, (andThen_nil ..).symm.trans h⟩
theorem mov_inv {d a} (h : exec E en fp fr (.seq (.ins (.mov d a)) k) s = some r) : exec E en fp fr k (s.set d (a.val s)) = some r := by
  obtain ⟨x, e, h⟩ := quiet_inv rfl h
  cases e; exact h
theorem set_inv {c d a b} (h : exec E en fp fr (.seq (.ins (.set c d a b)) k) s = some r) :
    exec E en fp fr k (s.set d (c.holds (a.val s) (b.val s)).toNat) = some r := by
  obtain ⟨x, e, h⟩ := quiet_inv rfl h
  simp only [Ins.run] at e
  split at e <;> cases e
  have k : ∀ v : Bool, bit (v = true) = v.toNat := fun v => by cases v <;> rfl
  rw [← k]; exact h
theorem alu_inv {op w d a b} (hi : Ir.loud w op = false) (h : exec E en fp fr (.seq (.ins (.alu op w d a b)) k) s = some r) :
    exec E en fp fr k (s.set d (op.eval w (a.val s % 2 ^ w) (b.val s % 2 ^ w))) = some r := by
  obtain ⟨x, e, h⟩ := quiet_inv (i := .alu op w d a b) hi h
  simp only [Ins.run] at e
  split at e <;> cases e
  exact h
theorem lea_inv {d a} (h : exec E en fp fr (.seq (.ins (.lea d a)) k) s = some r) : exec E en fp fr k (s.set d (a.at fp s)) = some r := by
  obtain ⟨x, e, h⟩ := quiet_inv rfl h
  simp only [Ins.run] at e
  split at e <;> cases e
  exact h
theorem ite_inv {v x y t z s'} (h : exec E en fp fr (.seq (.ite .ne (.var v) (.lit 0) x y) .skip) s = some (t, z, s')) :
    ∃ u, s.var v ≠ 0 ∧ t = .leak [1] :: u ∧ exec E en fp fr x s = some (u, z, s') ∨
      t = .leak [0] :: u ∧ exec E en fp fr y s = some (u, z, s') := by
  rw [exec_seq', exec_skip'] at h
  have h := (andThen_skip _).symm.trans h
  rw [Ir.exec] at h
  split at h
  case isFalse => cases h
  obtain ⟨⟨u, z', s2⟩, e, e'⟩ := Option.map_eq_some_iff.1 h
  cases e'
  by_cases c : s.var v = 0
  · have : Cond.holds (Opd.val s (.var v)) (Opd.val s (.lit 0)) .ne = false := by simp [Cond.holds, Opd.val, c]
    rw [this] at e ⊢
    exact ⟨u, .inr ⟨rfl, e⟩⟩
  · have : Cond.holds (Opd.val s (.var v)) (Opd.val s (.lit 0)) .ne = true := by simp [Cond.holds, Opd.val, c]
    rw [this] at e ⊢
    exact ⟨u, .inl ⟨c, rfl, e⟩⟩
theorem Same.set' {s0 : Ir.St} {d : Nat} (h : Same 10 s0 s) (hd : 10 ≤ d) (v : Nat) : Same 10 s0 (s.set d v) :=
  ⟨h.mem, h.read, h.write, h.done, fun y hy => (if_neg (by omega)).trans (h.var y hy)⟩
theorem same_self : Same 10 s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem bit_and (p q : Bool) : Alu.eval 32 (p.toNat % 2 ^ 32) (q.toNat % 2 ^ 32) .and = (p && q).toNat := by cases p <;> cases q <;> rfl
theorem bit_ne {p : Bool} (h : p.toNat ≠ 0) : p = true := by cases p; exact absurd rfl h; rfl
theorem var_upd (d v y : Nat) : (s.set d v).var y = if y = d then v else s.var y := rfl
theorem same3 (a b c : Nat) : Same 10 s (((s.set 10 a).set 11 b).set 12 c) :=
  ((same_self.set' (d := 10) (by decide) a).set' (d := 11) (by decide) b).set' (d := 12) (by decide) c
theorem test_inv {a b x y t z s'} (h : exec E en fp fr (pairTest a b x y) s = some (t, z, s')) :
    ∃ s1 u, Same 10 s s1 ∧ (s.var 1 = a ∧ s.var 2 = b ∧ t = .leak [1] :: u ∧ exec E en fp fr x s1 = some (u, z, s') ∨
      t = .leak [0] :: u ∧ exec E en fp fr y s1 = some (u, z, s')) := by
  obtain ⟨u, h⟩ := ite_inv (alu_inv rfl (set_inv (set_inv h)))
  refine ⟨_, u, same3 _ _ _, h.imp (fun ⟨c, h⟩ => ?_) id⟩
  simp only [var_upd, Opd.val, if_true, Nat.reduceEqDiff, if_false, bit_and] at c
  replace c := bit_ne c
  simp only [Cond.holds, Bool.and_eq_true, decide_eq_true_eq] at c
  exact ⟨c.1, c.2, h⟩
theorem two_inv {f d} (hP : E.P f = some (.hook d 2)) (h : exec E en fp fr (callTwo f k) s = some r) :
    ∃ s1, Same 10 s s1 ∧ (hook E d 2 [s.var 0, s.var 6, s.var 7, s.var 8, s.var 9, s.var 4, s.var 5] s1).andThen (exec E en fp fr k) = some r := by
  have h := lea_inv (lea_inv (lea_inv h))
  rw [exec_seq'] at h
  simp only [Ir.exec, hP, if_true, List.map_cons, List.map_nil, var_upd, Opd.val, Ref.at, atVar, Nat.reduceEqDiff, if_false, Option.elim,
    Nat.zero_shiftLeft, Nat.add_zero] at h
  exact ⟨_, same3 _ _ _, h⟩
theorem put_inv {n a v t z s'} (h : exec E en fp fr (.seq (.ins (.put n a v)) k) s = some (t, z, s')) :
    ∃ u, t = .leak [a.at fp s] :: u ∧ exec E en fp fr k { s with mem := store s.mem (a.at fp s) (v.val s) n } = some (u, z, s') := by
  rw [exec_seq'] at h
  simp only [Ir.exec, Ins.run, Ins.loud, if_true] at h
  split at h
  · obtain ⟨⟨u, z', s2⟩, e, e'⟩ := Option.map_eq_some_iff.1 (show Option.map _ _ = _ from h)
    cases e'; exact ⟨u, rfl, e⟩
  · cases h
theorem first_inv {t z s'} (h : exec E en fp fr shaBody s = some (t, z, s')) :
    ∃ s1 u, Same 10 (s.set 3 0) s1 ∧ (s.var 1 = 168 ∧ s.var 2 = 31 ∧ (s.var 7 < 2 ^ 64 → s.var 7 + s.var 9 < 168) ∧ t = .leak [1] :: u ∧
      exec E en fp fr (callTwo (hkey .shake128 2) .skip) s1 = some (u, z, s') ∨ t = .leak [0] :: u ∧ exec E en fp fr shaRest s1 = some (u, z, s')) := by
  obtain ⟨u, h⟩ := ite_inv (alu_inv rfl (set_inv (alu_inv rfl (alu_inv rfl (set_inv (alu_inv rfl (set_inv (set_inv (mov_inv h)))))))))
  refine ⟨_, u, (((((same3 _ _ _).set' (d := 13) (by decide) _).set' (d := 14) (by decide) _).set' (d := 15) (by decide) _).set'
    (d := 16) (by decide) _).set' (d := 17) (by decide) _, h.imp (fun ⟨c, h⟩ => ?_) id⟩
  simp only [var_upd, Opd.val, if_true, Nat.reduceEqDiff, if_false, bit_and] at c
  replace c := bit_ne c
  simp only [Cond.holds, Bool.and_eq_true, decide_eq_true_eq, Alu.eval] at c
  have c3 : s.var 7 < 168 := c.1.2
  have c4 : s.var 9 < (168 % 2 ^ 64 + 2 ^ 64 - s.var 7 % 2 ^ 64) % 2 ^ 64 := of_decide_eq_true c.2
  have c5 : (168 % 2 ^ 64 + 2 ^ 64 - s.var 7 % 2 ^ 64) % 2 ^ 64 = 168 - s.var 7 := by
    generalize s.var 7 = w at c3
    omega
  exact ⟨c.1.1.1, c.1.1.2, fun _ => by rw [c5] at c4; omega, h⟩
theorem hook_inv {d n vs} (h : hook E d n vs s = some r) : inside s.write (vs.getD (2 * n + 1) 0) (vs.getD (2 * n + 1 + 1) 0) = true ∧
    (∀ j < n, apart (vs.getD (2 * j + 1) 0, vs.getD (2 * j + 1 + 1) 0) (vs.getD (2 * n + 1) 0, vs.getD (2 * n + 1 + 1) 0) ∧
      inside (s.read ++ s.write) (vs.getD (2 * j + 1) 0) (vs.getD (2 * j + 1 + 1) 0) = true) ∧
    r = ([.leak vs, .hash d ((List.range n).map fun j => vs.getD (2 * j + 1 + 1) 0) (vs.getD (2 * n + 1 + 1) 0)], false,
      { s with mem := splice s.mem (vs.getD (2 * n + 1) 0) (stream E.O d ((List.range n).map fun j =>
        bytes s.mem (vs.getD (2 * j + 1) 0) (vs.getD (2 * j + 1 + 1) 0)).flatten (vs.getD (2 * n + 1 + 1) 0)).toArray }) := by
  simp only [hook, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, g, parts, e1, e2⟩ := h
  obtain ⟨-, -, g3, g4⟩ := guard_gives g
  cases e2
  obtain ⟨rfl, hin⟩ := mapM_bytes e1
  refine ⟨g3, fun j hj => ⟨g4 j hj, hin j (List.mem_range.2 hj)⟩, ?_⟩
  simp only [List.map_map, Function.comp_def, length_bytes']
theorem hook2_inv {d io a la b lb o lo} (h : hook E d 2 [io, a, la, b, lb, o, lo] s = some r) : inside s.write o lo = true ∧
    (apart (a, la) (o, lo) ∧ inside (s.read ++ s.write) a la = true) ∧ (apart (b, lb) (o, lo) ∧ inside (s.read ++ s.write) b lb = true) ∧
    r = ([.leak [io, a, la, b, lb, o, lo], .hash d [la, lb] lo], false,
      { s with mem := splice s.mem o (stream E.O d (bytes s.mem a la ++ bytes s.mem b lb) lo).toArray }) := by
  obtain ⟨x, y, z⟩ := hook_inv h
  refine ⟨x, y 0 (by decide), y 1 (by decide), z.trans ?_⟩
  rw [← List.append_nil (bytes s.mem b lb)]; rfl
theorem hook3_inv {d io c lc a la b lb o lo} (h : hook E d 3 [io, c, lc, a, la, b, lb, o, lo] s = some r) :
    r = ([.leak [io, c, lc, a, la, b, lb, o, lo], .hash d [lc, la, lb] lo], false,
      { s with mem := splice s.mem o (stream E.O d (bytes s.mem c lc ++ (bytes s.mem a la ++ bytes s.mem b lb)) lo).toArray }) := by
  refine (hook_inv h).2.2.trans ?_
  rw [← List.append_nil (bytes s.mem b lb)]; rfl
theorem zero_inv {o l} (h : exec E en fp fr (.seq (.zero o l) k) s = some r) :
    exec E en fp fr k { s with mem := zeroed s.mem (fp + o) l, write := (fp + o, l) :: s.write } = some r := by
  rw [exec_seq'] at h
  have h : Out.andThen (exec E en fp fr (.zero o l) s) (exec E en fp fr k) = some r := h
  rw [Ir.exec, andThen_nil] at h
  exact h
attribute [local irreducible] bytes splice store zeroed stream in
/-- The body of kem_ask on the frame at fp. -/
theorem ask_inv {t z s'} (hP : E.P (hkey .shake128 3) = some (.hook .shake128 3)) (h : exec E en fp fr askBody s = some (t, z, s')) :
    let M := store (zeroed s.mem (fp + 16) 176) (fp + 184) (s.var 1) 1
    z = false ∧ t = [.leak [fp + 184], .leak [s.var 0, fp + 16, 169, s.var 4, s.var 5, s.var 6, s.var 7, s.var 2, s.var 3],
      .hash .shake128 [169, s.var 5, s.var 7] (s.var 3)] ∧ s'.done = s.done ∧ s'.mem = splice M (s.var 2)
      (stream E.O .shake128 (bytes M (fp + 16) 169 ++ (bytes M (s.var 4) (s.var 5) ++ bytes M (s.var 6) (s.var 7))) (s.var 3)).toArray := by
  replace h := put_inv (zero_inv h)
  obtain ⟨u, rfl, h⟩ := h
  replace h := lea_inv (lea_inv (lea_inv (lea_inv h)))
  rw [exec_seq', exec_skip'] at h
  have h := (andThen_skip _).symm.trans h
  simp only [Ir.exec, hP, if_true, List.map_cons, List.map_nil, var_upd, Opd.val, Ref.at, atVar, Nat.reduceEqDiff, if_false, Option.elim,
    Nat.zero_shiftLeft, Nat.add_zero] at h
  have e := hook3_inv h
  cases e
  intro M
  refine ⟨rfl, rfl, rfl, ?_⟩
  first | rfl | (simp only [mem_set, M]; done) | (simp only [mem_set, M]; rfl)
end Small
