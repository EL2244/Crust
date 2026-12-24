import Sylvanite.Spec.Traced.PwMarked.Defs
import Sylvanite.Spec.Code.Pw.LimitBlindPlay
import Sylvanite.Spec.Leak.Extra
import Sylvanite.Proof.Leak.MarksAll
import Sylvanite.Proof.Leak.MarksTokens
import Sylvanite.Proof.Impl.Tokens.MachineDir
import Sylvanite.Proof.Leak.Final.Dict
import Sylvanite.Proof.Impl.Pw.RaidPlays
import Sylvanite.Proof.Impl.Pw.RecoverApi
import Sylvanite.Proof.Math.Passwords.InstAll
import Sylvanite.Proof.Impl.Pw.LimitPlay
import Sylvanite.Proof.Leak.PasswordsRecord
import Sylvanite.Proof.Leak.PasswordsPorter
import Sylvanite.Spec.Code.Pw.YardPlay
import Sylvanite.Proof.Impl.Pw.Faults
/-!
What the traces of code/pw/src/porter.rs show, on every host and hash layer: whether a check found a record, whether its
key is retired, whether it is stale, a length, and whether the last step failed.
-/
open Aeneas Aeneas.Std sylvanite_pw PMF ENNReal
namespace Sylvanite.Impl.Pw.PorterShows
open Sylvanite.Pw Sylvanite.Pw.Harden Final Final.Model Leak Leak.Of.sylvanite_pw HardenPlay Sylvanite.Comp
open WebPlay (flaky ledger Shelf)
open AccountPlay (shelf)

set_option linter.unusedSimpArgs false

/-! ### Read from the end -/

/-- Whether there is a record that can open, whether the key is retired, and whether the record is stale. -/
def kind (t : Trace) : Bool × Bool × Bool := match t.reverse.drop 9 with
  | .op :: .ret :: .op :: .arm 0 :: _ => (false, true, false)
  | .op :: .ret :: .op :: .ret :: .op :: .arm 1 :: _ => (true, false, false)
  | .op :: .ret :: _ => (true, false, true)
  | _ => (false, false, false)

def lastAlloc (t : Trace) : Option ℕ := t.reverse.findSome? fun | .alloc n => some n | _ => none
def failed (t : Trace) : Bool := t.reverse[4]? matches some (Ev.arm 1)

section
variable [sylvanite_core.Hasher] {η K St SK σ ρ : Type} {hd : HashTr sylvanite_core.Hasher.toHashState}
  {I : host.Host η K St SK} {d : HostTr η K St SK} {J : limit.Ledger σ} {dJ} {S : porter.Records ρ} {dS}

/-- A copy of `n` bytes. -/
def copied (n : ℕ) : Trace := .alloc n :: List.replicate n .op
omit [sylvanite_core.Hasher] in
theorem to_vec_tr (s : Slice U8) : Prim.alloc.slice.Slice.to_vec 1 core.clone.CloneU8 (fun _ => [.op]) s = copied s.length := by
  simp [Prim.alloc.slice.Slice.to_vec, copied, List.flatMap, List.map_const']

omit [sylvanite_core.Hasher] in
theorem start_ends {h w a x r n o h'} (e : harden.start I h w a x r n = .ok (.Ok o, h')) :
    copied a.length ++ [.op] <:+ harden.start.tr I d h w a x r n := by
  unfold harden.start at e
  simp only [Std.lift, bind_tc_ok] at e
  obtain ⟨_, e1, e⟩ := bind_eq_ok e
  obtain ⟨_ | _, e2, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_ | _, e3, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, e4, e⟩ := bind_eq_ok e
  obtain ⟨⟨_ | _, _⟩, e5, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, e6, e⟩ := bind_eq_ok e
  obtain ⟨⟨_ | _, _, _⟩, e7, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, e8, -⟩ := bind_eq_ok e
  simp only [harden.start.tr, Tr.seq, Std.lift, Tr.after_ok, e1, e2, e3, e4, e5, e6, e7, e8, branch_ok, uncurry, Tr.arm, to_vec_tr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)

theorem verify_ends {h w a pw r o h'} (e : harden.verify I h w a pw r = .ok (.Ok o, h')) :
    copied a.length ++ [.op, .ret, .arm 0, .arm 0, .op] <:+ harden.verify.tr hd I d h w a pw r := by
  unfold harden.verify at e
  simp only [Std.lift, bind_tc_ok] at e
  obtain ⟨_, e1, e⟩ := bind_eq_ok e
  obtain ⟨_, e2, e⟩ := bind_eq_ok e
  obtain ⟨_, e3, e⟩ := bind_eq_ok e
  obtain ⟨_, e4, e⟩ := bind_eq_ok e
  obtain ⟨_, e5, e⟩ := bind_eq_ok e
  obtain ⟨_ | _, e6, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_, e7, e⟩ := bind_eq_ok e
  obtain ⟨_, e8, e⟩ := bind_eq_ok e
  obtain ⟨_, e9, e⟩ := bind_eq_ok e
  obtain ⟨_, e10, e⟩ := bind_eq_ok e
  obtain ⟨⟨⟨_, _⟩ | _, _⟩, e11, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨P, t⟩ := start_ends (d := d) e11
  simp only [harden.verify.tr, Tr.seq, Std.lift, Tr.after_ok, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, branch_ok, uncurry, Tr.arm,
    ← t, Tr.call, Prim.core.result.Result.Insts.CoreOpsTry.branch]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)

/-- How the trace of `test` ends. -/
def tail (a pw : ℕ) : Bool × Bool × Bool → Trace
  | (false, false, _) => copied a ++ [.op, .ret, .arm 0, .arm 0, .op, .ret, .arm 0, .arm 0, .op]
  | (false, true, _) => copied a ++ [.op, .ret, .arm 0, .arm 0, .op, .ret, .arm 0, .arm 0, .op, .ret, .op]
  | (true, _, false) => copied a ++ [.op, .ret, .arm 0, .arm 0, .op, .ret, .arm 0, .arm 0, .call, .arm 0, .arm 1, .op, .ret, .op, .ret, .op]
  | (true, _, true) => copied pw ++ [.op, .ret, .op, .ret, .op]

theorem test_ends {h w r a pw m p record retired new moves o}
    (e : porter.test I S h w r a pw none = .ok (.Ok (.Send m (.Check p record retired new moves)), o)) :
    tail a.length pw.length (record.isSome, retired, new.isSome) <:+ porter.test.tr hd I d S dS h w r a pw none ∧
      (record.isSome → retired = false) ∧ (record = none → new = none) := by
  unfold porter.test at e
  obtain ⟨⟨(_ | b) | _, _⟩, e1, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  rotate_left 2; · cases Result.ok_injective e
  · obtain ⟨⟨⟨_, _, _⟩ | _, _⟩, e2, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e <;>
      cases Result.ok_injective e
    obtain ⟨P, t⟩ := verify_ends (hd := hd) (d := d) e2
    refine ⟨?_, nofun, fun _ => rfl⟩
    simp only [porter.test.tr, Tr.seq, Tr.after_ok, e1, e2, branch_ok, uncurry, Tr.arm, ← t, Tr.call,
      Prim.core.result.Result.Insts.CoreOpsTry.branch, tail, Option.isSome]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)
  obtain ⟨⟨_, _⟩, e0, e⟩ := bind_eq_ok e
  cases Result.ok_injective e
  have e := e0
  unfold porter.known at e
  dsimp only at e
  obtain ⟨_ | _, e2, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨_ | _, e3, e⟩ := bind_eq_ok e <;> simp only [core.option.Option.is_some, Option.isSome, if_true, if_false, Bool.false_eq_true] at e
  · obtain ⟨_, e4, e⟩ := bind_eq_ok e
    obtain ⟨_, e5, e⟩ := bind_eq_ok e
    obtain ⟨_, e6, e⟩ := bind_eq_ok e
    obtain ⟨_ | _, e7, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
    swap; · cases Result.ok_injective e
    obtain ⟨⟨⟨_, _, _⟩ | _, _⟩, e8, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e <;>
      cases Result.ok_injective e
    obtain ⟨P, t⟩ := verify_ends (hd := hd) (d := d) e8
    refine ⟨?_, nofun, fun _ => rfl⟩
    simp only [porter.test.tr, porter.known.tr, Tr.seq, Tr.after_ok, e0, e1, e2, e3, e4, e5, e6, e7, e8, branch_ok, uncurry, Tr.arm, ← t,
      Tr.call, Prim.core.result.Result.Insts.CoreOpsTry.branch, tail, Option.isSome, core.option.Option.is_some, if_false,
      Bool.false_eq_true]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)
  · obtain ⟨⟨⟨_, _, stale⟩ | _, _⟩, e4, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
    swap; · cases Result.ok_injective e
    obtain ⟨_, e5, e⟩ := bind_eq_ok e
    cases Result.ok_injective e
    obtain ⟨P, t⟩ := verify_ends (hd := hd) (d := d) e4
    refine ⟨?_, fun _ => rfl, nofun⟩
    simp only [porter.test.tr, porter.known.tr, Tr.seq, Tr.after_ok, e0, e1, e2, e3, e4, e5, branch_ok, uncurry, Tr.arm, ← t,
      Tr.call, Prim.core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some, if_true, Option.isSome_some, porter.again.tr]
    cases stale <;> simp only [porter.again, if_true, if_false, Bool.false_eq_true] at e5 ⊢
    · cases Result.ok_injective e5
      simp only [tail, Option.isSome, Tr.arm]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)
    · obtain ⟨_, e6, e5⟩ := bind_eq_ok e5
      cases Result.ok_injective e5
      simp only [tail, Option.isSome, Tr.arm, Tr.seq, e6, Tr.after_ok, to_vec_tr]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)

/-- **A check that sends its message shows what it found, and a length**: of the password if the record is stale, else of the name. -/
theorem check_shows {h w l r a pw m p record retired new moves o}
    (e : porter.begin I J S h w l r (.Check a pw) = .ok (.Send m (.Check p record retired new moves), o)) :
    let t := Tr.call (porter.begin.tr hd I d J dJ S dS h w l r (.Check a pw))
    kind t = (record.isSome, retired, new.isSome) ∧ lastAlloc t = some (if new.isSome then pw.length else a.length) := by
  unfold porter.begin at e
  obtain ⟨⟨_ | _, _, _, _⟩, e0, e⟩ := bind_eq_ok e <;> simp only [porter.ended, bind_tc_ok, uncurry_apply_pair] at e <;>
    cases Result.ok_injective e
  have e := e0
  unfold porter.first at e
  obtain ⟨_ | _, e1, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨⟨_ | _, _⟩, e2, e⟩ := bind_eq_ok e <;> simp only [branch_ok, branch_err, bind_tc_ok, Leak.Pw.err, uncurry_apply_pair] at e
  swap; · cases Result.ok_injective e
  obtain ⟨⟨_, _, _⟩, e3, e⟩ := bind_eq_ok e
  cases Result.ok_injective e
  obtain ⟨⟨P, t⟩, x, y⟩ := test_ends (hd := hd) (d := d) (dS := dS) e3
  obtain ⟨Q, q⟩ : tail a.deref.length pw.deref.length (record.isSome, retired, new.isSome) ++
      [.ret, .op, .ret, .call, .arm 0, .op, .ret, .op, .ret] <:+ Tr.call (porter.begin.tr hd I d J dJ S dS h w l r (.Check a pw)) := by
    simp only [porter.begin.tr, porter.first.tr, Tr.seq, Tr.after_ok, e0, e1, e2, e3, branch_ok, uncurry, Tr.arm, ← t, Tr.call,
      porter.ended, porter.ended.tr]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat first | exact List.suffix_rfl | refine .trans ?_ (List.suffix_cons ..) | refine .trans ?_ (List.suffix_append ..)
  intro t
  rw [show t = _ from q.symm]
  have z (n) (l : Trace) (f : Ev → Option ℕ) (hf : f .op = none) : (List.replicate n Ev.op ++ l).findSome? f = l.findSome? f := by
    induction n <;> simp_all [List.replicate_succ, List.findSome?_cons]
  rcases record with _ | b
  · cases y rfl
    cases retired <;> simp [kind, lastAlloc, tail, copied, List.findSome?_cons, z]
  · cases x rfl
    cases new
    · simp [kind, lastAlloc, tail, copied, List.findSome?_cons, z]
    · refine ⟨?_, by simp [lastAlloc, tail, copied, List.findSome?_cons, z]⟩
      generalize pw.deref.length = n
      cases n <;> simp [kind, tail, copied, List.replicate_succ']

/-- **The last step shows whether it failed.** -/
theorem resume_shows {h l r job x y o} (e : porter.last I J S h l r job x = .ok (y, o)) :
    porter.resume I J S h l r job x = (porter.ended y >>= fun n => .ok (n, o)) ∧
    failed (Tr.call (porter.resume.tr hd I d J dJ S dS h l r job x)) = (y matches .Err _) := by
  obtain ⟨_, _, _⟩ := o
  refine ⟨by simp only [porter.resume, e, bind_tc_ok, uncurry_apply_pair], ?_⟩
  cases y <;> simp [failed, porter.resume.tr, Tr.seq, e, uncurry, porter.ended, porter.ended.tr, Tr.call, Tr.arm]
end

end Sylvanite.Impl.Pw.PorterShows
