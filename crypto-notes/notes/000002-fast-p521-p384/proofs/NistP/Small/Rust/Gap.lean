import NistP.Small.Rust.Taint
/-! # Why the output of the machine has to count as secret for public_key -/
set_option linter.unusedSimpArgs false
namespace NistP.Small.Taint.Gap
open NistP.Edge
def t64 : Ty := ⟨64, false, true⟩
def gap : Program := ⟨[("f", ⟨2, 2, .seq (.call (.fn "fastp_machine") (.arg (.num 0) (.arg (.num 0) (.arg (.num 0) (.arg (.get 0) (.arg (.num 0) (.arg (.get 1) .nil)))))))
  (.seq (.ite (.bin .xor t64 (.load 1 (.get 0)) (.load 1 (.get 1))) .stop .unset) (.seq (.ite (.load 1 (.get 0)) .unset .unset) (.ret (.num 0))))⟩)], []⟩
def as : List Val := [.int 0, .int 0, .int 0, .ptr ⟨0, 0, 1, 0⟩, .int 0, .ptr ⟨1, 0, 1, 0⟩]
theorem shape {X m v m' s} (h : Runs gap X "f" (arguments gap 1 1) m v m' s) : ∃ u x, X "fastp_machine" as m = some (u, x) ∧ ∃ b, decode [x.cell 1 0] = some (.int b) ∧
    s = [.turn (b != 0), .touch 0 0 1, .turn false, .touch 1 0 1, .touch 0 0 1, .call "fastp_machine" as, .call "f" []] := by
  obtain ⟨n, h⟩ := runs_iff.1 h
  rcases n with _ | _ | n
  · simp [run, stuck, act_run] at h
  · simp [run, gap, arguments, List.lookup, eval, evals, closing, -bind_pure_comp, bind_run, act_run, pure_run, tryCatch_run, see, need, stuck, Option.filter] at h
  simp [run, gap, arguments, List.lookup, eval, evals, closing, -bind_pure_comp, bind_run, act_run, pure_run, throw_run, tryCatch_run, see, need, stuck, must, look, fetch, Option.filter, Val.place] at h
  cases e : X "fastp_machine" as m with
  | none => simp [as] at e; simp [e] at h
  | some r =>
    obtain ⟨u, x⟩ := r
    refine ⟨u, x, rfl, ?_⟩
    simp [as] at e; simp [e, Mem.read] at h
    by_cases a : x.ok ⟨0, 0, 1, 0⟩ 1 1 = true <;> simp [a] at h
    by_cases b : x.ok ⟨1, 0, 1, 0⟩ 1 1 = true <;> cases c : x.cell 0 0 <;> cases d : x.cell 1 0 <;> simp [a, b, c, d, decode, number, Val.nat, List.range, List.range.loop] at h
    rename_i p q
    obtain ⟨r, z', k, h0⟩ := h
    have h1 := h0.2.2
    subst h1
    by_cases pq : p.toNat ^^^ q.toNat = 0
    · have pe : p.toNat = q.toNat := Nat.eq_of_testBit_eq fun i => by simpa using congrArg (·.testBit i) pq
      refine ⟨q.toNat, by simp [decode, number], ?_⟩
      by_cases z : q.toNat = 0 <;>
        simp [-bind_pure_comp, bind_run, act_run, pure_run, throw_run, Op.eval, Op.shows, Val.truth, Val.nat, pe, z, a, b, c, d, decode, number, Mem.read, List.range, List.range.loop, t64, Ty.pat, Ty.val] at k <;>
        (obtain ⟨-, rfl⟩ := k; simp [z, as])
    · simp [-bind_pure_comp, bind_run, act_run, pure_run, throw_run, Op.eval, Op.shows, Val.truth, Val.nat, pq, a, b, c, d, decode, number, Mem.read, List.range, List.range.loop, t64] at k

theorem gap_alike (X) (M : Machine X "fastp_machine" true) : Alike gap X "f" 1 1 1 fun _ => false := fun m k v w m' k' s t _ _ _ _ _ e1 e2 => by
  obtain ⟨u, x, a, b, c, rfl⟩ := shape e1
  obtain ⟨u', y, a', b', c', rfl⟩ := shape e2
  have := (M.same _ _ _ _ _ _ _ a a').2.2 rfl 1 0 ⟨⟨1, 0, 1, 0⟩, rfl, rfl, by decide, by decide⟩
  rw [this, c'] at c; cases c
  exact ⟨rfl, fun o h1 h2 => by omega⟩

/-- A machine whose output fixes its secret input. -/
def copying : Outside := fun _ args m => if args = as ∧ m.room ⟨1, 0, 1, 0⟩ 1 1 then some (.int 0, m.write ⟨1, 0, 1, 0⟩ [m.cell 0 0]) else none
theorem copying_machine (f) : Machine copying f false := by
  have key {args m v m'} (e : copying f args m = some (v, m')) : args = as ∧ m.room ⟨1, 0, 1, 0⟩ 1 1 = true ∧ v = .int 0 ∧ m' = m.write ⟨1, 0, 1, 0⟩ [m.cell 0 0] := by
    unfold copying at e; split at e <;> cases e; rename_i h; exact ⟨h.1, h.2, rfl, rfl⟩
  refine ⟨fun _ m _ _ e => ?_, fun _ m _ _ k _ _ a b => ?_⟩
  · obtain ⟨rfl, r, rfl, rfl⟩ := key e
    simp only [Mem.room_iff, Mem.ok_iff] at r
    refine ⟨by simp, fun b c => by rw [Mem.getElem?_write]; simp [show b ≠ 1 from fun e => by simp_all], fun b o _ h => ?_⟩
    rw [Mem.cell_write, if_neg fun c => h ⟨⟨1, 0, 1, 0⟩, rfl, c.1.symm, Nat.zero_le _, by simpa using c.2.2.1⟩]
  · obtain ⟨rfl, r, rfl, rfl⟩ := key a
    obtain ⟨-, r', rfl, rfl⟩ := key b
    simp only [Mem.room_iff, Mem.ok_iff] at r r'
    refine ⟨rfl, fun h b o i => ?_, nofun⟩
    rcases i with ⟨_, e, -⟩ | ⟨_, e, rfl, -, c⟩ <;> cases e
    obtain rfl : o = 0 := by simpa using c
    rw [Mem.cell_write, Mem.cell_write, if_pos (by simp; omega), if_pos (by simp; omega)]
    exact h ⟨0, 0, 1, 0⟩ (by decide) 0 (by decide) (by decide)
def start (b : UInt8) : Mem := #[⟨#[.byte b], true, 8, none⟩, ⟨#[.byte 0], true, 8, none⟩]
def apart : Bool := match run gap copying 3 "f" (arguments gap 1 1) ⟨#[], start 0, []⟩, run gap copying 3 "f" (arguments gap 1 1) ⟨#[], start 1, []⟩ with
  | some (.ok _, ⟨v, _, s⟩), some (.ok _, ⟨w, _, t⟩) => v == #[] && w == #[] && s != t
  | _, _ => false

/-- STATUS: `gap` is stuck unless the output of the machine is its secret, and then branches on the secret.  It meets the statement that takes the output as known, and not the one that takes it as secret. -/
theorem gap_told : (∀ X, Machine X "fastp_machine" true → Alike gap X "f" 1 1 1 fun _ => false) ∧ ¬ ∀ X, Machine X "fastp_machine" false → Alike gap X "f" 1 1 1 fun _ => false := by
  refine ⟨gap_alike, fun A => ?_⟩
  have h : apart = true := by decide +kernel
  unfold apart at h
  split at h <;> [skip; cases h]
  rename_i a v m s b w k t e1 e2
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  exact h (A copying (copying_machine _) (start 0) (start 1) a b m k s t nofun nofun rfl rfl nofun (runs_iff.2 ⟨3, e1⟩) (runs_iff.2 ⟨3, e2⟩)).1
end NistP.Small.Taint.Gap
