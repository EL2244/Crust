import Refine.ChainLocked.Proof.Pipe.Turn
/-! # wire.rs: the round of turns, its end and its pace -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare
variable {σ : Type} {send : Pipe.Net σ}

theorem turns_idle {now wait idle x y} (h : Pipe.Turns send now wait idle x y) (hi : x.1.lanes.length ≤ idle) : y = x := by
  cases h <;> first | rfl | (dsimp only at hi; omega)
theorem turns_unique {now wait idle x y z} (h : Pipe.Turns send now wait idle x y) (h' : Pipe.Turns send now wait idle x z) : y = z := by
  induction h generalizing z with
  | idle a => exact (turns_idle h' a).symm
  | spent a e =>
    cases h' with
    | idle b => exact absurd a (Nat.not_lt.2 b)
    | spent _ e' => exact (Prod.mk.inj (e.symm.trans e')).2
    | more _ e' => cases (Prod.mk.inj (e.symm.trans e')).1
  | more a e _ ih =>
    cases h' with
    | idle b => exact absurd a (Nat.not_lt.2 b)
    | spent _ e' => cases (Prod.mk.inj (e.symm.trans e')).1
    | more _ e' t =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.symm.trans e')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      cases e1
      exact ih t
theorem turn_pays (now wait) (p : Pipe) (s : σ × ℕ) (i : ℕ) : let y := p.turn (counted send) now wait s i
    y.2.2.2 + y.2.1.credit = s.2 + p.credit := by
  unfold Pipe.turn
  split
  · rfl
  · dsimp only
    split
    · rfl
    · rename_i w _ _ _
      simp only [counted]
      by_cases c : (send s.1 i (w.head.piece w.body w.place)).1 = true <;> simp [c]; omega
theorem turns_pay {now wait idle x y} (h : Pipe.Turns (counted send) now wait idle x y) : y.2.2 + y.1.credit = x.2.2 + x.1.credit := by
  induction h with
  | idle => rfl
  | @spent _ p s _ _ e => have := turn_pays (send := send) now wait p s (p.next % p.lanes.length); rwa [e] at this
  | @more _ p s _ _ _ _ _ e _ ih =>
    have := turn_pays (send := send) now wait p s (p.next % p.lanes.length)
    rw [e] at this
    exact ih.trans this
theorem paced : Paced := fun σ send now rate wait p s => ⟨fun _ _ => turns_unique, fun q t sent h => by
  have := turns_pay h
  simp only [Pipe.gain] at this
  omega⟩

theorem sat_add (x y : U64) : (core.num.U64.saturating_add x y).val = min (x.val + y.val) (2 ^ 64 - 1) := by
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + y.val))).toNat = _
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by simp; scalar_tac
  rw [BitVec.toNat_ofNat, hm, Nat.mod_eq_of_lt (by omega)]
  omega
theorem sat_sub (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have : x.val < 2 ^ 64 := by scalar_tac
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem idle_after_spec (r : Option Bool) (idle all : Usize) (h : idle.val < all.val) : wire.after r idle all ⦃ k =>
    k.val = match r with | none => all.val | some left => if left then 0 else idle.val + 1 ⦄ := by
  unfold wire.after
  rcases r with _ | _ | _ <;> simp
  step as ⟨k, hk⟩
  exact hk
theorem drive_spec (hw : Wide) (inst : core.ops.function.FnMut σ (Usize × alloc.vec.Vec U8) Bool)
    (hs : ∀ s x, x.2.val.length ≤ 32795 → inst.call_mut s x = ok (send s x.1.val (ownedOf x.2))) (p : wire.Pipe)
    (hp : PipeGood p) (now rate wait : U64)
    (s : σ) (hn : now.val < 2 ^ 63) (hwt : wait.val < 2 ^ 63) : wire.Pipe.drive inst p now rate wait s ⦃ q t => PipeGood q ∧
      Pipe.Turns send now.val wait.val 0 ((pipeOf p).gain now.val rate.val, s) (pipeOf q, t) ⦄ := by
  have w := max_eq hw
  have round : ∀ c : U64, wire.Pipe.drive_loop inst p.out c now p.next p.refused now wait s 0#usize ⦃ y =>
      PipeGood ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩ ∧ Pipe.Turns send now.val wait.val 0
        (pipeOf { p with credit := c, pumped := now }, s) (pipeOf ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩, y.2.2.2.2.2) ⦄ := by
    intro c
    unfold wire.Pipe.drive_loop
    refine loop.spec_decr_nat (fun y => y.2.1.val * (p.out.val.length + 1) + (p.out.val.length - y.2.2.2.2.2.2.val))
      (fun y => PipeGood ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩ ∧ y.1.val.length = p.out.val.length ∧ ∀ z,
        Pipe.Turns send now.val wait.val y.2.2.2.2.2.2.val (pipeOf ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩, y.2.2.2.2.2.1) z →
          Pipe.Turns send now.val wait.val 0 (pipeOf { p with credit := c, pumped := now }, s) z) _ _ _ ?_
      ⟨⟨hp.lanes, hp.times, hp.places⟩, rfl, fun _ h => h⟩
    rintro ⟨v, cr, pm, nx, rf, t, idle⟩ ⟨g, lv, back⟩
    dsimp only at g lv back ⊢
    have ll : (pipeOf ⟨v, cr, pm, nx, rf⟩).lanes.length = v.val.length := by rw [pipe_eq]; exact lanes_length g.lanes
    unfold wire.Pipe.drive_loop.body
    dsimp only
    split
    · have hi : idle.val < v.val.length := by scalar_tac
      step as ⟨i, hi'⟩
      have ei : i.val = (pipeOf ⟨v, cr, pm, nx, rf⟩).next % (pipeOf ⟨v, cr, pm, nx, rf⟩).lanes.length := by rw [ll, hi']; simp [pipeOf]
      have li : i.val < v.val.length := by rw [ei, ll]; exact Nat.mod_lt _ (by omega)
      step with turn_spec send hw inst hs ⟨v, cr, pm, nx, rf⟩ g i now wait t li hn hwt as ⟨r, q, t', e, gq⟩
      obtain ⟨f1, f2, -, f4, f5, f6⟩ := turn_facts send now.val wait.val (pipeOf ⟨v, cr, pm, nx, rf⟩) t i.val
      rw [← e] at f1 f2 f4 f5 f6
      have lq : q.out.val.length = v.val.length := by rw [← ll, ← f1, pipe_eq]; exact (lanes_length gq.lanes).symm
      replace f4 : q.credit.val ≤ cr.val := f4
      step with idle_after_spec r idle q.out.len (by simpa [lq] using hi) as ⟨k, hk⟩
      have mono := Nat.mul_le_mul_right (p.out.val.length + 1) f4
      cases r with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        replace hk : k.val = v.val.length := by simpa [lq] using hk
        refine (spec_ok _).2 ⟨gq, lq.trans lv, fun z hz => back z ?_, by dsimp only; omega⟩
        obtain rfl := turns_idle hz (by dsimp only; rw [f1, ll, hk])
        exact .spent (ll ▸ hi) (ei ▸ e.symm)
      | some left =>
        simp only [Option.isSome_some, if_true]
        step as ⟨n, hn'⟩
        refine ⟨⟨gq.lanes, gq.times, gq.places⟩, lq.trans lv, fun z hz => back z (.more (ll ▸ hi) (ei ▸ e.symm) ?_), ?_⟩
        · rw [← ei, ← hn', ← show k.val = if left = true then 0 else idle.val + 1 from hk]; exact hz
        · cases left
          · replace hk : k.val = idle.val + 1 := hk
            omega
          · have := Nat.mul_le_mul_right (p.out.val.length + 1) (show q.credit.val + 1 ≤ cr.val from f5 rfl)
            rw [Nat.add_mul] at this
            omega
    · exact (spec_ok _).2 ⟨g, back _ (.idle (by dsimp only; rw [ll]; scalar_tac))⟩
  unfold wire.Pipe.drive
  simp only [lift, bind_tc_ok]
  step as ⟨gained, h1⟩
  step as ⟨four, h2⟩
  step with max_message as ⟨m, hm⟩
  step as ⟨c, hc⟩
  step with round c as ⟨v, cr, pm, nx, rf, t, g, h⟩
  refine ⟨g, ?_⟩
  have : (pipeOf p).gain now.val rate.val = pipeOf { p with credit := c, pumped := now } := by
    simp only [pipeOf, Pipe.gain, Pipe.mk.injEq, true_and, and_true]
    have top : U64.max = 2 ^ 64 - 1 := by scalar_tac
    have hc' : c.val = min (core.num.U64.saturating_add p.credit gained).val
      (core.num.U64.saturating_add four (UScalar.cast .U64 m)).val := by scalar_tac
    rw [hc', sat_add, sat_add, usize_cast_u64, hm, h1, h2, sat_sub, top]
  rwa [this]

theorem sends : Sends := fun hw => ⟨by
  unfold wire.Pipe.Insts.CoreDefaultDefault.default
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  exact ⟨by simp [pipeOf, hv, hr]; exact ⟨rfl, rfl⟩, by simp [hv, hr], by simp [hr], by simp [hv]⟩, fun p hp =>
  ⟨fun i h body hi hb => pipe_put_spec hw p hp i h body hi hb, is_empty_spec p hp,
    fun hl => ⟨backlog_spec hw p hp hl, fun _ i k keep hk => retain_spec hw i k keep hk p hp hl⟩,
    fun _ i send s now rate wait hs hn hwt => by
      obtain ⟨⟨q, t⟩, e, g, h⟩ := spec_imp_exists (drive_spec hw i hs p hp now rate wait s hn hwt)
      rw [e]
      exact (spec_ok _).2 ⟨g, by unfold wire.Pipe.pump; rw [e, bind_tc_ok]; rfl, h⟩⟩⟩

end Refine.ChainLocked
