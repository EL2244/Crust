import Refine.Aggregate.Proof.Table.Loop
import Refine.Aggregate.Proof.Table.MathAcc
import Rust.AggregateVerify.Funs.Statement
import Rust.AggregateVerify.Funs.StatementBuild
import Rust.AggregateVerify.Funs.TableAccumulator
import Rust.AggregateVerify.Funs.TableRegroup
open Aggregate.Iop.KeyLists Refine.Aggregate.Terms aggregate_verify.layout aggregate_verify.statement.build aggregate_verify.table.accumulator

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Refine.Aggregate.Terms (constAt nextFour expandFrom expandList pad16 statementList)

@[step] theorem accumulator_words_spec (cols : Usize) (h : cols.val ≤ 2 ^ 20) :
    words cols ⦃ r => r.val = 4 * (cols.val + 24) ⦄ := by
  unfold words ROWS TYPE_BITS systems.ED
  step*

@[step] theorem accumulator_columns_spec (ln : U8) :
    table.accumulator.columns ln ⦃ r => r.val = Terms.columns ln.val ⦄ := by
  unfold table.accumulator.columns COLS Terms.columns
  split
  · rw [if_pos (by scalar_tac)]
    step*
  · rw [if_neg (by scalar_tac)]
    simp

def SmallStack (st : Stack) : Prop := st.mu_max.val + st.m_max.val + st.lty.val ≤ 2 ^ 20

@[step] theorem coordinates_spec (st : Stack) (h : SmallStack st) :
    coordinates st ⦃ r => r.val = st.mu_max.val + st.m_max.val + 2 + st.lty.val ⦄ := by
  unfold SmallStack at h
  unfold coordinates
  step*

@[step] theorem constant_spec (st : Stack) (cols k : Usize) (h : SmallStack st) :
    constant st cols k ⦃ r =>
      r.map (·.val) = constAt st.mu_max.val st.m_max.val cols.val k.val ⦄ := by
  unfold SmallStack at h
  unfold constant ROWS TYPE_BITS constAt
  step* <;> (split_ifs <;> first | rfl | scalar_tac)

@[step] theorem carry_spec (out : alloc.vec.Vec U64) (carried : Slice U64) (i : Usize)
    (h : out.val.length + 4 ≤ Usize.max) :
    carry out carried i ⦃ r =>
      wds r.val = wds out.val ++ nextFour ((wds carried.val).drop (4 * i.val)) ⦄ := by
  unfold carry systems.ED nextFour
  have hl := carried.length_ineq
  step as ⟨q, hq⟩
  split
  · rw [if_pos (by simp; scalar_tac)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨s, hs, hs'⟩
    have e : c.val - a.val = 4 := by scalar_tac
    have e' : a.val = 4 * i.val := by scalar_tac
    refine spec_mono (extend_words_spec _ _ (by scalar_tac)) fun r hr => ?_
    rw [hr, wds_append, hs, List.slice, e, e']
    simp [wds]
  · rw [if_neg (by simp; scalar_tac)]
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (extend_words_spec _ _ (by simpa using h)) fun r hr => ?_
    rw [hr, wds_append]
    rfl

theorem wd_ofNat (x : U64) : KeyLists.wd x.val = wd x := by
  apply Fin.ext
  have := x.hBounds
  simp only [KeyLists.wd, Fin.val_ofNat, wd_val]
  exact Nat.mod_eq_of_lt this

@[step] theorem expand_at_spec (st : Stack) (cols : Usize) (carried : Slice U64) (h : SmallStack st) :
    expand_at st cols carried ⦃ r =>
      wds r.val = expandList st.mu_max.val st.m_max.val st.lty.val cols.val (wds carried.val) ⦄ := by
  unfold expand_at expand_at_loop expandList
  step as ⟨n, hn⟩
  rw [← hn]
  have hb : n.val ≤ 2 ^ 20 + 2 := by unfold SmallStack at h; omega
  let I (i : ℕ) (x : alloc.vec.Vec U64 × Usize) : Prop := x.1.val.length = 4 * i ∧ x.2.val ≤ i ∧
    wds x.1.val ++ expandFrom st.mu_max.val st.m_max.val cols.val (n.val - i)
      ((wds carried.val).drop (4 * x.2.val)) = expandFrom st.mu_max.val st.m_max.val cols.val n.val (wds carried.val)
  refine spec_bind (range_loop _ n.val I (I n.val) _ _ rfl (by simp) (by simp [I, wds]) ?_ ?_) ?_
  · rintro i it it' ⟨out, next⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold expand_at_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨o, ho⟩
    have hs : n.val - i.val = k.val + 1 := by omega
    have hs' : n.val - (i.val + 1) = k.val := by omega
    rw [hs, expandFrom, ← ho] at h3
    cases o with
    | none =>
      step as ⟨out', hout⟩
      step as ⟨next', hnext⟩
      refine ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · have := congrArg List.length hout
        simp only [wds_length, List.length_append, nextFour_length] at this
        dsimp only; omega
      · dsimp only
        rw [hout, hs', hnext, ← h3, List.append_assoc, List.drop_drop]
        rfl
    | some x =>
      step as ⟨s, hs⟩
      step as ⟨out', hout⟩
      refine ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · simp [hout, hs]; omega
      · dsimp only
        rw [hout, hs', ← h3, wds_append, hs, List.append_assoc]
        simp [wds, wd_ofNat, wd_zero]
  · rintro it ⟨out, next⟩ e h
    unfold expand_at_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨out, next⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    step as ⟨r, hr⟩
    rw [hr, ← h3, Nat.sub_self, expandFrom]

theorem pad_spec (s : alloc.vec.Vec U64) (h : s.val.length + 16 ≤ Usize.max) :
    statement_loop1 s ⦃ r => wds r.val = pad16 (wds s.val) ⦄ := by
  unfold statement_loop1
  refine loop.spec_decr_nat (fun x => (16 - x.val.length % 16) % 16)
    (fun x => pad16 (wds x.val) = pad16 (wds s.val)) _ _ _ ?_ rfl
  intro x hx
  have hl := congrArg List.length hx
  simp only [pad16, List.length_append, wds_length, List.length_replicate] at hl
  unfold statement_loop1.body
  step as ⟨m, hm⟩
  split
  · have h0 : x.val.length % 16 ≠ 0 := by scalar_tac
    step as ⟨y, hy⟩
    refine ⟨?_, by simp only [hy, List.length_append, List.length_singleton]; omega⟩
    rw [hy, wds_append, ← hx]
    exact pad16_step (by simpa using h0)
  · have h0 : x.val.length % 16 = 0 := by scalar_tac
    simp only [spec_ok]
    rw [← hx, pad16_of_dvd (by simpa using h0)]

theorem acc_loop_spec (acc : Slice U64) (s : alloc.vec.Vec U64) (per : Usize) (hp : per.val = 4)
    (h0 : s.val.length % 16 = 0) (h : s.val.length + acc.val.length + 16 ≤ Usize.max) :
    statement_loop2 ⟨⟨(List.range ((acc.val.length + 3) / 4)).map fun j => Slice.part acc (4 * j) 4⟩, 0#usize⟩
      s per ⦃ r => r.val = s.val ++ acc.val ⦄ := by
  unfold statement_loop2
  refine loop.spec_decr_nat (fun x => (acc.val.length + 3) / 4 - x.1.count.val)
    (fun x => x.1.count.val ≤ (acc.val.length + 3) / 4 ∧ x.1.iter = ⟨(List.range' x.1.count.val
      ((acc.val.length + 3) / 4 - x.1.count.val)).map fun j => Slice.part acc (4 * j) 4⟩ ∧
      x.2.val = s.val ++ acc.val.take (4 * x.1.count.val)) _ _ _ ?_ (by simp [List.range_eq_range'])
  rintro ⟨⟨it, c⟩, x⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  subst h2
  unfold statement_loop2.body core.iter.adapters.enumerate.IteratorEnumerate.next
  by_cases hc : c.val < (acc.val.length + 3) / 4
  · obtain ⟨m, hm⟩ : ∃ m, (acc.val.length + 3) / 4 - c.val = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hx : x.val.length = s.val.length + 4 * c.val := by
      rw [h3, List.length_append, List.length_take]; omega
    obtain ⟨c', e, hc'⟩ := spec_imp_exists (Usize.add_spec (x := c) (y := 1#usize) (by scalar_tac))
    have hc' : c'.val = c.val + 1 := by simpa using hc'
    have key : alloc.vec.Vec.extend_from_slice core.clone.CloneU64 x (Slice.part acc (4 * c.val) 4) ⦃ r =>
        r.val = s.val ++ acc.val.take (4 * c'.val) ⦄ := by
      refine spec_mono (extend_words_spec _ _ (by simp only [Rust.part_val, List.length_take]; omega))
        fun r hr => ?_
      rw [hr, h3, hc', Rust.part_val, List.append_assoc, Nat.mul_add, List.take_add]
    obtain ⟨y, ey, hy⟩ := spec_imp_exists key
    have fin : c'.val ≤ (acc.val.length + 3) / 4 ∧ (acc.val.length + 3) / 4 - c'.val = m ∧ m < m + 1 := by omega
    simp only [hm, List.range'_succ, List.map_cons,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, bind_tc_ok, e, uncurry_apply_pair]
    split
    · step as ⟨q, hq⟩
      split
      · have hq' : c.val % 4 = 0 := by scalar_tac
        obtain ⟨z, ez, hz⟩ := spec_imp_exists (pad_spec x (by omega))
        rw [pad16_of_dvd (by simp only [wds_length]; omega)] at hz
        obtain rfl : z = x := alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => wd_inj.1) hz)
        rw [show statement_loop2_loop0 z = statement_loop1 z from rfl, ez]
        simp [ey, hy, fin, ← hc']; omega
      · simp [ey, hy, fin, ← hc']; omega
    · simp [ey, hy, fin, ← hc']; omega
  · simp only [show (acc.val.length + 3) / 4 - c.val = 0 by omega, List.range'_zero, List.map_nil,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [h3, List.take_of_length_le (by omega)]

@[step] theorem statement_spec (level : U64) (key root msg acc payload : Slice U64)
    (h : key.val.length + root.val.length + msg.val.length + acc.val.length + payload.val.length ≤ 2 ^ 31) :
    statement.build.statement 4#usize level key root msg acc payload ⦃ r => wds r.val =
      statementList (wd level) (wds key.val) (wds root.val) (wds msg.val) (wds acc.val) (wds payload.val) ⦄ := by
  have hm : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold statement.build.statement statement_loop0 statementList
  simp only [Std.lift, bind_tc_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
  refine spec_bind (Rust.yields_loop _ [key, root, msg]
    (fun pre (x : alloc.vec.Vec U64) => x.val = [1#u64, level] ++ (pre.map (·.val)).flatten)
    (fun x => x.val = [1#u64, level] ++ key.val ++ root.val ++ msg.val) ?_ ?_
    (Rust.yields_array _) [] _ rfl rfl) fun s hs => ?_
  · intro it it' x e hx
    unfold statement_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [hx]⟩
  · intro pre p rest it it' x ea e hx
    unfold statement_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have := congrArg (fun l : List (Slice U64) => ((l.map (·.val)).flatten).length) ea
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.length_append,
      List.map_nil, List.flatten_nil, List.length_nil] at this
    refine spec_bind (extend_words_spec _ _ (by simp only [hx, List.length_append, List.length_cons, List.length_nil]; omega))
      fun y hy => (spec_ok _).2 (.inl ⟨_, rfl, by simp [hy, hx]⟩)
  have hsl : s.val.length = 2 + key.val.length + root.val.length + msg.val.length := by simp [hs]; omega
  refine spec_bind (pad_spec s (by omega)) fun s1 h1 => ?_
  have hl := congrArg List.length h1
  have h16 := pad16_length (wds s.val)
  rw [← hl, wds_length] at h16
  simp only [pad16, List.length_append, wds_length, List.length_replicate] at hl
  step as ⟨per, hper⟩
  simp only [core.slice.Slice.chunks, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok, show (4#usize).val = 4 from rfl,
    show (4 : ℕ) ≠ 0 by omega, if_false, show ∀ n : ℕ, n + 4 - 1 = n + 3 from fun _ => rfl]
  refine spec_bind (acc_loop_spec acc s1 per (by simpa using hper) h16 (by omega)) fun s2 h2 => ?_
  refine spec_mono (extend_words_spec _ _ (by simp only [h2, List.length_append]; omega)) fun r hr => ?_
  rw [hr, h2, wds_append, wds_append, h1, hs]
  simp only [wds_append]
  rfl

end Refine.Aggregate.Table
