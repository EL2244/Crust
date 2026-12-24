import Refine.Pingo.Proof.Names.Commit
import Refine.Pingo.Proof.Wire
/-! # The opened sums of cells -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem Nm.less_loop (cells pad : alloc.vec.Vec U32) (h : cells.length ≤ pad.length) :
    names.open_loop0_loop1 ⟨0#usize, cells.len⟩ cells pad ⦃ r => r.length = cells.length ∧ ∀ x < cells.length, (r.val[x]!).val < 1024 ∧
      (((r.val[x]!).val : ℕ) : ZMod 1024) = ((cells.val[x]!).val : ℕ) - ((pad.val[x]!).val : ℕ) ⦄ := by
  unfold names.open_loop0_loop1
  refine index_loop _ (fun j (r : alloc.vec.Vec U32) => r.length = cells.length ∧ (∀ x, j ≤ x → r.val[x]! = cells.val[x]!) ∧
    ∀ x < j, (r.val[x]!).val < 1024 ∧ (((r.val[x]!).val : ℕ) : ZMod 1024) = ((cells.val[x]!).val : ℕ) - ((pad.val[x]!).val : ℕ))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e ⟨r1, r2, r3⟩
    have hi : i.val < cells.val.length := by simpa using hi
    simp only [names.open_loop0_loop1.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, put, _, hu⟩
    refine ⟨_, rfl, by simp [hu, r1], fun x hx => ?_, fun x hx => ?_⟩
    · rw [hu, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac), if_neg (by omega)]; exact r2 x (by omega)
    · rw [hu, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac)]
      split_ifs with c
      · subst c
        rw [Scalar.and_low (k := 10) (by simp)]
        refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
        rw [← r2 _ le_rfl, ← Nm.bang_eq _ _ (by scalar_tac), ← Nm.bang_eq _ _ (by scalar_tac), ← ha, ← hb,
          show (2 ^ 10 : ℕ) = 1024 from rfl, ZMod.natCast_mod, core.num.U32.wrapping_sub_val_eq, Scalar.size_eq]
        have b32 : b.val < 2 ^ 32 := b.hBounds
        show ((((a.val + (2 ^ 32 - b.val)) % 2 ^ 32 : ℕ)) : ZMod 1024) = _
        rw [← ZMod.natCast_mod _ 1024, Nat.mod_mod_of_dvd _ (by norm_num), ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub b32.le,
          show ((2 ^ 32 : ℕ) : ZMod 1024) = 0 by decide]
        ring
      · exact r3 x (by omega)
  · intro it it' r e ⟨r1, _, r3⟩
    simp only [names.open_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, r1, by simpa using r3⟩

theorem Nm.flat_rows (l : List (Std.Array U16 256#usize)) (g : ℕ → ℕ)
    (h : ∀ x < l.length * 256, ((l[x / 256]!).val[x % 256]!).val = g x) : l.flatMap (nats ·.val) = (List.range (l.length * 256)).map g := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.flatMap_append, show (l ++ [a]).length * 256 = l.length * 256 + 256 by rw [List.length_append, List.length_singleton]; omega,
      List.range_add, List.map_append, List.map_map, List.flatMap_singleton]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine ih fun x hx => ?_
      have e : (l ++ [a]).length = l.length + 1 := by simp
      rw [← h x (e ▸ hx.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))), getElem!_pos (l ++ [a]) _ (by omega), List.getElem_append_left (by omega), Nm.bang_eq]
    · refine List.ext_getElem (by rw [nats_length, List.length_map, List.length_range]; exact a.property) fun j h1 h2 => ?_
      have hj : j < 256 := by rwa [List.length_map, List.length_range] at h2
      have e : (l ++ [a]).length = l.length + 1 := by simp
      have := h (l.length * 256 + j) (by omega)
      rw [show (l.length * 256 + j) / 256 = l.length by omega, show (l.length * 256 + j) % 256 = j by omega] at this
      rw [getElem!_pos (l ++ [a]) _ (by simp), List.getElem_append_right le_rfl] at this
      simp only [Nat.sub_self, List.getElem_cons_zero] at this
      simp only [nats, List.getElem_map, List.getElem_range, Function.comp]
      rw [← this, Nm.bang_eq]
theorem Nm.rows_loop (cells : alloc.vec.Vec U32) (out : alloc.vec.Vec (Std.Array U16 256#usize)) (h : cells.length = out.length * 256)
    (hc : ∀ x < cells.length, (cells.val[x]!).val < 1024) : names.open_loop0_loop0 ⟨0#usize, cells.len⟩ cells out ⦃ r =>
      r.val.flatMap (nats ·.val) = (List.range cells.length).map fun x => (cells.val[x]!).val ⦄ := by
  unfold names.open_loop0_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec (Std.Array U16 256#usize)) => r.length = out.length ∧
    ∀ x < j, ((r.val[x / 256]!).val[x % 256]!).val = (cells.val[x]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e ⟨r1, r2⟩
    have hi : i.val < cells.val.length := by simpa using hi
    simp only [names.open_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, put, hu, hp⟩
    step as ⟨c, hc'⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, by simp [hp, r1], fun x hx => ?_⟩
    rw [hp, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by scalar_tac)]
    split_ifs with c1
    · rw [hv, Mldsa.set_get _ _ _ _ (by scalar_tac)]
      split_ifs with c2
      · have : x = i.val := by omega
        have := hc i.val hi
        rw [← Nm.bang_eq _ _ hi, ← ha] at this
        subst_vars
        rw [UScalar.cast_val_eq, ← Nm.bang_eq _ _ hi]
        exact Nat.mod_eq_of_lt (this.trans (by norm_num [UScalarTy.numBits]))
      · rw [hu, Nm.bang_eq, ← c1]; exact r2 x (by omega)
    · exact r2 x (by omega)
  · intro it it' r e ⟨r1, r2⟩
    simp only [names.open_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    have l : r.val.length * 256 = cells.length := by rw [h, ← r1]
    rw [← l]
    exact Nm.flat_rows _ _ (by simpa [l] using r2)

theorem Nm.full_index {T : Type} {N : Usize} (a : Std.Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl

variable (hx : Laws)
include hx
theorem open_spec (hw : Words64) (pid b) (parties : Slice Usize) (cms padded : Slice U8) (sds : Slice (Std.Array U8 48#usize))
    (hp : padded.length < 2 ^ 40) (hs : parties.length ≤ sds.length) (hc : 64 * parties.length ≤ cms.length) :
    names.open pid b parties cms padded sds ⦃ r => Res (fun a y => a.val.flatMap (nats ·.val) = y) r
      (opened (bytes pid.val) b.val (nats parties.val) (bytes cms.val) (bytes padded.val) (sds.val.map (bytes ·.val))) ⦄ := by
  have m := hw.max
  unfold names.open opened
  step with Nm.cell_bytes_val as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have vn : n.val = padded.val.length / 1920 := by rw [hn, hi]; simp
  step with Nm.cells_val as ⟨j, hj⟩
  step as ⟨k, hk⟩
  rw [bytes_length, ← vn, ← hj, ← hk]
  refine spec_bind ((packs hw 10#u32 (by simp) (by simp)).2 padded k (by scalar_tac)) fun r hr => ?_
  rcases eg : getBits (List.replicate k.val 10) (bytes padded.val) with _ | y <;> rw [show (10#u32).val = 10 from rfl, eg] at hr <;>
    rcases r with v | err <;> simp only [Res, formed, Option.elim] at hr
  · subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 rfl
  have ey : y.length = k.val ∧ ∀ x < k.val, y[x]! < 1024 := by
    unfold getBits at eg
    split at eg
    · cases eg
      refine ⟨by simp, fun x hx' => ?_⟩
      rw [getElem!_pos _ _ (by simpa using hx')]
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos _ _ (by simpa using hx'), List.getElem_replicate]
      exact Nat.mod_lt _ (by norm_num)
    · cases eg
  have lv : v.length = k.val := by rw [← ey.1, ← hr]; simp
  have vy : ∀ x < k.val, (v.val[x]!).val = y[x]! := fun x hx' => by
    rw [← hr, getElem!_pos v.val _ (by scalar_tac), getElem!_pos _ _ (by simp; scalar_tac)]; simp [nats]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, formed, Option.elim, nats_length]
  set nm := fun a : ℕ => input (bytes pid.val) [b.val, (nats parties.val)[a]!]
  set sd := fun a : ℕ => (sds.val.map (bytes ·.val))[a]!
  unfold names.open_loop0
  refine span_loop stepsSize _ (fun a (c : alloc.vec.Vec U32) => (∀ a' < a, commitment (nm a') (sd a') = ((bytes cms.val).drop (64 * a')).take 64) ∧
    c.length = k.val ∧ ∀ x < k.val, (c.val[x]!).val < 1024 ∧ (((c.val[x]!).val : ℕ) : ZMod 1024) =
      (y[x]! : ℕ) - ∑ a' ∈ Finset.range a, ((cellPad (nm a') (sd a') x : ℕ) : ZMod 1024)) _ _ _ _
    ⟨by simp, lv, fun x hx' => by rw [vy x hx']; exact ⟨ey.2 x hx', by simp⟩⟩ ?_ ?_
  · intro a it it' c _ ha e ⟨c1, c2, c3⟩
    have ha : a.val < parties.val.length := by simpa using ha
    simp only [names.open_loop0.body, e, bind_tc_ok, lift]
    step as ⟨p, hp'⟩
    refine spec_bind (input_spec hw pid _ (by simp)) fun u hu => ?_
    have eu : bytes u.val = nm a.val := by
      rw [hu, hp']; simp only [nm]; rw [getElem!_pos _ _ (by simpa using ha)]; simp [nats]
    have lu : u.val.length = 68 := by simpa [nm, input, two] using congrArg List.length eu
    step as ⟨s, hs'⟩
    have es : bytes s.val = sd a.val := by
      rw [hs']; simp only [sd]; rw [getElem!_pos _ _ (by simp; scalar_tac)]; simp
    step with commit_spec hx hw (alloc.vec.Vec.deref u) s n (by simp [Short, lu]) (by scalar_tac) as ⟨cm, pad, g1, g2⟩
    rw [deref_val, eu, es] at g1 g2
    rw [← hj, ← hk] at g2
    have lp : pad.val.length = k.val := by simpa using congrArg List.length g2
    rw [Nm.full_index, bind_tc_ok]
    obtain ⟨t, ht'⟩ : ∃ t, t = cm.to_slice := ⟨_, rfl⟩
    have ht : t.val = cm.val := by rw [ht', to_slice_val]
    rw [← ht']
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨w, hw1, hw2⟩
    rw [ne_of_eq _ (slice_eq t w), bind_tc_ok]
    have same : t.val = w.val ↔ commitment (nm a.val) (sd a.val) = ((bytes cms.val).drop (64 * a.val)).take 64 := by
      rw [← g1, ← bytes_drop, ← bytes_take, bytes_inj, ht, hw1, h1, h3, h2]; simp [List.slice]
    by_cases q : t.val = w.val
    · simp only [q, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
      step with Nm.less_loop c pad (by scalar_tac) as ⟨r, r1, r2⟩
      refine .inl ⟨r, rfl, fun a' h' => ?_, r1.trans c2, fun x hx' => ⟨(r2 x (c2 ▸ hx')).1, ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | rfl
        exacts [c1 a' h', same.1 q]
      · have : (pad.val[x]!).val = cellPad (nm a.val) (sd a.val) x := by
          have := congrArg (·[x]!) g2
          simp only [nats] at this
          rwa [getElem!_pos _ _ (by simpa [lp] using hx'), getElem!_pos _ _ (by simpa using hx'), List.getElem_map, List.getElem_map,
            List.getElem_range, Nm.bang_eq] at this
        rw [(r2 x (c2 ▸ hx')).2, (c3 x hx').2, this, Finset.sum_range_succ]
        ring
    · simp only [q, decide_false, Bool.not_false, if_true, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [Bind.bind, Except.bind]
      rw [if_neg fun z => q (same.2 (z a.val ha))]
      rfl
  · intro it it' c e ⟨c1, c2, c3⟩
    rw [show max (0#usize).val parties.len.val = parties.val.length by simp] at c1 c3
    simp only [names.open_loop0.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine spec_bind (alloc.vec.from_elem_spec _ _ o ?_) fun out ⟨_, lo⟩ => ?_
    · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 (Array.repeat 256#usize 0#u16) fun _ _ => rfl)
      exact e
    step with Nm.rows_loop c out (by scalar_tac) (fun x hx' => (c3 x (c2 ▸ hx')).1) as ⟨r, hr'⟩
    refine ⟨_, rfl, ?_⟩
    simp only [Bind.bind, Except.bind]
    rw [if_pos c1]
    show _ = _
    rw [hr', c2]
    refine List.map_congr_left fun x hx' => ?_
    obtain ⟨b1, b2⟩ := c3 x (by simpa using hx')
    rw [Nat.cast_sum, ← b2, ZMod.val_natCast, Nat.mod_eq_of_lt b1]

end Refine.Pingo
