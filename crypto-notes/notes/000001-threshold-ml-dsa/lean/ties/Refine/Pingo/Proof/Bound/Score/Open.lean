import Refine.Pingo.Proof.Bound.Draws
/-! # The opened sums of cells -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
/-- The sums under any names of the commitments. -/
def openedBy (nm : ℕ → Bytes) (np : ℕ) (cms padded : Bytes) (sds : List Bytes) : Except Abort (List ℕ) := do
  let n := padded.length / 1920 * 1536
  let cells ← formed (getBits (.replicate n 10) padded)
  if ∀ a < np, commitment (nm a) sds[a]! = (cms.drop (64 * a)).take 64 then
    pure ((List.range n).map fun x => (((cells[x]! : ℕ) - ∑ a ∈ Finset.range np, (cellPad (nm a) sds[a]! x : ℕ) : ZMod 1024)).val)
  else throw .Test
theorem openedBy_ok {nm np cms padded sds l} (h : openedBy nm np cms padded sds = .ok l) :
    l.length = padded.length / 1920 * 1536 ∧ ∀ v ∈ l, v < 1024 := by
  unfold openedBy at h
  dsimp only at h
  rcases e : getBits (.replicate (padded.length / 1920 * 1536) 10) padded with _ | c <;> rw [e] at h
  · cases h
  simp only [formed, Option.elim_some, Bind.bind, Except.bind] at h
  split_ifs at h
  cases h
  exact ⟨by simp, fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact ZMod.val_lt _⟩
theorem opened_run {Γ : Family} (K : Signer Γ) (x tr b cms padded sds s) : (opened K x tr b cms padded sds s).run =
    some ((openedBy (fun a => input x.pid [b, (List.ofFn fun a => K.party (Γ.seat K.j b a))[a]!] ++ tr) Γ.row.active cms padded sds).map (·, s)) := by
  have e (a : Slot Γ) : input x.pid [b, (List.ofFn fun a => K.party (Γ.seat K.j b a))[a.val]!] ++ tr = named K x tr b (Γ.seat K.j b a) := by
    rw [getElem!_pos _ _ (by simp)]; simp [named]
  unfold opened openedBy
  simp only [run_bind, run_orElse, run_need]
  rcases getBits (.replicate (padded.length / 1920 * 1536) 10) padded with _ | c
  · rfl
  simp only [formed, Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind, run_need, Bind.bind, Except.bind]
  by_cases q : ∀ a : Slot Γ, commitment (named K x tr b (Γ.seat K.j b a)) sds[a.val]! = (cms.drop (64 * a.val)).take 64
  · rw [if_pos q, if_pos fun a h => (e ⟨a, h⟩).symm ▸ q ⟨a, h⟩]
    simp only [← e, Finset.sum_range, Nat.cast_sum]
    rfl
  · rw [if_neg q, if_neg fun z => q fun a => e a ▸ z a.val a.2]
    rfl
variable [Keys]
theorem less_eq : names.bound.open_loop0_loop1 = names.open_loop0_loop1 := rfl
theorem rows_eq : names.bound.open_loop0_loop0 = names.open_loop0_loop0 := rfl
theorem open_spec (hw : Words64) (pid tr : Digest) (b) (parties : Slice Usize) (cms padded : Slice U8) (sds : Slice (Std.Array U8 48#usize))
    (hp : padded.length < 2 ^ 40) (hs : parties.length ≤ sds.length) (hc : 64 * parties.length ≤ cms.length) :
    names.bound.open pid tr b parties cms padded sds ⦃ r => Res (fun a y => a.val.flatMap (nats ·.val) = y) r
      (openedBy (fun a => input (bytes pid.val) [b.val, (nats parties.val)[a]!] ++ bytes tr.val) parties.length (bytes cms.val) (bytes padded.val) (sds.val.map (bytes ·.val))) ⦄ := by
  have m := hw.max
  unfold names.bound.open openedBy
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
  set nm := fun a : ℕ => input (bytes pid.val) [b.val, (nats parties.val)[a]!] ++ bytes tr.val
  set sd := fun a : ℕ => (sds.val.map (bytes ·.val))[a]!
  unfold names.bound.open_loop0
  refine span_loop stepsSize _ (fun a (c : alloc.vec.Vec U32) => (∀ a' < a, commitment (nm a') (sd a') = ((bytes cms.val).drop (64 * a')).take 64) ∧
    c.length = k.val ∧ ∀ x < k.val, (c.val[x]!).val < 1024 ∧ (((c.val[x]!).val : ℕ) : ZMod 1024) =
      (y[x]! : ℕ) - ∑ a' ∈ Finset.range a, ((cellPad (nm a') (sd a') x : ℕ) : ZMod 1024)) _ _ _ _
    ⟨by simp, lv, fun x hx' => by rw [vy x hx']; exact ⟨ey.2 x hx', by simp⟩⟩ ?_ ?_
  · intro a it it' c _ ha e ⟨c1, c2, c3⟩
    have ha : a.val < parties.val.length := by simpa using ha
    simp only [names.bound.open_loop0.body, e, bind_tc_ok, lift]
    step as ⟨p, hp'⟩
    have eu : input (bytes pid.val) [b.val, p.val] ++ bytes tr.val = nm a.val := by
      rw [hp']; simp only [nm]; rw [getElem!_pos _ _ (by simpa using ha)]; simp [nats]
    step as ⟨s, hs'⟩
    have es : bytes s.val = sd a.val := by
      rw [hs']; simp only [sd]; rw [getElem!_pos _ _ (by simp; scalar_tac)]; simp
    refine spec_bind (commit_spec hw pid tr b p s n (by scalar_tac)) ?_
    rintro ⟨cm, pad⟩ ⟨g1, g2⟩
    simp only [uncurry_apply_pair]
    rw [eu, es] at g1 g2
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
      rw [less_eq]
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
    simp only [names.bound.open_loop0.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine spec_bind (alloc.vec.from_elem_spec _ _ o ?_) fun out ⟨_, lo⟩ => ?_
    · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 (Array.repeat 256#usize 0#u16) fun _ _ => rfl)
      exact e
    rw [rows_eq]
    step with Nm.rows_loop c out (by scalar_tac) (fun x hx' => (c3 x (c2 ▸ hx')).1) as ⟨r, hr'⟩
    refine ⟨_, rfl, ?_⟩
    simp only [Bind.bind, Except.bind]
    rw [if_pos c1]
    show _ = _
    rw [hr', c2]
    refine List.map_congr_left fun x hx' => ?_
    obtain ⟨b1, b2⟩ := c3 x (by simpa using hx')
    rw [Nat.cast_sum, ← b2, ZMod.val_natCast, Nat.mod_eq_of_lt b1]


end Bound
end Refine.Pingo
