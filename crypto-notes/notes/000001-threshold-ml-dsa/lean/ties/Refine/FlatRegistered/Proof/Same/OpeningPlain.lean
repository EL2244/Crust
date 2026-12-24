-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Rounds
import Refine.Flat203.Proof.Opening
import Refine.Flat.Proof.Push
import Aggregate.Outer.Proof.Fields.Points
import Rust.FlatVerifyRegistered.Funs.OpeningPlain
/-! # The sums of the ring switch and of the queries -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (ringClaim ringWeight)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Rust (range_loop)
open Aggregate.Iop.Inner.Open (xi)
variable {n : ℕ} {p q : ℕ → L}

theorem horner_step (u : L) (p : ℕ → L) {n j : ℕ} (h : j < n) :
    (∑ t ∈ range j, u ^ t * p (n - j + t)) * u + p (n - 1 - j) = ∑ t ∈ range (j + 1), u ^ t * p (n - (j + 1) + t) := by
  rw [sum_range_succ', sum_mul, pow_zero, one_mul, Nat.add_zero, show n - 1 - j = n - (j + 1) by omega]
  congr 1
  exact sum_congr rfl fun t _ => by rw [pow_succ, show n - (j + 1) + (t + 1) = n - j + t by omega]; ring

theorem toK_two : toK 2#u64 = Aggregate.Circuit.xK := by
  show Fields.word 2 = _
  rw [Fields.word, sum_eq_single 1 (fun k _ hk => if_neg (by rw [show Nat.testBit 2 k = (2 ^ 1).testBit k from rfl, Nat.testBit_two_pow]; simp [hk.symm]))
    (by simp)]
  simp [show Nat.testBit 2 1 = true from rfl]
theorem switch_packed_spec (s : Slice e.E) (h : Pt IsL s.val n p) :
    opening.plain.packed s ⦃ r => toL r = ∑ t ∈ range n, algebraMap K L Aggregate.Circuit.xK ^ t * p t ⦄ := by
  have two (x : e.E) : x.mul_k 2#u64 ⦃ r => toL r = toL x * algebraMap K L Aggregate.Circuit.xK ⦄ := toK_two ▸ E_mul_k_spec x 2#u64
  generalize algebraMap K L Aggregate.Circuit.xK = u at two ⊢
  unfold opening.plain.packed opening.plain.packed_loop
  have hl : s.len.val = n := by simpa using h.1
  refine range_loop _ n (fun j x => toL x = ∑ t ∈ range j, u ^ t * p (n - j + t)) _ _ _ hl
    (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [opening.plain.packed_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (two x) fun a ha => ?_
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step with slice_get h k' (by omega) as ⟨b, hb⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, ha, hb, hx, hk', hk, hl, horner_step _ _ hi]⟩
  · intro it x e hx
    simp only [opening.plain.packed_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, by simpa using hx⟩
theorem switch_square_spec (s : Slice e.E) (h : Pt IsL s.val n p) :
    opening.plain.square_each s ⦃ r => Pt IsL r.val n fun i => p i ^ 2 ⦄ := by
  unfold opening.plain.square_each opening.plain.square_each_loop
  have hl : s.len.val = n := by simpa using h.1
  refine range_loop _ n (fun j (x : Slice e.E) => Pt IsL x.val n fun i => if i < j then p i ^ 2 else p i) _ _ _ hl
    (by simp) (by simpa using h) ?_ ?_
  · intro i it it' x hi e hx
    simp only [opening.plain.square_each_loop.body, e, bind_tc_ok]
    step with slice_get hx i hi as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have := hx.1
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, Slice.set_val_eq]
    refine (hx.set (k := i.val) hb).congr fun j _ => ?_
    by_cases c : j = i.val
    · subst c; simp [ha]
    · rw [Function.update_of_ne c]; split_ifs <;> first | rfl | omega
  · intro it x e hx
    simp only [opening.plain.square_each_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx.congr fun j hj => if_pos hj⟩
theorem TERMS_val : opening.plain.TERMS.val = 64 := by simp [opening.plain.TERMS]
theorem scales_spec (sw : Array e.E 2#usize) :
    opening.plain.scales sw ⦃ r => Pt IsL r.val 64 (xi (toL sw.val[0]!, toL sw.val[1]!)) ⦄ := by
  unfold opening.plain.scales opening.plain.scales_loop
  step as ⟨one, h1⟩
  refine range_loop _ 64 (fun j (x : alloc.vec.Vec e.E × e.E × Array e.E 2#usize) =>
    Pt IsL x.1.val j (xi (toL sw.val[0]!, toL sw.val[1]!)) ∧ toL x.2.1 = xi (toL sw.val[0]!, toL sw.val[1]!) j ∧
      toL x.2.2.val[0]! = toL sw.val[0]! ^ 2 ^ j ∧ toL x.2.2.val[1]! = toL sw.val[1]! ^ 2 ^ j) _ _ _ TERMS_val
    (by simp) ⟨Pt.nil, h1, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, x, st⟩ hi e ⟨h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    simp only [opening.plain.scales_loop.body, e, bind_tc_ok]
    have : v.val.length < Usize.max := by have := h2.1; scalar_tac
    step as ⟨w, hw⟩
    step as ⟨k, hk⟩
    rw [index_eq st k (by simp; omega)]
    simp (disch := decide) only [index_eq, bind_tc_ok]
    step as ⟨x', hx'⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨(w, x', _), rfl, ?_, ?_, ?_, ?_⟩
    · rw [hw]; exact (h2.push h3).congr fun j _ => by rw [Function.update_eq_self]
    · show toL x' = _
      rw [hx', h3, xi]
      split_ifs with c
      · rw [hk, Nat.div_eq_of_lt c, h4]
      · rw [hk, show i.val / 32 = 1 by omega, h5]
    · show toL a = _
      rw [ha, pow_succ 2, pow_mul, ← h4]
    · show toL b = _
      rw [hb, pow_succ 2, pow_mul, ← h5]
  · rintro it ⟨v, x, st⟩ e hx
    simp only [opening.plain.scales_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hx.1⟩

theorem switch_claim_spec (sw : Array e.E 2#usize) (sl : Slice e.E) (h : Pt IsL sl.val 64 p) :
    opening.plain.switch_claim sw sl ⦃ r => toL r = ringClaim Fields.β (toL sw.val[0]!, toL sw.val[1]!) fun z => p z ⦄ := by
  unfold opening.plain.switch_claim opening.plain.switch_claim_loop
  step with to_vec_val e.E.Insts.CoreCloneClone clone_eq sl as ⟨s, hs⟩
  refine WP.spec_bind (range_loop _ 64 (fun j (x : alloc.vec.Vec e.E × alloc.vec.Vec e.E) =>
    Pt IsL x.1.val 64 (fun z => p z ^ 2 ^ j) ∧
      Pt IsL x.2.val j fun i => ∑ t ∈ range 64, algebraMap K L Aggregate.Circuit.xK ^ t * p t ^ 2 ^ i)
    (fun v => Pt IsL v.val 64 fun i => ∑ t ∈ range 64, algebraMap K L Aggregate.Circuit.xK ^ t * p t ^ 2 ^ i) _ _ TERMS_val
    (by simp) ⟨by simpa [hs] using h, Pt.nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, w⟩ hi e ⟨h2, h3⟩
    dsimp only at h2 h3
    simp only [opening.plain.switch_claim_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with switch_packed_spec v.deref h2.deref as ⟨a, ha⟩
    have : w.val.length < Usize.max := by have := h3.1; scalar_tac
    step as ⟨w', hw⟩
    step with switch_square_spec v.slice h2 as ⟨v', hv⟩
    refine ⟨(⟨v'⟩, w'), rfl, hv.congr fun z _ => by rw [← pow_mul, pow_succ], ?_⟩
    show Pt IsL w'.val _ _
    rw [hw]; exact (h3.push ha).congr fun j _ => by rw [Function.update_eq_self]
  · rintro it ⟨v, w⟩ e hx
    simp only [opening.plain.switch_claim_loop.body, e, bind_tc_ok]
    exact ⟨w, rfl, hx.2⟩
  · intro sums h2
    step with scales_spec sw as ⟨v, hv⟩
    refine WP.spec_mono (dot_spec v.deref sums.deref hv.deref h2.deref) fun r hr => ?_
    rw [hr, min_self, ringClaim]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun t => algebraMap K L Aggregate.Circuit.xK ^ t * p t ^ 2 ^ i) 64]
    simp only [Fields.β_apply, map_pow]
theorem switch_weight_spec (sw : Array e.E 2#usize) (rho x : Slice e.E) (h : Pt IsL rho.val n p) (hx : Pt IsL x.val n q) :
    opening.plain.switch_weight sw rho x ⦃ r => toL r = ringWeight n (toL sw.val[0]!, toL sw.val[1]!) p q ⦄ := by
  unfold opening.plain.switch_weight opening.plain.switch_weight_loop
  step with to_vec_val e.E.Insts.CoreCloneClone clone_eq rho as ⟨s, hs⟩
  refine WP.spec_bind (range_loop _ 64 (fun j (y : alloc.vec.Vec e.E × alloc.vec.Vec e.E) =>
    Pt IsL y.1.val n (fun z => p z ^ 2 ^ j) ∧ Pt IsL y.2.val j fun i => eqPt n (fun b => p b ^ 2 ^ i) q)
    (fun v => Pt IsL v.val 64 fun i => eqPt n (fun b => p b ^ 2 ^ i) q) _ _ TERMS_val
    (by simp) ⟨by simpa [hs] using h, Pt.nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, w⟩ hi e ⟨h2, h3⟩
    dsimp only at h2 h3
    simp only [opening.plain.switch_weight_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with eq_eval_spec v.deref x h2.deref hx as ⟨a, ha⟩
    have : w.val.length < Usize.max := by have := h3.1; scalar_tac
    step as ⟨w', hw⟩
    step with switch_square_spec v.slice h2 as ⟨v', hv⟩
    refine ⟨(⟨v'⟩, w'), rfl, hv.congr fun z _ => by rw [← pow_mul, pow_succ], ?_⟩
    show Pt IsL w'.val _ _
    rw [hw]; exact (h3.push ha).congr fun j _ => by rw [Function.update_eq_self]
  · rintro it ⟨v, w⟩ e hx
    simp only [opening.plain.switch_weight_loop.body, e, bind_tc_ok]
    exact ⟨w, rfl, hx.2⟩
  · intro sums h2
    step with scales_spec sw as ⟨v, hv⟩
    exact WP.spec_mono (dot_spec v.deref sums.deref hv.deref h2.deref) fun r hr => by rw [hr, min_self, ringWeight]

theorem row_weight_spec (x : U32) (pt : Slice e.E) (h : Pt IsL pt.val n p) (hn : n ≤ 64) : opening.plain.row_weight x pt ⦃ r =>
    toL r = ∏ b ∈ range n, (1 + p b + p b * algebraMap K L (Fields.cm (x.val >>> b))) ⦄ := by
  unfold opening.plain.row_weight opening.plain.row_weight_loop
  have hl : pt.len.val = n := by simpa using h.1
  step as ⟨one, h1⟩
  refine range_loop _ n (fun j y => toL y = ∏ b ∈ range j, (1 + p b + p b * algebraMap K L (Fields.cm (x.val >>> b)))) _ _ _ hl
    (by simp) (by simp [h1]) ?_ ?_
  · intro i it it' y hi e hy
    simp only [opening.plain.row_weight_loop.body, e, bind_tc_ok, lift]
    step with slice_get h i hi as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with slice_get h i hi as ⟨a', ha'⟩
    step as ⟨k, hk⟩
    step as ⟨m, hm⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨z, hz⟩
    have hc : (UScalar.cast .U64 x).val = x.val := by simp
    exact ⟨z, rfl, by rw [hz, hy, hf, hb, hd, ha, ha', hm, hk, hc, prod_range_succ]⟩
  · intro it y e hy
    simp only [opening.plain.row_weight_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy⟩
theorem row_weights_spec (xs : Slice U32) (pt : Slice e.E) (h : Pt IsL pt.val n p) (hn : n ≤ 64) :
    opening.plain.row_weights xs pt ⦃ r => Pt IsL r.val xs.length fun t =>
      ∏ b ∈ range n, (1 + p b + p b * algebraMap K L (Fields.cm ((xs.val.map (·.val)).getD t 0 >>> b))) ⦄ := by
  unfold opening.plain.row_weights opening.plain.row_weights_loop
  refine push_pt0 _ _ _ _ (by simp) _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.plain.row_weights_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with row_weight_spec x pt h hn as ⟨a, ha⟩
    step as ⟨w, hw⟩
    exact ⟨a, w, rfl, hw, by simp [IsL, ha, hx, hi]⟩
  · intro it it' v e
    simp only [opening.plain.row_weights_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

theorem fold_row_spec (rows : Slice U64) (a : Usize) (ws : Slice e.E) (h : Pt IsL ws.val n p) (ha : a.val + n ≤ rows.length) :
    opening.plain.fold_row rows a ws ⦃ r =>
      toL r = ∑ k ∈ range n, p k * algebraMap K L (Fields.word ((wds rows.val).getD (a.val + k) 0)) ⦄ := by
  unfold opening.plain.fold_row opening.plain.fold_row_loop
  have hl : ws.len.val = n := by simpa using h.1
  refine range_loop _ n (fun j y => toL y = ∑ k ∈ range j, p k * algebraMap K L (Fields.word ((wds rows.val).getD (a.val + k) 0)))
    _ _ _ hl (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' y hi e hy
    simp only [opening.plain.fold_row_loop.body, e, bind_tc_ok]
    step with slice_get h i hi as ⟨b, hb⟩
    step as ⟨k, hk⟩
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    step as ⟨z, hz⟩
    have hk' : a.val + i.val < rows.val.length := by scalar_tac
    refine ⟨z, rfl, ?_⟩
    rw [hz, hy, hd, hb, sum_range_succ, hx]
    simp [wds, hk, hk', toK]
  · intro it y e hy
    simp only [opening.plain.fold_row_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy⟩
theorem fold_words_spec (rows : Slice U64) (count : Usize) (ws : Slice e.E) (h : Pt IsL ws.val n p)
    (hr : count.val * n ≤ rows.length) : opening.plain.fold_words rows count ws ⦃ r => Pt IsL r.val count.val fun i =>
      ∑ k ∈ range n, p k * algebraMap K L (Fields.word ((wds rows.val).getD (n * i + k) 0)) ⦄ := by
  unfold opening.plain.fold_words opening.plain.fold_words_loop
  have hl : ws.len.val = n := by simpa using h.1
  refine push_pt0 _ _ _ _ rfl _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.plain.fold_words_loop.body, e, bind_tc_ok]
    have h1 : n * i.val + n ≤ rows.length := by nlinarith
    have h2 : ws.len.val * i.val ≤ Usize.max := by rw [hl]; scalar_tac
    step as ⟨k, hk⟩
    step with fold_row_spec rows k ws h (by rw [hk, hl]; exact h1) as ⟨a, ha⟩
    step as ⟨w, hw⟩
    exact ⟨a, w, rfl, hw, by rw [IsL, ha, hk, hl]⟩
  · intro it it' v e
    simp only [opening.plain.fold_words_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

end Refine.FlatRegistered.Code
