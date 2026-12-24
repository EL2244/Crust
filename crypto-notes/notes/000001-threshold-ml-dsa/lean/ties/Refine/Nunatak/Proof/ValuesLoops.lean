import Refine.Nunatak.Proof.ValuesBase
import Refine.Mldsa.Proof.Scalar
/-! # The loops of signing that work place by place -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len ringQ lateBits

@[step] theorem widen_spec (v : Slice U8) : online.widen v ⦃ r => nats r.val = nats v.val ⦄ := by
  unfold online.widen online.widen_loop
  step with zeros_spec as ⟨out, ho⟩
  refine WP.spec_mono (fill_vec _ (fun j (x : U32) => x.val = (v.val[j]!).val) _ out id ho ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [online.widen_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, by rw [hc, ha]; simp_lists; scalar_tac, by rw [hb]⟩
  · intro it it' x e; simp [online.widen_loop.body, e]
  · rintro _ ⟨x, rfl, hl, h⟩
    simpa using nats_ext (f := id) (by simpa using hl) (fun j hj => h j (by simpa using hj))

@[step] theorem narrow_spec (v : Slice U32) : online.narrow v ⦃ r => nats r.val = (nats v.val).map (· % 256) ⦄ := by
  unfold online.narrow online.narrow_loop
  step with zeros_spec as ⟨out, ho⟩
  refine WP.spec_mono (fill_vec _ (fun j (x : U8) => x.val = (v.val[j]!).val % 256) _ out id ho ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [online.narrow_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, by rw [hc, ha]; simp_lists; simp, by rw [hb]⟩
  · intro it it' x e; simp [online.narrow_loop.body, e]
  · rintro _ ⟨x, rfl, hl, h⟩
    exact nats_ext (by simpa using hl) (fun j hj => h j (by simpa using hj))

@[step] theorem tops_spec (v : Slice U32) (V : Vec 6 Fq) (h : Below q v.val V) :
    online.tops v ⦃ r => Fins r.val (topBits V) ⦄ := by
  obtain ⟨hl, hv⟩ := below_at.1 h
  unfold online.tops online.tops_loop
  step with zeros_spec as ⟨out, ho⟩
  refine WP.spec_mono (fill_vec _ (fun j (x : U32) => x.val = (v.val[j]!).val / 128) _ out id ho ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [online.tops_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨c, hc, _⟩
    · simp
    step as ⟨_, back, _, hb⟩
    exact ⟨c, by rw [hc, ha, lateBits, Nat.shiftRight_eq_div_pow]; simp_lists, by rw [hb]⟩
  · intro it it' x e; simp [online.tops_loop.body, e]
  · rintro _ ⟨x, rfl, hx, h⟩
    refine fins_iff.2 ⟨by simpa [hl] using hx, fun i => ?_⟩
    have := val_lt_q (V i)
    rw [h i (by simp [hl]), hv i]
    simp only [topBits, Fin.val_ofNat]
    omega

@[step] theorem lows_spec (v : Slice U32) (V : Vec 6 Fq) (h : Below q v.val V) :
    online.lows v ⦃ r => Fins r.val (lowBits7 V) ⦄ := by
  obtain ⟨hl, hv⟩ := below_at.1 h
  unfold online.lows online.lows_loop
  step with zeros_spec as ⟨out, ho⟩
  refine WP.spec_mono (fill_vec _ (fun j (x : U32) => x.val = (v.val[j]!).val % 128) _ out id ho ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [online.lows_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨c, hc, _⟩
    · simp
    have hc' : c.val = 128 := by rw [hc, lateBits]; simp [U32.size, U32.numBits]
    step as ⟨d, hd⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨f, hf⟩
    exact ⟨f, by rw [hf, Scalar.and_low (k := 7) (by omega), ha]; simp_lists; norm_num, by rw [hb]⟩
  · intro it it' x e; simp [online.lows_loop.body, e]
  · rintro _ ⟨x, rfl, hx, h⟩
    refine fins_iff.2 ⟨by simpa [hl] using hx, fun i => ?_⟩
    rw [h i (by simp [hl]), hv i]
    simp only [lowBits7, Fin.val_ofNat]

@[step] theorem sum_spec {n : ℕ} (other : Slice U32) (own : Std.Array (alloc.vec.Vec U32) 2#usize) (O A B : Fin n → Fq)
    (ho : Below q other.val O) (ha : Below q (own.val[0]!).val A) (hb : Below q (own.val[1]!).val B) :
    online.sum other own ⦃ r => Below q r.val (O + A + B) ⦄ := by
  obtain ⟨l0, v0⟩ := below_at.1 ho
  obtain ⟨l1, v1⟩ := below_at.1 ha
  obtain ⟨l2, v2⟩ := below_at.1 hb
  unfold online.sum online.sum_loop
  step with zeros_spec as ⟨out, hout⟩
  refine WP.spec_mono (fill_vec _ (fun j (x : U32) => ∀ h : j < n, x.val = ((O + A + B) ⟨j, h⟩).val) _ out id hout ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hn : i.val < n := by simpa [l0] using hi
    have e0 := v0 ⟨i, hn⟩
    have e1 := v1 ⟨i, hn⟩
    have e2 := v2 ⟨i, hn⟩
    have b0 := val_lt_q (O ⟨i, hn⟩)
    have b1 := val_lt_q (A ⟨i, hn⟩)
    have b2 := val_lt_q (B ⟨i, hn⟩)
    simp only [online.sum_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with at_zero as ⟨w, hw⟩
    subst hw
    step with at_vecu as ⟨c, hc⟩
    have ea : a.val = (O ⟨i, hn⟩).val := by rw [← e0, ha]; simp_lists
    have ec : c.val = (A ⟨i, hn⟩).val := by rw [← e1, hc]
    step with Mldsa.add_spec as ⟨d, hd, hd'⟩
    step with at_one as ⟨w', hw2⟩
    subst hw2
    step with at_vecu as ⟨f, hf⟩
    have ef : f.val = (B ⟨i, hn⟩).val := by rw [← e2, hf]
    step with Mldsa.add_spec as ⟨g, hg, hg'⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨g, fun _ => residue_of_cast hg ?_, by rw [hb]⟩
    rw [hg', hd', ea, ec, ef]; simp
  · intro it it' x e; simp [online.sum_loop.body, e]
  · rintro _ ⟨x, rfl, hx, h⟩
    exact below_at.2 ⟨by simpa [l0] using hx, fun i => h i (by simp [l0]) i.isLt⟩

@[step] theorem unmask_spec (masked eta : Slice U8) (other : Slice U32) (M E O : Vec 6 (ZMod 16))
    (hm : Below 16 masked.val M) (he : Below 16 eta.val E) (ho : Below 16 other.val O) :
    online.unmask masked eta other ⦃ r => Below 16 r.val (M - E - O) ⦄ := by
  obtain ⟨l0, v0⟩ := below_at.1 hm
  obtain ⟨l1, v1⟩ := below_at.1 he
  obtain ⟨l2, v2⟩ := below_at.1 ho
  unfold online.unmask online.unmask_loop
  step with zeros_spec as ⟨out, hout⟩
  have key := fill_vec (fun (iter1, w11) => online.unmask_loop.body masked eta other iter1 w11)
    (fun j (x : U32) => ∀ h : j < 6 * 256, x.val = ((M - E - O) ⟨j, h⟩).val) params.COMMIT_LEN out id hout ?_ ?_
  · step with key as ⟨r, x, hr, hx, h⟩
    simp only [ct.open_slice, bind_tc_ok, WP.spec_ok]
    subst hr
    exact below_at.2 ⟨by simpa using hx, fun i => h i (by simpa using i.isLt) i.isLt⟩
  · intro i it it' x hi e hx
    have hn : i.val < 6 * 256 := by simpa using hi
    have e0 := v0 ⟨i, hn⟩
    have e1 := v1 ⟨i, hn⟩
    have e2 := v2 ⟨i, hn⟩
    simp only [commitLen] at hx
    simp only [online.unmask_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨c, hc⟩
    step as ⟨c', hc'⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨k, hk⟩
    have ea : a'.val = (M ⟨i, hn⟩).val := by rw [← e0, ha', ha]; simp_lists; scalar_tac
    have ec : c'.val = (E ⟨i, hn⟩).val := by rw [← e1, hc', hc]; simp_lists; scalar_tac
    have ef : f.val = (O ⟨i, hn⟩).val := by rw [← e2, hf]; simp_lists
    refine ⟨k, fun _ => ?_, by rw [hb]⟩
    rw [hk, Scalar.and_low (k := 4) rfl, hg, core.num.U32.wrapping_sub_val_eq, hd, core.num.U32.wrapping_sub_val_eq, ea, ec, ef,
      Scalar.size_eq]
    show _ = (M ⟨i, hn⟩ - E ⟨i, hn⟩ - O ⟨i, hn⟩).val
    generalize M ⟨i, hn⟩ = m; generalize E ⟨i, hn⟩ = y; generalize O ⟨i, hn⟩ = o
    revert m y o
    decide +kernel
  · intro it it' x e; simp [online.unmask_loop.body, e]

@[step] theorem all_below_spec (v : Slice U32) (bound : U32) :
    online.all_below v bound ⦃ b => b = true ↔ ∀ x ∈ v.val, x.val < bound.val ⦄ := by
  unfold online.all_below online.all_below_loop
  refine WP.spec_mono (all_loop _ (fun j => (v.val[j]!).val < bound.val) _ _ true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [online.all_below_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have : a = v.val[i.val]! := by rw [ha]; simp_lists
    rw [← this]
    split
    · rename_i h; simp; intro; scalar_tac
    · rename_i h
      have : a.val < bound.val := by scalar_tac
      cases x <;> simp [this]
  · intro it it' x e; simp [online.all_below_loop.body, e]
  · intro r h
    rw [h]
    simp only [true_and]
    constructor
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := h j (by simp) (by simpa using hj)
      rwa [getElem!_pos v.val j hj] at this
    · intro h j _ hj
      have hj : j < v.val.length := by simpa using hj
      rw [getElem!_pos v.val j hj]; exact h _ (List.getElem_mem hj)

theorem rows_inner (v : Slice U32) (h : 1536 ≤ v.val.length) (x : Std.Array Mldsa.Poly 8#usize) (p : Usize) (hp : p.val < 6) :
    online.rows_loop0_loop0 ⟨0#usize, 256#usize⟩ v x p ⦃ y => ∃ a : Mldsa.Poly, y = x.set p a ∧
      ∀ j < 256, a.val[j]! = v.val[256 * p.val + j]! ⦄ := by
  unfold online.rows_loop0_loop0
  refine index_loop _ (fun k (y : Std.Array Mldsa.Poly 8#usize) => ∃ a : Mldsa.Poly, y = x.set p a ∧
    ∀ j < k, a.val[j]! = v.val[256 * p.val + j]!) _ _ _ x (by simp) ⟨x.val[p.val]!, set_same x p, by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨a, rfl, ha⟩
    have hj : j.val < 256 := hj
    simp only [online.rows_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_slice as ⟨w, hw⟩
    step as ⟨c, back, hc, hb⟩
    step as ⟨d, hd⟩
    have hc' : c = a := by rw [hc]; simp_lists
    refine ⟨_, rfl, d, by rw [hb, set_twice], fun k hk => ?_⟩
    rw [hd, hc']
    by_cases e : k = j.val
    · subst e; rw [← hi, ← hi1, ← hw]; simp_lists
    · rw [← ha k (by omega)]; simp_lists
  · rintro it it' y e h
    simp only [online.rows_loop0_loop0.body, e, bind_tc_ok]; exact ⟨_, rfl, h⟩

@[step] theorem rows_spec (v : Slice U32) (h : 1536 ≤ v.val.length) :
    online.rows v ⦃ r => ∀ p < 6, ∀ j < 256, (r.val[p]!).val[j]! = v.val[256 * p + j]! ⦄ := by
  unfold online.rows online.rows_loop0
  step as ⟨n, hn⟩
  have hn : n.val = 6 := by rw [hn]; simp
  refine WP.spec_mono (fill_loop _ (fun p (a : Mldsa.Poly) => ∀ j < 256, a.val[j]! = v.val[256 * p + j]!) _ _ _ (by simp)
    (by simp [hn]) ?_ ?_) fun r h p hp => h.1 p (by simp) (by omega)
  · intro p it it' x _ hp e _ _
    simp only [online.rows_loop0.body, e, bind_tc_ok]
    step with rows_inner as ⟨y, a, hy, ha⟩
    exact ⟨_, ha, by rw [hy]⟩
  · intro it it' x e; simp [online.rows_loop0.body, e]

end Refine.Nunatak
