import Sylvanite.Proof.Impl.NizkProjT1
import Sylvanite.Proof.Impl.Zq
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

variable {W : Usize}

abbrev PjTab (W : Usize) := Array (Array U64 W) 256#usize
abbrev PjCell (W : Usize) := Array (Array U64 W) 8#usize

theorem pj_byte {w a b : U64} {c : Usize} {t : ℕ} (ha : a.val = w.val >>> (8 * t))
    (hb : b.val = (a &&& 255#u64).val) (hc : c = UScalar.cast .Usize b) : c.val = byteOf w.val t := by
  have h : b.val = byteOf w.val t := by rw [hb, and255, ha, Nat.shiftRight_eq_div_pow]; rfl
  have := byteOf_lt w.val t
  rw [hc, UScalar.cast_val_eq, h]
  apply Nat.mod_eq_of_lt
  have : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; rcases this with h | h <;> rw [h] <;> decide
  omega

theorem pj_add_word (a : PjCell W) (t0 t1 : PjTab W) (w0 w1 : U64) {A T : ℕ} {F f0 f1 : ℕ → ℕ → ZMod q}
    (ha : ∀ t < 8, LRep q a.val[t]! A (F t)) (h0 : ∀ v < 256, LRep q t0.val[v]! T (f0 v))
    (h1 : ∀ v < 256, LRep q t1.val[v]! T (f1 v)) (hb : A + (T + T) < 2 ^ 64) :
    nizk_proj.add_word a t0 t1 w0 w1 ⦃ o => ∀ t < 8, LRep q o.val[t]! (A + (T + T))
      fun l => F t l + (f0 (byteOf w0.val t) l + f1 (byteOf w1.val t) l) ⦄ := by
  unfold nizk_proj.add_word nizk_proj.add_word_loop
  apply loop.spec_decr_nat (fun (p : PjCell W × U64 × U64 × Usize) => 8 - p.2.2.2.val)
    (fun p => p.2.1.val = w0.val >>> (8 * p.2.2.2.val) ∧ p.2.2.1.val = w1.val >>> (8 * p.2.2.2.val) ∧
      ∀ t < 8, if t < p.2.2.2.val then LRep q p.1.val[t]! (A + (T + T))
      (fun l => F t l + (f0 (byteOf w0.val t) l + f1 (byteOf w1.val t) l)) else LRep q p.1.val[t]! A (F t))
  · rintro ⟨o, x0, x1, t⟩ ⟨hx0, hx1, h2⟩
    dsimp only at hx0 hx1 h2 ⊢
    unfold nizk_proj.add_word_loop.body sylvanite_ct.barrier64
    simp only [bind_tc_ok]
    split
    · have ht : t.val < 8 := by scalar_tac
      step as ⟨i2, hi2, _⟩
      step as ⟨i3, hi3⟩
      have e3 := pj_byte hx0 hi2 hi3
      have := byteOf_lt w0.val t.val
      step with aidx_spec as ⟨a1, ha1⟩
      step as ⟨i5, hi5, _⟩
      step as ⟨i6, hi6⟩
      have e6 := pj_byte hx1 hi5 hi6
      have := byteOf_lt w1.val t.val
      step with aidx_spec as ⟨a2, ha2⟩
      have r1 := h0 _ (byteOf_lt w0.val t.val)
      have r2 := h1 _ (byteOf_lt w1.val t.val)
      rw [e3] at ha1; rw [e6] at ha2
      rw [← ha1] at r1; rw [← ha2] at r2
      step with pj_lanes_add _ _ r1 r2 (by omega) as ⟨u, hu⟩
      step with aidx_spec as ⟨a3, ha3⟩
      have r3 := h2 _ ht
      rw [if_neg (by omega), ← ha3] at r3
      step with pj_lanes_add _ _ r3 hu hb as ⟨a4, ha4⟩
      step with aupd_spec as ⟨o1, ho⟩
      step as ⟨y0, hy0, _⟩
      step as ⟨y1, hy1, _⟩
      step as ⟨t2, ht2⟩
      refine ⟨?_, ?_, fun s hs => ?_, by omega⟩
      · rw [hy0, hx0, ht2, Nat.mul_add, Nat.shiftRight_add]
      · rw [hy1, hx1, ht2, Nat.mul_add, Nat.shiftRight_add]
      rw [ho, pj_get_set _ _ (by simp; omega)]
      have := h2 s hs
      by_cases c : s = t.val
      · subst c; rw [if_pos (by omega), if_pos rfl]; exact ha4
      · rw [if_neg c]
        split_ifs at this ⊢ <;> omega
    · simp only [WP.spec_ok]
      intro s hs
      have := h2 s hs
      rwa [if_pos (by scalar_tac)] at this
  · exact ⟨by simp, by simp, fun t ht => by simpa using ha t ht⟩

/-- Cell `t` of entry `j` holds column `8 j + t`. -/
def AccRep (q : ℕ) (acc : List (PjCell W)) (n A : ℕ) (F : ℕ → ℕ → ZMod q) : Prop :=
  acc.length = n ∧ ∀ j < n, ∀ t < 8, LRep q acc[j]!.val[t]! A (F (8 * j + t))

theorem pj_add_rows (acc : Slice (PjCell W)) (t0 t1 : PjTab W) (r0 r1 : Slice U64) {n A T : ℕ}
    {F f0 f1 : ℕ → ℕ → ZMod q} (ha : AccRep q acc.val n A F) (h0 : ∀ v < 256, LRep q t0.val[v]! T (f0 v))
    (h1 : ∀ v < 256, LRep q t1.val[v]! T (f1 v)) (hb : A + (T + T) < 2 ^ 64) (l0 : r0.val.length = n)
    (l1 : r1.val.length = n) :
    nizk_proj.add_rows acc t0 t1 r0 r1 ⦃ o => AccRep q o.val n (A + (T + T))
      fun j l => F j l + (f0 (byteAt r0.val j) l + f1 (byteAt r1.val j) l) ⦄ := by
  unfold nizk_proj.add_rows nizk_proj.add_rows_loop
  apply loop.spec_decr_nat (fun (p : Slice (PjCell W) × Usize) => n - p.2.val)
    (fun p => p.1.val.length = n ∧ ∀ j < n, ∀ t < 8, if j < p.2.val then LRep q p.1.val[j]!.val[t]! (A + (T + T))
      (fun l => F (8 * j + t) l + (f0 (byteOf r0.val[j]!.val t) l + f1 (byteOf r1.val[j]!.val t) l))
      else LRep q p.1.val[j]!.val[t]! A (F (8 * j + t)))
  · rintro ⟨o, j⟩ ⟨hl, h2⟩
    dsimp only at hl h2 ⊢
    unfold nizk_proj.add_rows_loop.body
    dsimp only
    split
    · have hj : j.val < n := by scalar_tac
      step as ⟨a, back, hA, hback⟩
      step with idx_spec as ⟨w0, hw0⟩
      step with idx_spec as ⟨w1, hw1⟩
      have r : ∀ t < 8, LRep q a.val[t]! A (F (8 * j.val + t)) := fun t ht => by
        have := h2 _ hj t ht
        rwa [if_neg (by omega), getElem!_pos o.val j.val (by omega), ← hA] at this
      step with pj_add_word a t0 t1 w0 w1 r h0 h1 hb as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      subst hback
      simp only [Slice.set_val_eq]
      refine ⟨by simpa using hl, fun s hs t ht => ?_, by omega⟩
      rw [pj_get_set _ _ (by omega)]
      have := h2 s hs t ht
      by_cases c : s = j.val
      · subst c; rw [if_pos (by omega), if_pos rfl, ← hw0, ← hw1]; exact ha1 t ht
      · rw [if_neg c]
        split_ifs at this ⊢ <;> omega
    · simp only [WP.spec_ok]
      refine ⟨hl, fun s hs t ht => ?_⟩
      have := h2 s hs t ht
      rw [if_pos (by scalar_tac)] at this
      have e1 : (8 * s + t) / 8 = s := by omega
      have e2 : (8 * s + t) % 8 = t := by omega
      simpa only [byteAt, e1, e2] using this
  · exact ⟨ha.1, fun j hj t ht => by simpa using ha.2 j hj t ht⟩

theorem pj_plane (h : Zq.WF z q) (acc : Slice (PjCell W)) (c : Usize) {n A F} (ha : AccRep q acc.val n A F)
    (hc : c.val < W.val) (hn : 8 * n ≤ 2 ^ 20) :
    nizk_proj.plane z acc c ⦃ o => IsVec q (8 * n) o.val fun j => F j c.val ⦄ := by
  unfold nizk_proj.plane
  have hl := ha.1
  have := usize_max_ge
  step as ⟨m, hm⟩
  have hm' : m.val = 8 * n := by scalar_tac
  unfold nizk_proj.plane_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => 8 * n - p.2.val)
    (fun p => p.2.val ≤ 8 * n ∧ IsVec q p.2.val p.1.val fun j => F j c.val)
  · rintro ⟨o, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_proj.plane_loop.body
    split
    · have hj : j.val < 8 * n := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with idx_spec as ⟨a, hA⟩
      step with aidx_spec as ⟨a1, hA1⟩
      step with aidx_spec as ⟨x, hx⟩
      step with reduce_spec h as ⟨y, hy, hy'⟩
      have := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hj1]
      refine h2.psnoc hy ?_
      have := (ha.2 i.val (by omega) i1.val (by omega) c.val hc).2
      rw [hy', hx, hA1, hA, this, show 8 * i.val + i1.val = j.val by omega]
    · simp only [WP.spec_ok]
      have : j.val = 8 * n := by scalar_tac
      exact this ▸ h2
  · exact ⟨by simp, IsVec.pnil _⟩

theorem pj_planes (h : Zq.WF z q) (acc : Slice (PjCell W)) (e : Usize) {n A F} (ha : AccRep q acc.val n A F)
    (he : e.val ≤ W.val) (hn : 8 * n ≤ 2 ^ 20) :
    nizk_proj.planes z acc e ⦃ o => IsMat q e.val (8 * n) o.val fun c j => F j c ⦄ := by
  unfold nizk_proj.planes nizk_proj.planes_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => e.val - p.2.val)
    (fun p => p.2.val ≤ e.val ∧ IsMat q p.2.val (8 * n) p.1.val fun c j => F j c)
  · rintro ⟨o, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_proj.planes_loop.body
    split
    · have hc : c.val < e.val := by scalar_tac
      step with pj_plane h acc c ha (by omega) hn as ⟨v, hv⟩
      have hl := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, ⟨by simp [ho1, hl, hc1], fun i hi => ?_⟩, by omega⟩
      rw [ho1]
      by_cases a : i < c.val
      · have : (o.val ++ [v])[i]! = o.val[i]! := by simp_lists
        rw [this]; exact h2.row i a
      · obtain rfl : i = o.val.length := by omega
        simpa [hl] using hv
    · simp only [WP.spec_ok]
      have : c.val = e.val := by scalar_tac
      exact this ▸ h2
  · exact ⟨by simp, rfl, fun _ h => by simp at h⟩

/-- Four rows of the matrix are the terms that one byte selects. -/
theorem pj_four {p : nizk_proj.Proj} {r : List U64} {B} {X : Raw B} {sid} (hr : RWords p r X sid)
    (hc : 8 ∣ p.cols.val) {g j : ℕ} (hg : g < p.rows.val / 4) (hj : j < p.cols.val) (x : ℕ → ZMod q)
    {s : List U64} (hs : ∀ i < p.cols.val / 8, s[i]! = r[g * (p.cols.val / 8) + i]!) :
    pjSel q x (byteAt s j) = ∑ t ∈ range 4, x t * X.bin q p.cols.val sid (4 * g + t) j := by
  unfold pjSel byteAt
  rw [hs _ (by omega)]
  exact sum_congr rfl fun t ht => by rw [hr.bin hc hg (mem_range.1 ht) hj]

theorem pj_clone {T : Type} {N : Usize} (c : core.clone.Clone T) (a : Array T N) (h : ∀ x ∈ a.val, c.clone x = .ok x) :
    core.array.CloneArray.clone c a = .ok a := by
  obtain ⟨b, h1, h2⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec c a h)
  rw [h1, h2]

theorem pj_transposed_w (h : Zq.WF z q) (p : nizk_proj.Proj) (r : Slice U64) (gam : Slice VecU) (first : Usize)
    {B e N G} {X : Raw B} {sid} (hp : Proj.WF q p B) (hr : RWords p r.val X sid) (hg : IsMat q e N gam.val G)
    (he : e ≤ W.val) (hN : first.val + p.rows.val ≤ N) (hU : first.val + p.rows.val ≤ Usize.max) :
    nizk_proj.transposed_w W z p r gam first ⦃ o => IsMat q e p.cols.val o.val
      fun c j => ∑ i ∈ range p.rows.val, G c (first.val + i) * X.bin q p.cols.val sid i j ⦄ := by
  unfold nizk_proj.transposed_w
  have hq := h.lt
  obtain ⟨⟨R, hR⟩, hR'⟩ := hp.rows
  obtain ⟨⟨C, hC⟩, hC', -⟩ := hp.cols
  have hlen : r.val.length = 2 * R * C := by
    rw [hr.length, show p.rows.val / 4 = 2 * R by omega, show p.cols.val / 8 = C by omega]
  have hrl : r.val.length ≤ Usize.max := by scalar_tac
  step as ⟨nw, hnw⟩
  have hn : nw.val = C := by omega
  step with alloc.vec.from_elem_spec as ⟨acc, hacc, _⟩
  · exact pj_clone _ _ fun x _ => pj_clone _ _ fun _ _ => rfl
  let F : ℕ → ℕ → ℕ → ZMod q := fun n j l =>
    if l < e then ∑ i ∈ range n, G l (first.val + i) * X.bin q p.cols.val sid i j else 0
  have key : nizk_proj.transposed_w_loop z p.rows r gam first nw acc 0#usize 0#usize
      ⦃ z1 a => z1 = z ∧ AccRep q a.val C (R * (16 * q)) (F p.rows.val) ⦄ := by
    unfold nizk_proj.transposed_w_loop
    apply loop.spec_decr_nat (fun (s : alloc.vec.Vec (PjCell W) × Usize × Usize) => p.rows.val - s.2.2.val)
      (fun s => ∃ k ≤ R, s.2.2.val = 8 * k ∧ s.2.1.val = 2 * k * C ∧ AccRep q s.1.val C (k * (16 * q)) (F (8 * k)))
    · rintro ⟨a, o, i⟩ ⟨k, hk, h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold nizk_proj.transposed_w_loop.body
      split
      · rename_i hlt
        have hk' : k < R := by have := (UScalar.lt_equiv _ _).1 hlt; omega
        have hb : 2 * k * C + 2 * C ≤ 2 * R * C := by nlinarith
        step as ⟨i2, hi2⟩
        step with pj_table hq z.q h.q_eq gam i2 hg he (by omega) (by omega) as ⟨t0, ht0⟩
        step as ⟨i3, hi3⟩
        step with pj_table hq z.q h.q_eq gam i3 hg he (by omega) (by omega) as ⟨t1, ht1⟩
        simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
        step as ⟨i4, hi4⟩
        step with prange_spec as ⟨s1, l1, hs1⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step with prange_spec as ⟨s2, l2, hs2⟩
        have hov : k * (16 * q) + (8 * q + 8 * q) < 2 ^ 64 := by
          have : k * q ≤ 128 * q := Nat.mul_le_mul_right _ (by omega)
          rw [show k * (16 * q) = 16 * (k * q) by ring]; omega
        step with pj_add_rows (acc := _) t0 t1 s1 s2 (by exact h3) ht0 ht1 hov (by omega) (by omega) as ⟨s3, hs3⟩
        step as ⟨o1, ho1⟩
        step as ⟨i7, hi7⟩
        refine ⟨⟨k + 1, hk', by omega, by rw [ho1, hi5, h2, hn]; ring, hs3.1, fun j hj t ht => ?_⟩, by omega⟩
        refine (hs3.2 j hj t ht).mono (le_of_eq (by ring)) fun l _ => ?_
        simp only [F]
        split_ifs
        · have hj' : 8 * j + t < p.cols.val := by omega
          have e8 : p.cols.val / 8 = C := by omega
          rw [pj_four hr ⟨C, hC⟩ (g := 2 * k) (by omega) hj' _ (fun i hi => by
              rw [hs1 i (by omega), h2, e8]),
            pj_four hr ⟨C, hC⟩ (g := 2 * k + 1) (by omega) hj' _ (fun i hi => by
              rw [hs2 i (by omega), hi4, h2, hn, e8]; congr 2; ring),
            show 8 * (k + 1) = 8 * k + 4 + 4 by ring, sum_range_add, sum_range_add, add_assoc]
          congr 2 <;> refine sum_congr rfl fun t _ => ?_ <;> congr 2 <;> omega
        · simp
      · simp only [WP.spec_ok]
        rename_i hlt
        have : k = R := by have := mt (UScalar.lt_equiv _ _).2 hlt; omega
        subst this
        exact ⟨rfl, hR ▸ h3⟩
    · refine ⟨0, by omega, rfl, by simp, by simp [hacc, hn], fun j hj t ht => ?_⟩
      dsimp only
      have : acc.val[j]! = Array.repeat 8#usize (Array.repeat W 0#u64) := by
        rw [hacc, getElem!_pos _ _ (by simp; omega)]; simp
      rw [this, rep_get _ _ (by simpa using ht)]
      exact (pj_zero q).mono (by simp) fun l _ => by simp [F]
  step with key as ⟨z1, a, hz, ha⟩
  subst hz
  have hl := hg.len
  have hE : (Slice.len gam).val = e := (Slice.len_val gam).trans hl
  step with pj_planes h a.deref (Slice.len gam) (by rw [deref_val]; exact ha) (by omega) (by omega) as ⟨o, ho⟩
  rw [hE, ← hC] at ho
  exact ho.congr fun c hc j _ => by simp [F, hc]

@[step] theorem transposed_spec (h : Zq.WF z q) (p : nizk_proj.Proj) (r : Slice U64) (gam : Slice VecU) (first : Usize)
    {B e N G} {X : Raw B} {sid} (hp : Proj.WF q p B) (hr : RWords p r.val X sid) (hg : IsMat q e N gam.val G)
    (he : e ≤ 8) (hN : first.val + p.rows.val ≤ N)
    (hU : first.val + p.rows.val ≤ Usize.max) :
    nizk_proj.transposed z p r gam first ⦃ o => IsMat q e p.cols.val o.val
      fun c j => ∑ i ∈ range p.rows.val, G c (first.val + i) * X.bin q p.cols.val sid i j ⦄ := by
  unfold nizk_proj.transposed
  have hl := hg.len
  dsimp only
  split
  · exact pj_transposed_w h p r gam first hp hr hg (by scalar_tac) hN hU
  · split
    · exact pj_transposed_w h p r gam first hp hr hg (by scalar_tac) hN hU
    · exact pj_transposed_w h p r gam first hp hr hg (by scalar_tac) hN hU

end Sylvanite.Impl
