import Sylvanite.Proof.Impl.FpLanesMul
import Sylvanite.Proof.Impl.FpLanesSqr
import Sylvanite.Proof.Impl.FpPow
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

section
variable {c : fp_lanes.Lanes L} {a b : L32 L} {x y : ℕ → ZMod p}

theorem lp_mul (hc : Lanes.WF c p) (ha : Rep8 p a x) (hb : Rep8 p b y) :
    fp_lanes.mul c a b ⦃ r => Rep8 p r (x * y) ⦄ := lanes_mul_spec hc ha hb
theorem lp_sqr (hc : Lanes.WF c p) (ha : Rep8 p a x) :
    fp_lanes.sqr c a ⦃ r => Rep8 p r (x ^ 2) ⦄ := lanes_sqr_spec hc ha
theorem lp_one (hc : Lanes.WF c p) : Rep8 p c.one 1 := hc.one

theorem lp_table (hc : Lanes.WF c p) (ha : Rep8 p a x) :
    fp_lanes.table c a ⦃ t => ∀ i (h : i < t.val.length), Rep8 p t.val[i] (x ^ i) ⦄ := by
  unfold fp_lanes.table fp_lanes.table_loop
  apply loop.spec_decr_nat (fun (s : Array (L32 L) 16#usize × Usize) => 16 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ ∀ i < s.2.val, (h : i < s.1.val.length) → Rep8 p s.1.val[i] (x ^ i))
  · rintro ⟨t, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have hl : t.val.length = 16 := by simp
    unfold fp_lanes.table_loop.body
    split
    · have hi : i.val < 16 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨f, hf⟩
      have := h2 j.val (by omega) (by omega)
      rw [← hf] at this
      step with lp_mul hc this ha as ⟨g, hg⟩
      step as ⟨t1, ht1⟩
      step as ⟨i1, hi1⟩
      subst ht1
      refine ⟨by omega, fun u hu hu' => ?_, by omega⟩
      simp only [Array.set_val_eq, List.getElem_set]
      split_ifs with e
      · rw [← e, show i.val = j.val + 1 by omega, pow_succ]; exact hg
      · exact h2 u (by omega) _
    · have hi : 16 ≤ i.val := by scalar_tac
      simp only [WP.spec_ok]
      exact fun u hu => h2 u (by omega) hu
  · refine ⟨by simp, fun i hi h => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    simpa using lp_one hc

theorem lp_pow_word (hc : Lanes.WF c p) (t : Array (L32 L) 16#usize)
    (ht : ∀ i (h : i < t.val.length), Rep8 p t.val[i] (x ^ i)) (ha : Rep8 p a y) (fresh : Bool) (hf : fresh = true → y = 1)
    (w : U64) :
    fp_lanes.pow_word c t a fresh w ⦃ r f => Rep8 p r (y ^ 2 ^ 64 * x ^ w.val) ∧
      (f = true → y ^ 2 ^ 64 * x ^ w.val = 1) ⦄ := by
  unfold fp_lanes.pow_word fp_lanes.pow_word_loop
  have hl : t.val.length = 16 := by simp
  apply loop.spec_decr_nat (fun (s : L32 L × Bool × U32) => s.2.2.val)
    (fun s => ∃ k ≤ 16, s.2.2.val = 4 * k ∧ ∃ z, z = y ^ 16 ^ (16 - k) * x ^ (w.val / 16 ^ k) ∧
      Rep8 p s.1 z ∧ (s.2.1 = true → z = 1))
  · rintro ⟨r, f, s⟩ ⟨k, h1, h2, z, hz, h3, h4⟩
    dsimp only at h2 h3 h4 ⊢
    unfold fp_lanes.pow_word_loop.body
    split
    · have hs : 0 < s.val := by scalar_tac
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      step as ⟨s1, hs1⟩
      have sq4 : (if f = true then Result.ok r else do
          let f ← fp_lanes.sqr c r
          let f1 ← fp_lanes.sqr c f
          let f2 ← fp_lanes.sqr c f1
          fp_lanes.sqr c f2) ⦃ r1 => Rep8 p r1 (z ^ 16) ⦄ := by
        split
        · rename_i e
          simp only [WP.spec_ok]
          rw [h4 e] at h3 ⊢; simpa using h3
        · step with lp_sqr hc h3 as ⟨q1, g1⟩
          step with lp_sqr hc g1 as ⟨q2, g2⟩
          step with lp_sqr hc g2 as ⟨q3, g3⟩
          have := lp_sqr hc g3
          simpa only [← pow_mul] using this
      step with sq4 as ⟨r1, hr1⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨n, hn⟩
      have e1 : s1.val = 4 * k := by omega
      have ei : i.val = w.val / 16 ^ k := by
        rw [hi, Nat.shiftRight_eq_div_pow, e1, pow_mul]; rfl
      have ei1 : i1.val = i.val % 2 ^ 4 := by
        rw [hi1]; exact Nat.and_two_pow_sub_one_eq_mod i.val 4
      have en : n.val = i1.val := by
        rw [hn, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have : 2 ^ 4 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by omega) (by simp; cases System.Platform.numBits_eq <;> omega)
        omega
      have key : z ^ 16 * x ^ n.val = y ^ 16 ^ (16 - k) * x ^ (w.val / 16 ^ k) := by
        have : w.val / 16 ^ k = w.val / 16 ^ (k + 1) * 16 + n.val := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
        rw [hz, this, show 16 - k = 16 - (k + 1) + 1 by omega]
        generalize w.val / 16 ^ (k + 1) = u
        generalize 16 - (k + 1) = v
        rw [pow_succ 16 v, pow_add x, pow_mul, pow_mul, mul_pow, mul_assoc]
      split
      · step as ⟨g, hg⟩
        have := ht n.val (by omega)
        rw [← hg] at this
        step with lp_mul hc hr1 this as ⟨r2, hr2⟩
        exact ⟨⟨k, by omega, e1, key ▸ hr2, by simp⟩, by omega⟩
      · have : n.val = 0 := by scalar_tac
        rw [this, pow_zero, mul_one] at key
        simp only [WP.spec_ok]
        exact ⟨⟨k, by omega, e1, key ▸ hr1, fun e => by rw [← key, h4 e, one_pow]⟩, by omega⟩
    · have hs : s.val = 0 := by scalar_tac
      obtain rfl : k = 0 := by omega
      simp only [WP.spec_ok]
      have : z = y ^ 2 ^ 64 * x ^ w.val := by rw [hz]; norm_num
      exact ⟨this ▸ h3, this ▸ h4⟩
  · have : w.val / 16 ^ 16 = 0 := Nat.div_eq_of_lt (u64_lt w)
    exact ⟨16, le_rfl, rfl, y, by rw [this]; simp, ha, hf⟩

theorem lp_pow (hc : Lanes.WF c p) (ha : Rep8 p a x) (e : Slice U64) :
    fp_lanes.pow c a e ⦃ r => Rep8 p r (x ^ wordsVal e.val) ⦄ := by
  unfold fp_lanes.pow
  step with lp_table hc ha as ⟨t, ht⟩
  unfold fp_lanes.pow_loop
  apply loop.spec_decr_nat (fun (s : L32 L × Bool × Usize) => s.2.2.val)
    (fun s => s.2.2.val ≤ e.val.length ∧ Rep8 p s.1 (x ^ wordsVal (e.val.drop s.2.2.val)) ∧
      (s.2.1 = true → x ^ wordsVal (e.val.drop s.2.2.val) = 1))
  · rintro ⟨r, f, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp_lanes.pow_loop.body
    split
    · step as ⟨j, hj⟩
      have hi : i.val = j.val + 1 := by scalar_tac
      step as ⟨u, hu⟩
      step with lp_pow_word hc t ht h2 f h3 u as ⟨r1, f1, a1, a2⟩
      have : (x ^ wordsVal (e.val.drop i.val)) ^ 2 ^ 64 * x ^ u.val = x ^ wordsVal (e.val.drop j.val) := by
        rw [wordsVal_drop e.val (i := j.val) (by omega), ← hu, ← hi, ← pow_mul, ← pow_add, add_comm, mul_comm]
      rw [this] at a1 a2
      exact ⟨by omega, a1, a2, by omega⟩
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      simpa [this] using h2
  · exact ⟨by simp, by simpa [wordsVal] using lp_one hc, by simp [wordsVal]⟩

theorem lp_lane (a : L32 L) (l : Usize) (hl : l.val < 8) :
    fp_lanes.lane a l ⦃ r => ∀ i < L.val, g32 r i = l32 a l.val i ⦄ := by
  unfold fp_lanes.lane fp_lanes.lane_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val ≤ L.val ∧ ∀ k < s.2.val, g32 s.1 k = l32 a l.val k)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.lane_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with get32_spec a i l hi hl as ⟨v, hv⟩
      step with upd32 r i v hi as ⟨r1, hr1⟩
      step with usucc i L hi as ⟨j, hj⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [hr1]; split_ifs with e
      · rw [hv, e]
      · exact h2 k (by omega)
    · have e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h2
  · exact ⟨by simp, by simp⟩

theorem lp_set_lane (a : L32 L) (l : Usize) (v : Array U32 L) (hl : l.val < 8) :
    fp_lanes.set_lane a l v ⦃ r => ∀ k i, l32 r k i = if k = l.val then g32 v i else l32 a k i ⦄ := by
  unfold fp_lanes.set_lane fp_lanes.set_lane_loop
  apply loop.spec_decr_nat (fun (s : L32 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val ≤ L.val ∧ ∀ k i, l32 s.1 k i = if k = l.val ∧ i < s.2.val then g32 v i else l32 a k i)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.set_lane_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with idx32 v i hi as ⟨w, hw⟩
      step with set32_spec r i l w hi hl as ⟨r1, hr1⟩
      step with usucc i L hi as ⟨j, hj⟩
      refine ⟨by omega, fun k u => ?_, by omega⟩
      rw [hr1, h2]
      by_cases e : k = l.val ∧ u = i.val
      · rw [if_pos e, if_pos ⟨e.1, by omega⟩, hw, e.2]
      · rw [if_neg e]; exact if_congr (by omega) rfl rfl
    · have e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      intro k u
      rw [h2]
      by_cases d : u < L.val
      · exact if_congr (by omega) rfl rfl
      · rw [if_neg (by omega), g32_of_le v (by omega), l32_of_le a k (by omega), ite_self]
  · exact ⟨by simp, by simp⟩

theorem lp_splat (v : Array U32 L) : fp_lanes.splat v ⦃ r => ∀ l < 8, ∀ i, l32 r l i = g32 v i ⦄ := by
  unfold fp_lanes.splat fp_lanes.splat_loop
  apply loop.spec_decr_nat (fun (s : L32 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val ≤ L.val ∧ ∀ l < 8, ∀ k < s.2.val, l32 s.1 l k = g32 v k)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.splat_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with idx32 v i hi as ⟨w, hw⟩
      step as ⟨r1, hr1⟩
      step with usucc i L hi as ⟨j, hj⟩
      refine ⟨by omega, fun l hl k hk => ?_, by omega⟩
      have := h2 l hl k
      subst hr1
      simp only [l32, Array.set_val_eq] at this ⊢
      rw [get_set' _ _ (by simpa using hi)]
      split_ifs with e
      · rw [e, ← hw, Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate]
      · exact this (by omega)
    · have e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      intro l hl k
      by_cases d : k < L.val
      · exact h2 l hl k (by omega)
      · rw [g32_of_le v (by omega), l32_of_le r l (by omega)]
  · exact ⟨by simp, by simp⟩

theorem lp_norm {v : Array U32 L} (h : Norm v) (i : ℕ) : g32 v i < 2 ^ 29 := by
  by_cases d : i < L.val
  · exact h i d
  · rw [g32_of_le v (by omega)]; norm_num

theorem lp_load (hc : Lanes.WF c p) (z : Slice (fp.Fp L)) (o n : Usize) {g : ℕ → ZMod p}
    (hz : Fp.RepL p z.val g) (hn : n.val ≤ 8) (ho : o.val + n.val ≤ z.val.length) :
    fp_lanes.load c z o n ⦃ r => Rep8 p r fun l => if l < n.val then g (o.val + l) else 1 ⦄ := by
  unfold fp_lanes.load fp_lanes.load_loop
  have hM := z.property
  apply loop.spec_decr_nat (fun (s : L32 L × Usize) => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ Rep8 p s.1 fun l => if l < s.2.val then g (o.val + l) else 1)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp_lanes.load_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step as ⟨k, hk⟩
      step as ⟨f, hf⟩
      have q := hz k.val (by omega)
      rw [← hf, hk] at q
      step with lp_set_lane r i f.v (by omega) as ⟨r1, hr1⟩
      step with usucc i n hi as ⟨j, hj⟩
      have e1 : l32 r1 i.val = g32 f.v := funext fun u => (hr1 _ u).trans (if_pos rfl)
      have e2 : ∀ l ≠ i.val, l32 r1 l = l32 r l := fun l d => funext fun u => (hr1 _ u).trans (if_neg d)
      refine ⟨by omega, ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, by omega⟩ <;> by_cases d : l = i.val
      · rw [d, e1]; exact lp_norm q.norm
      · rw [e2 l d]; exact h2.norm l hl
      · rw [d, e1]; exact q.rep2.lt
      · rw [e2 l d]; exact h2.lt l hl
      · rw [d, e1, if_pos (by omega)]; exact q.eq
      · rw [e2 l d, h2.eq l hl]; congr 1; exact if_congr (by omega) rfl rfl
    · have e : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h2
  · exact ⟨by simp, by simpa using hc.one⟩

theorem lp_snoc {v : List (fp.Fp L)} {g : ℕ → ZMod p} (hv : Fp.RepL p v g) {r : fp.Fp L}
    (hr : Fp.Rep p r (g v.length)) : Fp.RepL p (v ++ [r]) g := by
  intro i h
  by_cases d : i < v.length
  · rw [List.getElem_append_left d]; exact hv i d
  · obtain rfl : i = v.length := by simp at h; omega
    simpa using hr

theorem lp_store {P : Array U32 L} (hP : Norm P) (he : lv P = p) (ha : Rep8 p a x) (n : Usize) (hn : n.val ≤ 8)
    (out : alloc.vec.Vec (fp.Fp L)) {g : ℕ → ZMod p} (ho : Fp.RepL p out.val g)
    (hg : ∀ l < n.val, x l = g (out.val.length + l)) (hM : out.val.length + n.val ≤ Usize.max) :
    fp_lanes.store P a n out ⦃ r => r.val.length = out.val.length + n.val ∧ Fp.RepL p r.val g ⦄ := by
  unfold fp_lanes.store fp_lanes.store_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec (fp.Fp L) × Usize) => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ s.1.val.length = out.val.length + s.2.val ∧ Fp.RepL p s.1.val g)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp_lanes.store_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step with lp_lane a i (by omega) as ⟨v, hv⟩
      have ev : lv v = val29 (l32 a i.val) L.val := val29_congr hv
      have nv : Norm v := fun u hu => by rw [hv u hu]; exact ha.norm _ (by omega) u
      step with csub_mod hP he v nv (ev ▸ ha.lt _ (by omega)) as ⟨w, w1, w2, w3⟩
      step as ⟨r1, hr1⟩
      step with usucc i n hi as ⟨j, hj⟩
      refine ⟨by omega, by simp [hr1]; omega, ?_, by omega⟩
      rw [hr1]
      refine lp_snoc h3 ⟨w1, w2, ?_⟩
      rw [h2, ← hg _ hi, ← ha.eq _ (by omega), ← ev]; exact w3
    · have e : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨e ▸ h2, h3⟩
  · exact ⟨by simp, by simp, ho⟩

end

theorem pow_all_spec {f : fp.FpCtx L} (hf : FpCtx.WF f p) (hL : L.val ≤ 24) (x : Slice (fp.Fp L)) (e : Slice U64)
    {g : ℕ → ZMod p} (hx : Fp.RepL p x.val g) :
    fp_lanes.pow_all f x e ⦃ r => r.val.length = x.val.length ∧
      Fp.RepL p r.val fun i => g i ^ wordsVal e.val ⦄ := by
  unfold fp_lanes.pow_all
  have hm := hf.mont
  have hn := hm.ninv_lt
  have hM := x.property
  step with lp_splat f.p as ⟨P, hP⟩
  step with down32 f.ninv (by omega) as ⟨ni, hni⟩
  step with lp_splat f.one.v as ⟨O, hO⟩
  have eP : ∀ l < 8, l32 P l = g32 f.p := fun l hl => funext (hP l hl)
  have eO : ∀ l < 8, l32 O l = g32 f.one.v := fun l hl => funext (hO l hl)
  have eN : ∀ l < 8, ((Array.repeat 8#usize ni).val[l]!).val = f.ninv.val := fun l hl => by
    rw [← hni, Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate]
  have hc : Lanes.WF { p := P, ninv := Array.repeat 8#usize ni, one := O } p :=
    ⟨hm.ok, hL, fun l hl => by rw [eP l hl]; exact lp_norm hm.norm, fun l hl => by rw [eP l hl]; exact hm.eq,
      fun l hl => by rw [eN l hl]; exact hn, fun l hl => by rw [eN l hl, eP l hl]; exact hm.ninv_eq,
      fun l hl => by rw [eO l hl]; exact lp_norm hf.one.norm, fun l hl => by rw [eO l hl]; exact hf.one.rep2.lt,
      fun l hl => by rw [eO l hl]; exact hf.one.eq⟩
  unfold fp_lanes.pow_all_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec (fp.Fp L) × Usize) => x.val.length - s.2.val)
    (fun s => s.2.val ≤ x.val.length ∧ s.1.val.length = s.2.val ∧
      Fp.RepL p s.1.val fun i => g i ^ wordsVal e.val)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp_lanes.pow_all_loop.body
    dsimp only
    split
    · have hi : i.val < x.val.length := by scalar_tac
      step as ⟨left, hleft⟩
      have hleft' : left.val = x.val.length - i.val := by scalar_tac
      split
      · obtain ⟨n, k1, k2, k3, k4⟩ : ∃ n : Usize, (if left < 8#usize then Result.ok left else .ok 8#usize) = .ok n ∧
            n.val ≤ 8 ∧ n.val ≤ left.val ∧ 0 < n.val := by
          split
          · exact ⟨_, rfl, by scalar_tac⟩
          · exact ⟨_, rfl, by scalar_tac⟩
        rw [k1, bind_tc_ok]
        step with lp_load hc x i n hx k2 (by omega) as ⟨u, hu⟩
        step with lp_pow hc hu e as ⟨v, hv⟩
        step with lp_store hm.norm hm.eq hv n k2 r h3 (fun l hl => by simp [hl, h2]) (by omega) as ⟨r1, a1, a2⟩
        step as ⟨j, hj⟩
        exact ⟨by omega, by omega, a2, by omega⟩
      · step as ⟨u, hu⟩
        have q := hx i.val hi
        rw [← hu] at q
        step with pow_pub_spec hf q e as ⟨v, hv⟩
        step as ⟨r1, hr1⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, by simp [hr1]; omega, ?_, by omega⟩
        rw [hr1]
        exact lp_snoc h3 (h2 ▸ hv)
    · have e : i.val = x.val.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, h3⟩
  · exact ⟨by simp, by simp, fun i h => by simp at h⟩

end Sylvanite.Impl
