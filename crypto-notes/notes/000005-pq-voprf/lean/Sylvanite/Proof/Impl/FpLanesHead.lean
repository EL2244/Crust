import Sylvanite.Proof.Impl.FpLanesDefs
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

private theorem low_spec (x : U64) : fp_lanes.low x ⦃ r => r.val = x.val % 2 ^ 29 ⦄ := by
  unfold fp_lanes.low fp_lanes.M29
  simp only [lift, bind_tc_ok, WP.spec_ok]
  have e : (x &&& 536870911#u64).val = x.val % 2 ^ 29 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod x.val 29
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [e]; simp; omega), e]

private theorem mac_spec (B : ℕ) (t : U64) (x a : U32) (hx : x.val < 2 ^ 29) (ha : a.val ≤ B)
    (h : t.val + 2 ^ 29 * B < 2 ^ 64) :
    fp_lanes.mac t x a ⦃ r => r.val = t.val + x.val * a.val ∧ r.val ≤ t.val + 2 ^ 29 * B ⦄ := by
  unfold fp_lanes.mac
  step with up64 as ⟨i, hi⟩
  step with up64 as ⟨j, hj⟩
  step with mul_spec' i j (2 ^ 29) B (by omega) (by omega) (by omega) as ⟨k, hk, bk⟩
  apply WP.spec_mono (add64 t k (by omega))
  intro r hr
  exact ⟨by rw [hr, hk, hi, hj], by omega⟩

private theorem dot3_spec (t : U64) (x y z a b c : U32) (hx : x.val < 2 ^ 29) (hy : y.val < 2 ^ 29)
    (hz : z.val < 2 ^ 29) (ha : a.val < 2 ^ 30) (hb : b.val < 2 ^ 30) (hc : c.val < 2 ^ 30)
    (h : t.val + 6 * 2 ^ 58 < 2 ^ 64) :
    fp_lanes.dot3 t x y z a b c ⦃ r => r.val = t.val + x.val * a.val + y.val * b.val + z.val * c.val ∧
      r.val ≤ t.val + 6 * 2 ^ 58 ⦄ := by
  unfold fp_lanes.dot3
  step with mac_spec (2 ^ 30) t x a hx ha.le (by omega) as ⟨i, hi, bi⟩
  step with mac_spec (2 ^ 30) i y b hy hb.le (by omega) as ⟨j, hj, bj⟩
  apply WP.spec_mono (mac_spec (2 ^ 30) j z c hz hc.le (by omega))
  rintro r ⟨hr, br⟩
  exact ⟨by rw [hr, hj, hi], by omega⟩

private theorem clear_spec (p0 ninv : U32) (t : U64) (hp : p0.val < 2 ^ 29) (hn : ninv.val < 2 ^ 29)
    (he : (ninv.val * p0.val + 1) % 2 ^ 29 = 0) (h : t.val + 2 ^ 58 < 2 ^ 64) :
    fp_lanes.clear p0 ninv t ⦃ m c => m.val < 2 ^ 29 ∧ c.val < 2 ^ 35 ∧
      c.val * 2 ^ 29 = t.val + m.val * p0.val ⦄ := by
  unfold fp_lanes.clear
  step with low_spec as ⟨i, hi⟩
  step with mac_spec (2 ^ 29) 0#u64 i ninv (by omega) hn.le (by simp) as ⟨j, hj, bj⟩
  step with low_spec as ⟨m, hm⟩
  step with mac_spec (2 ^ 29) t m p0 (by omega) hp.le (by omega) as ⟨k, hk, bk⟩
  step with shr_spec 29 as ⟨c, hc⟩
  refine ⟨by omega, by omega, redc29 he (by rw [hm, hj, hi]; simp) (by rw [hc, hk])⟩

private theorem get29 (B : ℕ) (a : L32 L) (i l : Usize) (hi : i.val < L.val) (hl : l.val < 8)
    (h : ∀ l < 8, ∀ u, l32 a l u < B) :
    fp_lanes.get32 a i l ⦃ x => x.val = l32 a l.val i.val ∧ x.val < B ⦄ :=
  WP.spec_mono (get32_spec a i l hi hl) fun _ e => ⟨e, e ▸ h _ hl _⟩

theorem lanes_head_spec {c : fp_lanes.Lanes L} (hc : Lanes.WF c p) (K : ℕ) (t : L64 L) (a b : L32 L) (i : Usize)
    (q : L32 3#usize) (hi : i.val + 3 ≤ L.val) (ha : ∀ l < 8, ∀ u, l32 a l u < 2 ^ 29)
    (hb : ∀ l < 8, ∀ u, l32 b l u < 2 ^ 30) (ht : ∀ l < 8, ∀ u, l64 t l u ≤ K)
    (hK : K + 9 * 2 ^ 58 + 2 ^ 36 < 2 ^ 64) :
    fp_lanes.head c t a i b q ⦃ t' q' => ∀ l < 8, (∀ u, l32 q' l u < 2 ^ 29) ∧ ∃ c0 c1 c2, c2 < 2 ^ 35 ∧
      c0 * 2 ^ 29 = l64 t l 0 + l32 a l i.val * l32 b l 0 + l32 q' l 0 * l32 c.p l 0 ∧
      c1 * 2 ^ 29 = l64 t l 1 + c0 + l32 a l i.val * l32 b l 1 + l32 q' l 0 * l32 c.p l 1
        + l32 a l (i.val + 1) * l32 b l 0 + l32 q' l 1 * l32 c.p l 0 ∧
      c2 * 2 ^ 29 = l64 t l 2 + c1 + l32 a l i.val * l32 b l 2 + l32 q' l 0 * l32 c.p l 2
        + l32 a l (i.val + 1) * l32 b l 1 + l32 q' l 1 * l32 c.p l 1 + l32 a l (i.val + 2) * l32 b l 0
        + l32 q' l 2 * l32 c.p l 0 ∧
      ∀ u, l64 t' l u = l64 t l u + if u = 3 then c2 else 0 ⦄ := by
  unfold fp_lanes.head fp_lanes.head_loop
  have hlo := hc.ok.lo; have hhi := hc.hi
  apply loop.spec_decr_nat (fun (s : L64 L × L32 3#usize × Usize) => 8 - s.2.2.val)
    (fun s => s.2.2.val ≤ 8 ∧ (∀ l, s.2.2.val ≤ l → ∀ u, l64 s.1 l u = l64 t l u) ∧
      ∀ l < s.2.2.val, (∀ u, l32 s.2.1 l u < 2 ^ 29) ∧ ∃ c0 c1 c2, c2 < 2 ^ 35 ∧
      c0 * 2 ^ 29 = l64 t l 0 + l32 a l i.val * l32 b l 0 + l32 s.2.1 l 0 * l32 c.p l 0 ∧
      c1 * 2 ^ 29 = l64 t l 1 + c0 + l32 a l i.val * l32 b l 1 + l32 s.2.1 l 0 * l32 c.p l 1
        + l32 a l (i.val + 1) * l32 b l 0 + l32 s.2.1 l 1 * l32 c.p l 0 ∧
      c2 * 2 ^ 29 = l64 t l 2 + c1 + l32 a l i.val * l32 b l 2 + l32 s.2.1 l 0 * l32 c.p l 2
        + l32 a l (i.val + 1) * l32 b l 1 + l32 s.2.1 l 1 * l32 c.p l 1 + l32 a l (i.val + 2) * l32 b l 0
        + l32 s.2.1 l 2 * l32 c.p l 0 ∧
      ∀ u, l64 s.1 l u = l64 t l u + if u = 3 then c2 else 0)
  · rintro ⟨s, w, l⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp_lanes.head_loop.body
    split
    · have hl : l.val < 8 := by scalar_tac
      have hs := h2 l.val le_rfl
      have := ht l.val hl 0; have := ht l.val hl 1; have := ht l.val hl 2; have := ht l.val hl 3
      step with get29 _ a i l (by omega) hl ha as ⟨x, hx, bx⟩
      step as ⟨i1, hi1⟩
      step with get29 _ a i1 l (by omega) hl ha as ⟨y, hy, by'⟩
      step as ⟨i2, hi2⟩
      step with get29 _ a i2 l (by omega) hl ha as ⟨z, hz, bz⟩
      step with get29 _ b 0#usize l (by simp; omega) hl hb as ⟨b0, hb0, bb0⟩
      step with get29 _ b 1#usize l (by simp; omega) hl hb as ⟨b1, hb1, bb1⟩
      step with get29 _ b 2#usize l (by simp; omega) hl hb as ⟨b2, hb2, bb2⟩
      step with get29 _ c.p 0#usize l (by simp; omega) hl hc.norm as ⟨p0, hp0, bp0⟩
      step with get29 _ c.p 1#usize l (by simp; omega) hl hc.norm as ⟨p1, hp1, bp1⟩
      step with get29 _ c.p 2#usize l (by simp; omega) hl hc.norm as ⟨p2, hp2, bp2⟩
      step with idx32 c.ninv l hl as ⟨ni, hni⟩
      have bn : ni.val < 2 ^ 29 := hni ▸ hc.ninv_lt _ hl
      have en : (ni.val * p0.val + 1) % 2 ^ 29 = 0 := by rw [hni, hp0]; exact hc.ninv_eq _ hl
      step with get64_spec s 0#usize l (by simp; omega) hl as ⟨t0, ht0⟩
      step as ⟨t0', ht0'⟩
      subst ht0'
      rw [hs] at ht0
      replace ht0 : t0'.val = l64 t l.val 0 := ht0
      step with mac_spec (2 ^ 30) t0' x b0 bx bb0.le (by omega) as ⟨u0, hu0, bu0⟩
      step with clear_spec p0 ni u0 bp0 bn en (by omega) as ⟨m, c0, bm, bc0, e0⟩
      step with get64_spec s 1#usize l (by simp; omega) hl as ⟨t1, ht1⟩
      rw [hs] at ht1
      replace ht1 : t1.val = l64 t l.val 1 := ht1
      step with add64 t1 c0 (by omega) as ⟨v1, hv1⟩
      step with dot3_spec v1 x y m b1 b0 p1 bx by' bm bb1 bb0 (by omega) (by omega) as ⟨u1, hu1, bu1⟩
      step with clear_spec p0 ni u1 bp0 bn en (by omega) as ⟨n, c1, bn', bc1, e1⟩
      step with get64_spec s 2#usize l (by simp; omega) hl as ⟨t2, ht2⟩
      rw [hs] at ht2
      replace ht2 : t2.val = l64 t l.val 2 := ht2
      step with add64 t2 c1 (by omega) as ⟨v2, hv2⟩
      step with dot3_spec v2 x y z b2 b1 b0 bx by' bz bb2 bb1 bb0 (by omega) as ⟨u2, hu2, bu2⟩
      step with mac_spec (2 ^ 29) u2 m p2 bm bp2.le (by omega) as ⟨u3, hu3, bu3⟩
      step with mac_spec (2 ^ 29) u3 n p1 bn' bp1.le (by omega) as ⟨u4, hu4, bu4⟩
      step with clear_spec p0 ni u4 bp0 bn en (by omega) as ⟨o, c2, bo, bc2, e2⟩
      step with set32_spec w 0#usize l m (by simp) hl as ⟨q1, hq1⟩
      step with set32_spec q1 1#usize l n (by simp) hl as ⟨q2, hq2⟩
      step with set32_spec q2 2#usize l o (by simp) hl as ⟨q3, hq3⟩
      step with get64_spec s 3#usize l (by simp; omega) hl as ⟨t3, ht3⟩
      rw [hs] at ht3
      replace ht3 : t3.val = l64 t l.val 3 := ht3
      step with add64 t3 c2 (by omega) as ⟨v3, hv3⟩
      step with set64_spec s 3#usize l v3 (by simp; omega) hl as ⟨s', hs'⟩
      step as ⟨l1, hl1⟩
      have q0' : l32 q3 l.val 0 = m.val := by simp [hq3, hq2, hq1]
      have q1' : l32 q3 l.val 1 = n.val := by simp [hq3, hq2]
      have q2' : l32 q3 l.val 2 = o.val := by simp [hq3]
      refine ⟨by omega, fun k hk u => ?_, fun k hk => ?_, by omega⟩
      · rw [hs', if_neg (by omega)]; exact h2 k (by omega) u
      · by_cases e : k = l.val
        · subst e
          refine ⟨fun u => ?_, c0.val, c1.val, c2.val, bc2, ?_, ?_, ?_, fun u => ?_⟩
          · rcases u with _ | _ | _ | u
            exacts [q0' ▸ bm, q1' ▸ bn', q2' ▸ bo, by rw [l32_of_le _ _ (by simp)]; norm_num]
          · rw [q0', e0, hu0, ht0, hx, hb0, hp0]
          · rw [q0', q1', e1, hu1, hv1, ht1, hx, hy, hi1, hb0, hb1, hp0, hp1]
            ring
          · rw [q0', q1', q2', e2, hu4, hu3, hu2, hv2, ht2, hx, hy, hz, hi1, hi2, hb0, hb1, hb2, hp0, hp1, hp2]
            ring
          · rw [hs']
            by_cases d : u = 3
            · subst d; simp [hv3, ht3]
            · simp [d, hs]
        · have eq : ∀ u, l32 q3 k u = l32 w k u := fun u => by simp [hq3, hq2, hq1, e]
          have es : ∀ u, l64 s' k u = l64 s k u := fun u => by simp [hs', e]
          simp only [eq, es]
          exact h3 k (by omega)
    · have : l.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact fun k hk => h3 k (by omega)
  · exact ⟨by simp, fun _ _ _ => rfl, fun l hl => by simp at hl⟩

theorem lanes_tail_spec (P : L32 L) (t : L64 L) (a b : L32 L) (i : Usize) (q : L32 3#usize)
    (hi : i.val + 3 ≤ L.val) (hP : ∀ l < 8, ∀ u, l32 P l u < 2 ^ 29)
    (ha : ∀ l < 8, ∀ u, l32 a l u < 2 ^ 29) (hb : ∀ l < 8, ∀ u, l32 b l u < 2 ^ 30)
    (hq : ∀ l < 8, ∀ u, l32 q l u < 2 ^ 29) :
    fp_lanes.tail P t a i b q ⦃ r => ∀ l < 8, ∀ u, l64 r l u = if L.val ≤ u + 3 then
      col (fun _ => 0) (l32 b l) (l32 P l) (l32 a l i.val) (l32 a l (i.val + 1)) (l32 a l (i.val + 2))
        (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u ⦄ := by
  unfold fp_lanes.tail fp_lanes.tail_loop
  apply loop.spec_decr_nat (fun (s : L64 L × Usize) => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ (∀ l, s.2.val ≤ l → ∀ u, l64 s.1 l u = l64 t l u) ∧
      ∀ l < s.2.val, ∀ u, l64 s.1 l u = if L.val ≤ u + 3 then
      col (fun _ => 0) (l32 b l) (l32 P l) (l32 a l i.val) (l32 a l (i.val + 1)) (l32 a l (i.val + 2))
        (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u)
  · rintro ⟨s, l⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp_lanes.tail_loop.body
    split
    · have hl : l.val < 8 := by scalar_tac
      have hs := h2 l.val le_rfl
      step as ⟨i1, hi1⟩
      step with get29 _ a i1 l (by omega) hl ha as ⟨y, hy, by'⟩
      step as ⟨i2, hi2⟩
      step with get29 _ a i2 l (by omega) hl ha as ⟨z, hz, bz⟩
      step with get29 _ q 1#usize l (by simp) hl hq as ⟨n, hn, bn⟩
      step with get29 _ q 2#usize l (by simp) hl hq as ⟨o, ho, bo⟩
      step as ⟨j2, hj2⟩
      step with get29 _ b j2 l (by omega) hl hb as ⟨b0, hb0, bb0⟩
      step as ⟨j1, hj1⟩
      step with get29 _ b j1 l (by omega) hl hb as ⟨b1, hb1, bb1⟩
      step with get29 _ P j2 l (by omega) hl hP as ⟨p0, hp0, bp0⟩
      step with get29 _ P j1 l (by omega) hl hP as ⟨p1, hp1, bp1⟩
      step with mac_spec (2 ^ 30) 0#u64 y b1 by' bb1.le (by simp) as ⟨u0, hu0, bu0⟩
      step as ⟨u1, hu1⟩
      subst hu1
      replace bu0 : u1.val ≤ 2 ^ 59 := by simpa using bu0
      step with dot3_spec u1 z n o b0 p1 p0 bz bn bo bb0 (by omega) (by omega) (by omega) as ⟨v0, hv0, bv0⟩
      step with mac_spec (2 ^ 30) 0#u64 z b1 bz bb1.le (by simp) as ⟨u2, hu2, bu2⟩
      replace bu2 : u2.val ≤ 2 ^ 59 := by simpa using bu2
      step with mac_spec (2 ^ 29) u2 o p1 bo bp1.le (by omega) as ⟨v1, hv1, bv1⟩
      step as ⟨j3, hj3⟩
      step with set64_spec s j3 l v0 (by omega) hl as ⟨s1, hs1⟩
      step with set64_spec s1 j2 l v1 (by omega) hl as ⟨s2, hs2⟩
      step with set64_spec s2 j1 l 0#u64 (by omega) hl as ⟨s3, hs3⟩
      step as ⟨l1, hl1⟩
      refine ⟨by omega, fun k hk u => ?_, fun k hk u => ?_, by omega⟩
      · rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact h2 k (by omega) u
      · by_cases e : k = l.val
        · subst e
          by_cases c : L.val ≤ u + 3
          swap
          · rw [if_neg c, hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_neg (by omega), hs]
          rw [if_pos c]
          unfold col
          rw [l32_of_le b _ (i := u + 3) c, l32_of_le P _ (i := u + 3) c]
          by_cases c3 : u + 3 = L.val
          · rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_pos (by omega),
              show u + 2 = j1.val by omega, show u + 1 = j2.val by omega,
              hv0, hu0, hy, hz, hn, ho, hb0, hb1, hp0, hp1, hi1, hi2]
            ring
          rw [l32_of_le b _ (i := u + 2) (by omega), l32_of_le P _ (i := u + 2) (by omega)]
          by_cases c2 : u + 2 = L.val
          · rw [hs3, if_neg (by omega), hs2, if_pos (by omega), show u + 1 = j1.val by omega,
              hv1, hu2, hz, ho, hb1, hp1, hi2]
            ring
          rw [l32_of_le b _ (i := u + 1) (by omega), l32_of_le P _ (i := u + 1) (by omega)]
          by_cases c1 : u + 1 = L.val
          · rw [hs3, if_pos (by omega)]; simp
          · rw [l64_of_le _ _ (by omega)]; simp
        · rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact h3 k (by omega) u
    · have : l.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact fun k hk => h3 k (by omega)
  · exact ⟨by simp, fun _ _ _ => rfl, fun l hl => by simp at hl⟩

end Sylvanite.Impl
