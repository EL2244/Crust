import Sylvanite.Proof.Impl.ZqVec
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

theorem prefix_mut_spec {α : Type} [Inhabited α] (s : Slice α) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := n } s
      ⦃ r back => r.length = n.val ∧ (∀ i < n.val, r.val[i]! = s.val[i]!) ∧
        ∀ s' : Slice α, s'.length = n.val → (back s').length = s.length ∧
          ∀ i, (back s').val[i]! = if i < n.val then s'.val[i]! else s.val[i]! ⦄ := by
  step as ⟨r, b, h1, h2, h3⟩
  refine ⟨h2, fun i hi => by rw [h1]; simp_lists, fun s' hs => ⟨by simp [Slice.length, h3], fun i => ?_⟩⟩
  rw [h3]
  split_ifs <;> simp_lists

theorem axpy_small_loop_spec (h : Zq.WF z q) (x : U64) (a : Slice U64) (lo mid : Slice U64) (n : Usize) (H : ℕ → U64)
    {k : ℕ} {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : n.val = a.length) (hq : q < 2 ^ 32) (hx : x.val < q)
    (l1 : lo.length = n.val) (l2 : mid.length = n.val)
    (hr : ∀ i < n.val, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, H i⟩ (2 * k) (f i)) :
    zq.axpy_small_loop x a n lo mid 0#usize ⦃ lo' mid' => lo'.length = n.val ∧ mid'.length = n.val ∧
      ∀ i < n.val, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, H i⟩ (2 * (k + 1)) (f i + x.val * vw q a.val i) ⦄ := by
  unfold zq.axpy_small_loop
  have := h.lt; have := u64_max
  apply loop.spec_decr_nat (fun (p : Slice U64 × Slice U64 × Usize) => n.val - p.2.2.val)
    (fun p => p.1.length = n.val ∧ p.2.1.length = n.val ∧ ∀ j < n.val,
      if j < p.2.2.val then Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, H j⟩ (2 * (k + 1)) (f j + x.val * vw q a.val j)
      else Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, H j⟩ (2 * k) (f j))
  · rintro ⟨s, t, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.axpy_small_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have r := h3 _ hi
      rw [if_neg (by omega)] at r
      step with idx_spec as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ ha _ (by scalar_tac)
      step with m32_spec as ⟨u0, hu0⟩
      step with m32_spec as ⟨v0, hv0⟩
      step with mul_spec' u0 v0 (2 ^ 32 - 1) (2 ^ 32 - 1) as ⟨p, hp, _⟩
      step with m32_spec as ⟨pl, hpl⟩
      have bd := r.small hq
      dsimp only at bd
      step with idx_spec as ⟨c, hc⟩
      rw [← hc] at bd
      step as ⟨lo1, hlo⟩
      step with upd_spec as ⟨s1, hs1⟩
      step with shr_spec 32 as ⟨ph, hph⟩
      step with idx_spec as ⟨d, hd⟩
      rw [← hd] at bd
      step as ⟨mid1, hmid⟩
      step with upd_spec as ⟨t1, ht1⟩
      have key := (r.step_small hq (u64_lt p) (lo := lo1) (mid := mid1) (by rw [hlo, hc, hpl])
        (by rw [hmid, hd, hph])).mono (show 2 * k + 1 ≤ 2 * (k + 1) by omega)
      rw [hp, show u0.val = u.val by omega, show v0.val = x.val by omega, Nat.cast_mul, hu, mul_comm (_ : ZMod q)] at key
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hs1, h1], by simp [Slice.length, ht1, h2], fun j hj => ?_, by omega⟩
      rw [hs1, ht1, get_set _ _ (by scalar_tac), get_set _ _ (by scalar_tac), hi1]
      by_cases e : j = i.val
      · subst e; simp only [if_true, Nat.lt_succ_self]; exact key
      · have := h3 j hj
        simp only [e, if_false, show j < i.val + 1 ↔ j < i.val by omega]; exact this
    · simp only [WP.spec_ok]
      refine ⟨h1, h2, fun j hj => ?_⟩
      have := h3 j hj
      rwa [if_pos (by scalar_tac)] at this
  · exact ⟨l1, l2, by simpa using hr⟩

theorem prod_small_loop_spec (h : Zq.WF z q) (a b : Slice U64) (lo mid : Slice U64) (n : Usize) (H : ℕ → U64)
    {k : ℕ} {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : n.val = a.length) (hq : q < 2 ^ 32) (lb : b.length = n.val) (hb : Bd q b.val)
    (l1 : lo.length = n.val) (l2 : mid.length = n.val)
    (hr : ∀ i < n.val, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, H i⟩ (2 * k) (f i)) :
    zq.prod_small_loop a n b lo mid 0#usize ⦃ lo' mid' => lo'.length = n.val ∧ mid'.length = n.val ∧
      ∀ i < n.val, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, H i⟩ (2 * (k + 1)) (f i + vw q a.val i * vw q b.val i) ⦄ := by
  unfold zq.prod_small_loop
  have := h.lt; have := u64_max
  apply loop.spec_decr_nat (fun (p : Slice U64 × Slice U64 × Usize) => n.val - p.2.2.val)
    (fun p => p.1.length = n.val ∧ p.2.1.length = n.val ∧ ∀ j < n.val,
      if j < p.2.2.val then Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, H j⟩ (2 * (k + 1)) (f j + vw q a.val j * vw q b.val j)
      else Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, H j⟩ (2 * k) (f j))
  · rintro ⟨s, t, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.prod_small_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have r := h3 _ hi
      rw [if_neg (by omega)] at r
      step with idx_spec as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ ha _ (by scalar_tac)
      step with m32_spec as ⟨u0, hu0⟩
      step with idx_spec as ⟨v, hv⟩
      have bv : v.val < q := hv ▸ hb _ (by scalar_tac)
      step with m32_spec as ⟨v0, hv0⟩
      step with mul_spec' u0 v0 (2 ^ 32 - 1) (2 ^ 32 - 1) as ⟨p, hp, _⟩
      step with m32_spec as ⟨pl, hpl⟩
      have bd := r.small hq
      dsimp only at bd
      step with idx_spec as ⟨c, hc⟩
      rw [← hc] at bd
      step as ⟨lo1, hlo⟩
      step with upd_spec as ⟨s1, hs1⟩
      step with shr_spec 32 as ⟨ph, hph⟩
      step with idx_spec as ⟨d, hd⟩
      rw [← hd] at bd
      step as ⟨mid1, hmid⟩
      step with upd_spec as ⟨t1, ht1⟩
      have key := (r.step_small hq (u64_lt p) (lo := lo1) (mid := mid1) (by rw [hlo, hc, hpl])
        (by rw [hmid, hd, hph])).mono (show 2 * k + 1 ≤ 2 * (k + 1) by omega)
      rw [hp, show u0.val = u.val by omega, show v0.val = v.val by omega, Nat.cast_mul, hu, hv] at key
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hs1, h1], by simp [Slice.length, ht1, h2], fun j hj => ?_, by omega⟩
      rw [hs1, ht1, get_set _ _ (by scalar_tac), get_set _ _ (by scalar_tac), hi1]
      by_cases e : j = i.val
      · subst e; simp only [if_true, Nat.lt_succ_self]; exact key
      · have := h3 j hj
        simp only [e, if_false, show j < i.val + 1 ↔ j < i.val by omega]; exact this
    · simp only [WP.spec_ok]
      refine ⟨h1, h2, fun j hj => ?_⟩
      have := h3 j hj
      rwa [if_pos (by scalar_tac)] at this
  · exact ⟨l1, l2, by simpa using hr⟩

theorem axpy_big_loop_spec (h : Zq.WF z q) (x y : U64) (a : Slice U64) (lo mid : Slice U64) (n : Usize) (H : ℕ → U64)
    {k : ℕ} {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : n.val = a.length) (hq : ¬ q < 2 ^ 32) (hx : x.val < q) (hy : y.val < q) (hy' : (y.val : ZMod q) = 2 ^ 24 * x.val)
    (l1 : lo.length = n.val) (l2 : mid.length = n.val)
    (hr : ∀ i < n.val, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, H i⟩ (2 * k) (f i)) :
    zq.axpy_big_loop x y a n lo mid 0#usize ⦃ lo' mid' => lo'.length = n.val ∧ mid'.length = n.val ∧
      ∀ i < n.val, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, H i⟩ (2 * (k + 1)) (f i + x.val * vw q a.val i) ⦄ := by
  unfold zq.axpy_big_loop
  have := h.lt; have := u64_max
  apply loop.spec_decr_nat (fun (p : Slice U64 × Slice U64 × Usize) => n.val - p.2.2.val)
    (fun p => p.1.length = n.val ∧ p.2.1.length = n.val ∧ ∀ j < n.val,
      if j < p.2.2.val then Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, H j⟩ (2 * (k + 1)) (f j + x.val * vw q a.val j)
      else Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, H j⟩ (2 * k) (f j))
  · rintro ⟨s, t, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.axpy_big_loop.body sylvanite_ct.wasm_barrier64
    simp only [bind_tc_ok]
    split
    · have hi : i.val < n.val := by scalar_tac
      have r := h3 _ hi
      rw [if_neg (by omega)] at r
      step with idx_spec as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ ha _ (by scalar_tac)
      step with m24_spec as ⟨a0, ha0⟩
      step with shr_spec 24 as ⟨a', ha'⟩
      step with m32_spec as ⟨a1, ha1⟩
      step with m24_spec as ⟨x0, hx0⟩
      step with mul_spec' a0 x0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p0, hp0, _⟩
      step with m24_spec as ⟨y0, hy0⟩
      step with mul_spec' a1 y0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p1, hp1, _⟩
      step as ⟨pl, hpl⟩
      have bd := r.big hq
      dsimp only at bd
      step with idx_spec as ⟨c, hc⟩
      rw [← hc] at bd
      step as ⟨lo1, hlo⟩
      step with upd_spec as ⟨s1, hs1⟩
      step with shr_spec 24 as ⟨x', hx'⟩
      step with m32_spec as ⟨x1, hx1⟩
      step with mul_spec' a0 x1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p2, hp2, _⟩
      step with shr_spec 24 as ⟨y', hy''⟩
      step with m32_spec as ⟨y1, hy1⟩
      step with mul_spec' a1 y1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p3, hp3, _⟩
      step as ⟨ph, hph⟩
      step with idx_spec as ⟨d, hd⟩
      rw [← hd] at bd
      step as ⟨mid1, hmid⟩
      step with upd_spec as ⟨t1, ht1⟩
      have key := r.step_big hq (lo := lo1) (mid := mid1) (hi := H i.val) (x := pl.val) (y := ph.val) (w := 0) 2
        (by omega) (by omega) (by omega) (by rw [hlo, hc]) (by rw [hmid, hd]) rfl
      have e : ((pl.val + ph.val * 2 ^ 24 + 0 * 2 ^ 48 : ℕ) : ZMod q) = x.val * vw q a.val i.val := by
        rw [show y.val = y0.val + y1.val * 2 ^ 24 by omega] at hy'
        rw [vw, ← hu, show u.val = a0.val + a1.val * 2 ^ 24 by omega, hpl, hph, hp0, hp1, hp2, hp3]
        have ex : (x.val : ZMod q) = (x0.val + x1.val * 2 ^ 24 : ℕ) := by congr 1; omega
        push_cast at hy' ex ⊢
        linear_combination a1.val * hy' - a0.val * ex
      rw [e] at key
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hs1, h1], by simp [Slice.length, ht1, h2], fun j hj => ?_, by omega⟩
      rw [hs1, ht1, get_set _ _ (by scalar_tac), get_set _ _ (by scalar_tac), hi1]
      by_cases e : j = i.val
      · subst e; simp only [if_true, Nat.lt_succ_self]; exact key
      · have := h3 j hj
        simp only [e, if_false, show j < i.val + 1 ↔ j < i.val by omega]; exact this
    · simp only [WP.spec_ok]
      refine ⟨h1, h2, fun j hj => ?_⟩
      have := h3 j hj
      rwa [if_pos (by scalar_tac)] at this
  · exact ⟨l1, l2, by simpa using hr⟩

theorem axpy_small_spec (h : Zq.WF z q) (x : U64) (a : Slice U64) (lo mid : Slice U64) (H : ℕ → U64) {len k : ℕ}
    {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : a.length ≤ len) (hq : q < 2 ^ 32) (hx : x.val < q)
    (l1 : lo.length = len) (l2 : mid.length = len)
    (hr : ∀ i < len, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, H i⟩ (2 * k) (f i)) :
    zq.axpy_small lo mid x a ⦃ lo' mid' => lo'.length = len ∧ mid'.length = len ∧
      ∀ i < len, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, H i⟩ (2 * (k + 1)) (f i + x.val * vw q a.val i) ⦄ := by
  unfold zq.axpy_small
  step with prefix_mut_spec as ⟨s, bs, s1, s2, s3⟩
  step with prefix_mut_spec as ⟨t, bt, t1, t2, t3⟩
  have := axpy_small_loop_spec h x a s t a.len H hk ha rfl hq hx s1 t1
    (f := f) (fun i hi => by rw [s2 i hi, t2 i hi]; exact hr i (by scalar_tac))
  step with this as ⟨s', t', u1, u2, u3⟩
  obtain ⟨s4, s5⟩ := s3 s' u1
  obtain ⟨t4, t5⟩ := t3 t' u2
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  rw [s5, t5]
  split_ifs with e
  · exact u3 i e
  · rw [vw_of_le (l := a.val) (by scalar_tac)]
    simpa using (hr i hi).mono (by omega)

theorem axpy_big_spec (h : Zq.WF z q) (x y : U64) (a : Slice U64) (lo mid : Slice U64) (H : ℕ → U64) {len k : ℕ}
    {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : a.length ≤ len) (hq : ¬ q < 2 ^ 32) (hx : x.val < q) (hy : y.val < q) (hy' : (y.val : ZMod q) = 2 ^ 24 * x.val)
    (l1 : lo.length = len) (l2 : mid.length = len)
    (hr : ∀ i < len, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, H i⟩ (2 * k) (f i)) :
    zq.axpy_big lo mid x y a ⦃ lo' mid' => lo'.length = len ∧ mid'.length = len ∧
      ∀ i < len, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, H i⟩ (2 * (k + 1)) (f i + x.val * vw q a.val i) ⦄ := by
  unfold zq.axpy_big
  step with prefix_mut_spec as ⟨s, bs, s1, s2, s3⟩
  step with prefix_mut_spec as ⟨t, bt, t1, t2, t3⟩
  have := axpy_big_loop_spec h x y a s t a.len H hk ha rfl hq hx hy hy' s1 t1
    (f := f) (fun i hi => by rw [s2 i hi, t2 i hi]; exact hr i (by scalar_tac))
  step with this as ⟨s', t', u1, u2, u3⟩
  obtain ⟨s4, s5⟩ := s3 s' u1
  obtain ⟨t4, t5⟩ := t3 t' u2
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  rw [s5, t5]
  split_ifs with e
  · exact u3 i e
  · rw [vw_of_le (l := a.val) (by scalar_tac)]
    simpa using (hr i hi).mono (by omega)

theorem prod_small_spec (h : Zq.WF z q) (a b : Slice U64) (lo mid : Slice U64) (H : ℕ → U64) {len k : ℕ}
    {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : a.length ≤ len) (hq : q < 2 ^ 32) (lb : a.length ≤ b.length) (hb : Bd q b.val)
    (l1 : lo.length = len) (l2 : mid.length = len)
    (hr : ∀ i < len, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, H i⟩ (2 * k) (f i)) :
    zq.prod_small lo mid a b ⦃ lo' mid' => lo'.length = len ∧ mid'.length = len ∧
      ∀ i < len, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, H i⟩ (2 * (k + 1)) (f i + vw q a.val i * vw q b.val i) ⦄ := by
  unfold zq.prod_small
  step with prefix_spec as ⟨c, lc, hc⟩
  step with prefix_mut_spec as ⟨s, bs, s1, s2, s3⟩
  step with prefix_mut_spec as ⟨t, bt, t1, t2, t3⟩
  have := prod_small_loop_spec h a c s t a.len H hk ha rfl hq lc (fun i hi => by rw [hc i (by scalar_tac)]; exact hb i (by scalar_tac)) s1 t1
    (f := f) (fun i hi => by rw [s2 i hi, t2 i hi]; exact hr i (by scalar_tac))
  step with this as ⟨s', t', u1, u2, u3⟩
  obtain ⟨s4, s5⟩ := s3 s' u1
  obtain ⟨t4, t5⟩ := t3 t' u2
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  rw [s5, t5]
  split_ifs with e
  · have := u3 i e
    unfold vw at *
    rwa [hc i e] at this
  · rw [vw_of_le (l := a.val) (by scalar_tac)]
    simpa using (hr i hi).mono (by omega)

theorem prod_big_loop_spec (h : Zq.WF z q) (a b lo mid hi : Slice U64) (n : Usize)
    {k : ℕ} {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : n.val = a.length)
    (hq : ¬ q < 2 ^ 32) (lb : b.length = n.val) (hb : Bd q b.val)
    (l1 : lo.length = n.val) (l2 : mid.length = n.val) (l3 : hi.length = n.val)
    (hr : ∀ i < n.val, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, hi.val[i]!⟩ (2 * k) (f i)) :
    zq.prod_big_loop a n b lo mid hi 0#usize ⦃ lo' mid' hi' => lo'.length = n.val ∧ mid'.length = n.val ∧
      hi'.length = n.val ∧ ∀ i < n.val, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, hi'.val[i]!⟩ (2 * (k + 1))
        (f i + vw q a.val i * vw q b.val i) ⦄ := by
  unfold zq.prod_big_loop
  have := h.lt; have := u64_max
  apply loop.spec_decr_nat (fun (p : Slice U64 × Slice U64 × Slice U64 × Usize) => n.val - p.2.2.2.val)
    (fun p => p.1.length = n.val ∧ p.2.1.length = n.val ∧ p.2.2.1.length = n.val ∧ ∀ j < n.val,
      if j < p.2.2.2.val then Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, p.2.2.1.val[j]!⟩ (2 * (k + 1))
        (f j + vw q a.val j * vw q b.val j)
      else Acc.Rep q ⟨p.1.val[j]!, p.2.1.val[j]!, p.2.2.1.val[j]!⟩ (2 * k) (f j))
  · rintro ⟨s, t, w, i⟩ ⟨h1, h2, h4, h3⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold zq.prod_big_loop.body sylvanite_ct.wasm_barrier64
    simp only [bind_tc_ok]
    split
    · have hi : i.val < n.val := by scalar_tac
      have r := h3 _ hi
      rw [if_neg (by omega)] at r
      step with idx_spec as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ ha _ (by scalar_tac)
      step with m24_spec as ⟨a0, ha0⟩
      step with shr_spec 24 as ⟨a', ha'⟩
      step with m32_spec as ⟨a1, ha1⟩
      step with idx_spec as ⟨v, hv⟩
      have bv : v.val < q := hv ▸ hb _ (by scalar_tac)
      step with m24_spec as ⟨b0, hb0⟩
      step with shr_spec 24 as ⟨b', hb'⟩
      step with m32_spec as ⟨b1, hb1⟩
      step with mul_spec' a0 b0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p0, hp0, _⟩
      have bd := r.big hq
      dsimp only at bd
      step with idx_spec as ⟨c, hc⟩
      rw [← hc] at bd
      step as ⟨lo1, hlo⟩
      step with upd_spec as ⟨s1, hs1⟩
      step with mul_spec' a0 b1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p1, hp1, _⟩
      step with mul_spec' a1 b0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p2, hp2, _⟩
      step as ⟨ph, hph⟩
      step with idx_spec as ⟨d, hd⟩
      rw [← hd] at bd
      step as ⟨mid1, hmid⟩
      step with upd_spec as ⟨t1, ht1⟩
      step with mul_spec' a1 b1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p3, hp3, _⟩
      step with idx_spec as ⟨g, hg⟩
      rw [← hg] at bd
      step as ⟨hi1, hhi⟩
      step with upd_spec as ⟨w1, hw1⟩
      have key := (r.step_big hq (lo := lo1) (mid := mid1) (hi := hi1) (x := p0.val) (y := ph.val)
        (w := p3.val) 2 (by omega) (by omega) (by omega) (by rw [hlo, hc]) (by rw [hmid, hd])
        (by rw [hhi, hg])).mono (show 2 * k + 2 ≤ 2 * (k + 1) by omega)
      have e : ((p0.val + ph.val * 2 ^ 24 + p3.val * 2 ^ 48 : ℕ) : ZMod q)
          = vw q a.val i.val * vw q b.val i.val := by
        rw [vw, vw, ← hu, ← hv, show u.val = a0.val + a1.val * 2 ^ 24 by omega,
          show v.val = b0.val + b1.val * 2 ^ 24 by omega, hph, hp0, hp1, hp2, hp3, ← Nat.cast_mul]
        congr 1; ring
      rw [e] at key
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hs1, h1], by simp [Slice.length, ht1, h2],
        by simp [Slice.length, hw1, h4], fun j hj => ?_, by omega⟩
      rw [hs1, ht1, hw1, get_set _ _ (by scalar_tac), get_set _ _ (by scalar_tac),
        get_set _ _ (by scalar_tac), hi1]
      by_cases e : j = i.val
      · subst e; simp only [if_true, Nat.lt_succ_self]; exact key
      · have := h3 j hj
        simp only [e, if_false, show j < i.val + 1 ↔ j < i.val by omega]; exact this
    · simp only [WP.spec_ok]
      refine ⟨h1, h2, h4, fun j hj => ?_⟩
      have := h3 j hj
      rwa [if_pos (by scalar_tac)] at this
  · exact ⟨l1, l2, l3, by simpa using hr⟩

theorem prod_big_spec (h : Zq.WF z q) (a b lo mid hi : Slice U64) {len k : ℕ}
    {f : ℕ → ZMod q} (hk : k < 2 ^ 15) (ha : Bd q a.val) (hn : a.length ≤ len) (hq : ¬ q < 2 ^ 32)
    (lb : a.length ≤ b.length) (hb : Bd q b.val)
    (l1 : lo.length = len) (l2 : mid.length = len) (l3 : hi.length = len)
    (hr : ∀ i < len, Acc.Rep q ⟨lo.val[i]!, mid.val[i]!, hi.val[i]!⟩ (2 * k) (f i)) :
    zq.prod_big lo mid hi a b ⦃ lo' mid' hi' => lo'.length = len ∧ mid'.length = len ∧ hi'.length = len ∧
      ∀ i < len, Acc.Rep q ⟨lo'.val[i]!, mid'.val[i]!, hi'.val[i]!⟩ (2 * (k + 1))
        (f i + vw q a.val i * vw q b.val i) ⦄ := by
  unfold zq.prod_big
  step with prefix_spec as ⟨c, lc, hc⟩
  step with prefix_mut_spec as ⟨s, bs, s1, s2, s3⟩
  step with prefix_mut_spec as ⟨t, bt, t1, t2, t3⟩
  step with prefix_mut_spec as ⟨w, bw, w1, w2, w3⟩
  have := prod_big_loop_spec h a c s t w a.len hk ha rfl hq lc
    (fun i hi => by rw [hc i (by scalar_tac)]; exact hb i (by scalar_tac)) s1 t1 w1
    (f := f) (fun i hi => by rw [s2 i hi, t2 i hi, w2 i hi]; exact hr i (by scalar_tac))
  step with this as ⟨s', t', w', u1, u2, u4, u3⟩
  obtain ⟨s4, s5⟩ := s3 s' u1
  obtain ⟨t4, t5⟩ := t3 t' u2
  obtain ⟨w4, w5⟩ := w3 w' u4
  refine ⟨by omega, by omega, by omega, fun i hi => ?_⟩
  rw [s5, t5, w5]
  split_ifs with e
  · have := u3 i e
    unfold vw at *
    rwa [hc i e] at this
  · rw [vw_of_le (l := a.val) (by scalar_tac)]
    simpa using (hr i hi).mono (by omega)

@[step]
theorem AccVec.new_spec (q : ℕ) (n : Usize) :
    zq.AccVec.new n ⦃ s => AccVec.Rep q s n.val 0 (fun _ => 0) ⦄ := by
  unfold zq.AccVec.new
  step with zeros_spec as ⟨v, h1, h2⟩
  refine ⟨h1, h1, h1, fun i _ => ?_⟩
  have := acc0_rep q
  unfold zq.ACC0 at this
  simpa only [h2] using this

/-- Adds `x a`. Entries past the end of `a` are unchanged, since `vw` is zero there. -/
@[step]
theorem AccVec.axpy_spec (h : Zq.WF z q) {s : zq.AccVec} {len k : ℕ} {f : ℕ → ZMod q}
    (hs : AccVec.Rep q s len k f) (hk : k < 2 ^ 15) (x : U64) (a : Slice U64) (hx : x.val < q)
    (ha : Bd q a.val) (hn : a.length ≤ len) :
    s.axpy z x a ⦃ r => AccVec.Rep q r len (k + 1) (fun i => f i + x.val * vw q a.val i) ⦄ := by
  unfold zq.AccVec.axpy
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have := h.lt
  split
  · rename_i hq
    have := axpy_small_spec h x a s.lo.slice s.mid.slice (fun i => s.hi.val[i]!) hk ha hn (h.small.1 hq) hx
      hs.lo hs.mid hs.val
    step with this as ⟨u, v, h1, h2, h3⟩
    exact ⟨h1, h2, hs.hi, h3⟩
  · rename_i hq
    step with mul_tw_spec h h.t24 as ⟨y, y1, y2⟩
    have := axpy_big_spec h x y a s.lo.slice s.mid.slice (fun i => s.hi.val[i]!) hk ha hn
      (fun e => hq (h.small.2 e)) hx y1 y2 hs.lo hs.mid hs.val
    step with this as ⟨u, v, h1, h2, h3⟩
    exact ⟨h1, h2, hs.hi, h3⟩

@[step]
theorem AccVec.mac_spec (h : Zq.WF z q) {s : zq.AccVec} {len k : ℕ} {f : ℕ → ZMod q}
    (hs : AccVec.Rep q s len k f) (hk : k < 2 ^ 15) (a b : Slice U64) (ha : Bd q a.val) (hb : Bd q b.val)
    (hn : a.length ≤ len) (lb : a.length ≤ b.length) :
    s.mac z a b ⦃ r => AccVec.Rep q r len (k + 1) (fun i => f i + vw q a.val i * vw q b.val i) ⦄ := by
  unfold zq.AccVec.mac
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  split
  · rename_i hq
    have := prod_small_spec h a b s.lo.slice s.mid.slice (fun i => s.hi.val[i]!) hk ha hn (h.small.1 hq)
      lb hb hs.lo hs.mid hs.val
    step with this as ⟨u, v, h1, h2, h3⟩
    exact ⟨h1, h2, hs.hi, h3⟩
  · rename_i hq
    have := prod_big_spec h a b s.lo.slice s.mid.slice s.hi.slice hk ha hn (fun e => hq (h.small.2 e))
      lb hb hs.lo hs.mid hs.hi hs.val
    step with this as ⟨u, v, w, h1, h2, h4, h3⟩
    exact ⟨h1, h2, h4, h3⟩

@[step]
theorem AccVec.finish_spec (h : Zq.WF z q) {s : zq.AccVec} {len k : ℕ} {f : ℕ → ZMod q}
    (hs : AccVec.Rep q s len k f) (hk : k ≤ 2 ^ 15) :
    s.finish z ⦃ r => r.length = len ∧ Bd q r.val ∧ ∀ i < len, vw q r.val i = f i ⦄ := by
  unfold zq.AccVec.finish
  have := h.gt; have l1 := hs.lo; have := hs.mid; have := hs.hi
  step as ⟨m, m1, m2⟩
  step as ⟨w, w1, w2⟩
  step with zeros_spec as ⟨r0, l0, h0⟩
  unfold zq.AccVec.finish_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => len - p.2.val)
    (fun p => p.1.length = len ∧ Bd q p.1.val ∧ ∀ j < p.2.val, vw q p.1.val j = f j)
  · rintro ⟨y, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.AccVec.finish_loop.body
    split
    · have hi : i.val < len := by scalar_tac
      step with vidx_spec as ⟨u, hu⟩
      step with idx_spec as ⟨v, hv⟩
      step with idx_spec as ⟨x, hx⟩
      have r := hs.val _ hi
      rw [← hu, show s.mid.val[i.val]! = v by rw [hv, m1]; simp_lists,
        show s.hi.val[i.val]! = x by rw [hx, w1]; simp_lists] at r
      step with fin_spec h r as ⟨t, ht, ht'⟩
      step with vmut_spec as ⟨_, back, hb⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [alloc.vec.Vec.length, hb, h1], hb t ▸ h2.set _ ht, fun j hj => ?_, by omega⟩
      rw [hb, vw_set _ _ _ (by scalar_tac), ht']
      split_ifs with e
      · rw [e]
      · exact h3 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, fun j hj => h3 j (by scalar_tac)⟩
  · exact ⟨by scalar_tac, fun j _ => by rw [h0]; simp; omega, by simp⟩

end Sylvanite.Impl
