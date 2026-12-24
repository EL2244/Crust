import Sylvanite.Proof.Impl.NizkList
import Sylvanite.Proof.Impl.ZqAcc
import Sylvanite.Proof.Impl.Pack
import Sylvanite.Gen.NizkVec
/-! The vector helpers of nizk_vec.rs over `ZMod q`. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
variable {q : ℕ} {z : zq.Zq}

@[step] theorem nvadd_spec (h : Zq.WF z q) (a b : Slice U64) {n f g} (ha : IsVec q n a.val f) (hb : IsVec q n b.val g) :
    nizk_vec.vadd z a b ⦃ r => IsVec q n r.val fun i => f i + g i ⦄ := by
  unfold nizk_vec.vadd
  step with to_vec_u64 as ⟨o, ho⟩
  step with deref_mut_spec as ⟨s, back, hs, hb'⟩
  have e : s.val = a.val := hs.trans ho
  have l : s.length = n := by simp [Slice.length, e, ha.len]
  step with vadd_spec h s b (by simp [Slice.length, e, ha.len, hb.len]) (e ▸ ha.bd) hb.bd as ⟨r, h1, h2, h3⟩
  rw [hb']
  exact ⟨h1.trans l, h2, fun i hi => by rw [h3 i (l ▸ hi), e, ha.val i hi, hb.val i hi]⟩

@[step] theorem nvsub_spec (h : Zq.WF z q) (a b : Slice U64) {n f g} (ha : IsVec q n a.val f) (hb : IsVec q n b.val g) :
    nizk_vec.vsub z a b ⦃ r => IsVec q n r.val fun i => f i - g i ⦄ := by
  unfold nizk_vec.vsub
  step with to_vec_u64 as ⟨o, ho⟩
  step with deref_mut_spec as ⟨s, back, hs, hb'⟩
  have e : s.val = a.val := hs.trans ho
  have l : s.length = n := by simp [Slice.length, e, ha.len]
  step with vsub_spec h s b (by simp [Slice.length, e, ha.len, hb.len]) (e ▸ ha.bd) hb.bd as ⟨r, h1, h2, h3⟩
  rw [hb']
  exact ⟨h1.trans l, h2, fun i hi => by rw [h3 i (l ▸ hi), e, ha.val i hi, hb.val i hi]⟩

@[step] theorem nvscale_spec (h : Zq.WF z q) (a : Slice U64) (x : U64) {n f} (ha : IsVec q n a.val f)
    (hx : x.val < 2 ^ 53) :
    nizk_vec.vscale z a x ⦃ r => IsVec q n r.val fun i => (x.val : ZMod q) * f i ⦄ := by
  unfold nizk_vec.vscale
  step with to_vec_u64 as ⟨o, ho⟩
  step with deref_mut_spec as ⟨s, back, hs, hb'⟩
  have e : s.val = a.val := hs.trans ho
  have l : s.length = n := by simp [Slice.length, e, ha.len]
  have hb : Bd (2 ^ 53) s.val := e ▸ ha.bd.mono (by have := h.lt48; omega)
  step with vscale_spec h s x hb hx as ⟨r, h1, h2, h3⟩
  rw [hb']
  exact ⟨h1.trans l, h2, fun i hi => by rw [h3 i (l ▸ hi), e, ha.val i hi]⟩

theorem AccVec.Rep.congr {s : zq.AccVec} {len k} {f g : ℕ → ZMod q} (h : AccVec.Rep q s len k f)
    (e : ∀ i < len, f i = g i) : AccVec.Rep q s len k g :=
  ⟨h.lo, h.mid, h.hi, fun i hi => e i hi ▸ h.val i hi⟩

/-- `axpy` with a row of the accumulator's length. -/
theorem axpy_isVec (h : Zq.WF z q) {s : zq.AccVec} {len k : ℕ} {f g : ℕ → ZMod q}
    (hs : AccVec.Rep q s len k f) (hk : k < 2 ^ 15) (x : U64) (a : Slice U64) (hx : x.val < q)
    (ha : IsVec q len a.val g) :
    s.axpy z x a ⦃ r => AccVec.Rep q r len (k + 1) fun i => f i + x.val * g i ⦄ :=
  WP.spec_mono (AccVec.axpy_spec h hs hk x a hx ha.bd ha.len.le) fun _ hr =>
    hr.congr fun i hi => by rw [ha.val i hi]

/-- `mac` with vectors of the accumulator's length. -/
theorem mac_isVec (h : Zq.WF z q) {s : zq.AccVec} {len k : ℕ} {f g g' : ℕ → ZMod q}
    (hs : AccVec.Rep q s len k f) (hk : k < 2 ^ 15) (a b : Slice U64) (ha : IsVec q len a.val g)
    (hb : IsVec q len b.val g') :
    s.mac z a b ⦃ r => AccVec.Rep q r len (k + 1) fun i => f i + g i * g' i ⦄ :=
  WP.spec_mono (AccVec.mac_spec h hs hk a b ha.bd hb.bd ha.len.le (ha.len.trans hb.len.symm).le) fun _ hr =>
    hr.congr fun i hi => by rw [ha.val i hi, hb.val i hi]

theorem finish_isVec (h : Zq.WF z q) {s : zq.AccVec} {len k : ℕ} {f : ℕ → ZMod q}
    (hs : AccVec.Rep q s len k f) (hk : k ≤ 2 ^ 15) : s.finish z ⦃ r => IsVec q len r.val f ⦄ :=
  WP.spec_mono (AccVec.finish_spec h hs hk) fun _ hr => ⟨hr.1, hr.2.1, hr.2.2⟩

theorem dot_isVec (h : Zq.WF z q) (a b : Slice U64) {n n' f g} (ha : IsVec q n a.val f) (hb : IsVec q n' b.val g)
    (hn : n ≤ n') (hl : n ≤ 2 ^ 15) :
    z.dot a b ⦃ r => r.val < q ∧ (r.val : ZMod q) = ∑ i ∈ range n, f i * g i ⦄ := by
  have l : a.length = n := ha.len
  refine WP.spec_mono (dot_spec h a b (by rw [l]; exact hn.trans hb.len.ge) (l ▸ hl) ha.bd hb.bd) fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, l]
  exact sum_congr rfl fun i hi => by
    rw [mem_range] at hi; rw [ha.val i hi, hb.val i (by omega)]

/-- The rows used are the first `n`; each has at least `len` entries. -/
@[step] theorem lincomb_spec (h : Zq.WF z q) (x : Slice U64) (rows : Slice VecU) (len : Usize) {n r c f M}
    (hx : IsVec q n x.val f) (hM : IsMat q r c rows.val M) (hn : n ≤ r) (hc : len.val ≤ c) (hb : n ≤ 2 ^ 15) :
    nizk_vec.lincomb z x rows len ⦃ o => IsVec q len.val o.val fun j => ∑ i ∈ range n, f i * M i j ⦄ := by
  unfold nizk_vec.lincomb
  step with AccVec.new_spec q as ⟨acc, ha⟩
  have l1 := hx.len
  have l2 := hM.len
  have key : nizk_vec.lincomb_loop z x rows len acc 0#usize
      ⦃ a => AccVec.Rep q a len.val n fun j => ∑ i ∈ range n, f i * M i j ⦄ := by
    unfold nizk_vec.lincomb_loop
    apply loop.spec_decr_nat (fun (p : zq.AccVec × Usize) => n - p.2.val)
      (fun p => p.2.val ≤ n ∧ AccVec.Rep q p.1 len.val p.2.val fun j => ∑ i ∈ range p.2.val, f i * M i j)
    · rintro ⟨a, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold nizk_vec.lincomb_loop.body
      dsimp only
      split
      · have hi : i.val < n := by scalar_tac
        step with idx_spec as ⟨u, hu⟩
        step with idx_spec as ⟨v, hv⟩
        have hr := hM.row i.val (by omega)
        rw [← hv] at hr
        step with vrange_spec v 0#usize len (by simp) (by rw [hr.len]; exact hc) as ⟨s, hs⟩
        have hs' : IsVec q len.val s.val (M i.val) := by
          have := hr.slice (lo := 0) hc
          simpa [hs] using this
        have hu' := hu ▸ hx.get hi
        step with axpy_isVec h h2 (by omega) u s hu'.1 hs' as ⟨a1, ha1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1]
        exact ha1.congr fun j _ => by rw [sum_range_succ, hu'.2]
      · simp only [WP.spec_ok]
        have : i.val = n := by scalar_tac
        exact this ▸ h2
    · exact ⟨by simp, by simpa using ha⟩
  step with key as ⟨a, ha'⟩
  exact finish_isVec h ha' hb

@[step] theorem dots_spec (h : Zq.WF z q) (rows : Slice VecU) (n : Usize) (pw : Slice U64) {r c c' M f}
    (hM : IsMat q r c rows.val M) (hp : IsVec q c' pw.val f) (hn : n.val ≤ r) (hc : c ≤ c') (hb : c ≤ 2 ^ 15) :
    nizk_vec.dots z rows n pw ⦃ o => IsVec q n.val o.val fun i => ∑ j ∈ range c, M i j * f j ⦄ := by
  unfold nizk_vec.dots nizk_vec.dots_loop
  have l2 := hM.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ IsVec q p.2.val p.1.val fun i => ∑ j ∈ range c, M i j * f j)
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_vec.dots_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have hr := hM.row i.val (by omega)
      rw [← hv, ← val_deref] at hr
      step with dot_isVec h _ pw hr hp hc hb as ⟨d, hd, hd'⟩
      have := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, by rw [ho1, hi1]; exact h2.push hd hd', by omega⟩
    · simp only [WP.spec_ok]
      exact h2.cast (by scalar_tac)
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

@[step] theorem cut_spec (v : Slice U64) (off n len : Usize) {N f} (hv : IsVec q N v.val f)
    (hl : off.val + n.val * len.val ≤ N) :
    nizk_vec.cut v off n len ⦃ o => IsMat q n.val len.val o.val fun i j => f (off.val + i * len.val + j) ⦄ := by
  unfold nizk_vec.cut nizk_vec.cut_loop
  have l := hv.len
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize × Usize) => n.val - p.2.2.val)
    (fun p => p.2.2.val ≤ n.val ∧ p.2.1.val = off.val + p.2.2.val * len.val ∧
      IsMat q p.2.2.val len.val p.1.val fun i j => f (off.val + i * len.val + j))
  · rintro ⟨o, s, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_vec.cut_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have hm : (i.val + 1) * len.val ≤ n.val * len.val := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      step as ⟨e, he⟩
      step with range_spec v s e (by omega) (by omega) as ⟨t, ht⟩
      step with to_vec_u64 as ⟨w, hw⟩
      have := h3.len
      step as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [he, hi1, h2]; ring, ?_, by omega⟩
      rw [ho1, hi1]
      refine h3.push ?_
      rw [hw, ht, ← h2]
      exact (hv.slice (lo := s.val) (hi := e.val) (by omega)).cast (by omega)
    · simp only [WP.spec_ok]
      exact h3.cast (by scalar_tac) rfl
  · exact ⟨by simp, by simp, by simpa using IsMat.nil _ _⟩

@[step] theorem concat_spec (rows : Slice VecU) {r c M} (hM : IsMat q r c rows.val M) (hl : r * c ≤ Usize.max) :
    nizk_vec.concat rows ⦃ o => IsVec q (r * c) o.val fun i => M (i / c) (i % c) ⦄ := by
  unfold nizk_vec.concat nizk_vec.concat_loop
  have l2 := hM.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ IsVec q (p.2.val * c) p.1.val fun i => M (i / c) (i % c))
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_vec.concat_loop.body
    dsimp only
    split
    · have hi : i.val < r := by scalar_tac
      have hm : (i.val + 1) * c ≤ r * c := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      step with idx_spec as ⟨v, hv⟩
      have hr := hM.row i.val hi
      rw [← hv] at hr
      step with extend_u64 o v.deref (by rw [val_deref, h2.len, hr.len]; omega) as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hi1, val_deref, Nat.add_mul, Nat.one_mul]
      refine h2.extend hr fun j hj => ?_
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rfl
    · simp only [WP.spec_ok]
      have : i.val = r := by scalar_tac
      exact this ▸ h2
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

@[step] theorem column_spec' (v : Slice VecU) (c : Usize) {r n M} (hM : IsMat q r n v.val M) (hc : c.val < n) :
    nizk_vec.column v c ⦃ o => IsVec q r o.val fun i => M i c.val ⦄ := by
  unfold nizk_vec.column nizk_vec.column_loop
  have l2 := hM.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ IsVec q p.2.val p.1.val fun i => M i c.val)
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_vec.column_loop.body
    dsimp only
    split
    · have hi : i.val < r := by scalar_tac
      step with idx_spec as ⟨w, hw⟩
      have hr := hM.row i.val hi
      rw [← hw] at hr
      step with vidx_spec w c (hc.trans_eq hr.len.symm) as ⟨x, hx⟩
      have hx' := hx ▸ hr.get hc
      have := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, by rw [ho1, hi1]; exact h2.push hx'.1 hx'.2, by omega⟩
    · simp only [WP.spec_ok]
      exact h2.cast (by scalar_tac)
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

@[step] theorem window_spec (v : Slice VecU) (lo hi : Usize) {r n M} (hM : IsMat q r n v.val M)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ n) :
    nizk_vec.window v lo hi ⦃ o => IsMat q r (hi.val - lo.val) o.val fun i j => M i (lo.val + j) ⦄ := by
  unfold nizk_vec.window nizk_vec.window_loop
  have l2 := hM.len
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ IsMat q p.2.val (hi.val - lo.val) p.1.val fun i j => M i (lo.val + j))
  · rintro ⟨o, i⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk_vec.window_loop.body
    dsimp only
    split
    · have hlt : i.val < r := by scalar_tac
      step with idx_spec as ⟨w, hw⟩
      have hr := hM.row i.val hlt
      rw [← hw] at hr
      step with vrange_spec w lo hi h1 (hr.len ▸ h2) as ⟨s, hs⟩
      step with to_vec_u64 as ⟨t, ht⟩
      have := h4.len
      step as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hi1]
      exact h4.push (by rw [ht, hs]; exact hr.slice h2)
    · simp only [WP.spec_ok]
      exact h4.cast (by scalar_tac) rfl
  · exact ⟨by simp, by simpa using IsMat.nil _ _⟩

@[step] theorem vsum_spec (h : Zq.WF z q) (v : Slice U64) {n f} (hv : IsVec q n v.val f) :
    nizk_vec.vsum z v ⦃ s => s.val < q ∧ (s.val : ZMod q) = ∑ i ∈ range n, f i ⦄ := by
  unfold nizk_vec.vsum nizk_vec.vsum_loop
  have l := hv.len
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => n - p.2.val)
    (fun p => p.2.val ≤ n ∧ p.1.val < q ∧ (p.1.val : ZMod q) = ∑ i ∈ range p.2.val, f i)
  · rintro ⟨s, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_vec.vsum_loop.body
    dsimp only
    split
    · have hi : i.val < n := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      have hx' := hx ▸ hv.get hi
      have bx := hx'.1
      step with add_spec h as ⟨t, ht, ht'⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, ht, by rw [hi1, sum_range_succ, ht', h3, hx'.2], by omega⟩
    · simp only [WP.spec_ok]
      have : i.val = n := by scalar_tac
      exact ⟨h2, this ▸ h3⟩
  · exact ⟨by simp, h.pos, by simp⟩

@[step] theorem placed_spec (h : Zq.WF z q) (v : Slice U64) (lo len : Usize) {n f} (hv : IsVec q n v.val f)
    (hl : lo.val + n ≤ len.val) :
    nizk_vec.placed v lo len ⦃ o => IsVec q len.val o.val
      fun i => if lo.val ≤ i ∧ i < lo.val + n then f (i - lo.val) else 0 ⦄ := by
  unfold nizk_vec.placed
  step with zeros_isVec h.pos as ⟨a, ha⟩
  step with extend_u64 a v (by rw [ha.len, hv.len]; scalar_tac) as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb]
  exact ((ha.append hv).resize h.pos hl).congr fun i _ => by split_ifs <;> first | rfl | omega

@[step] theorem reversed_spec (v : Slice U64) {n f} (hv : IsVec q n v.val f) :
    nizk_vec.reversed v ⦃ o => IsVec q n o.val fun i => f (n - 1 - i) ⦄ := by
  unfold nizk_vec.reversed nizk_vec.reversed_loop
  have l := hv.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => p.2.val)
    (fun p => p.2.val ≤ n ∧ IsVec q (n - p.2.val) p.1.val fun i => f (n - 1 - i))
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_vec.reversed_loop.body
    split
    · have hi : 0 < i.val := by scalar_tac
      step as ⟨j, hj⟩
      step with idx_spec as ⟨x, hx⟩
      have hx' := hx ▸ hv.get (i := j.val) (by omega)
      have := h2.len
      step as ⟨o1, ho1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1]
      exact (h2.push hx'.1 (by rw [hx'.2]; congr 1; omega)).cast (by omega)
    · simp only [WP.spec_ok]
      exact h2.cast (by scalar_tac)
  · refine ⟨by scalar_tac, ?_⟩
    exact (by simpa using IsVec.nil _ : IsVec q 0 _ _).cast (by scalar_tac)

@[step] theorem packed_spec (bits : U32) (v : Slice U64) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64)
    (hv : Bd (2 ^ bits.val) v.val) :
    nizk_vec.packed bits v ⦃ o => nats o.val = pack bits.val (nats v.val) ⦄ := by
  unfold nizk_vec.packed
  have hl : packedWords bits.val v.length ≤ v.length := by
    have := Nat.mul_le_mul_left v.length h2
    unfold packedWords; omega
  apply WP.spec_mono (Pack.pack_spec bits v _ h1 h2 hv (by simp only [alloc.vec.Vec.length, val_new]; scalar_tac))
  rintro o ⟨e, he, hp⟩
  simpa [he] using hp

theorem or_xor_zero (d a b x y : U64) (hx : x.val = (a ^^^ b).val) (hy : y.val = (d ||| x).val) :
    y.val = 0 ↔ d.val = 0 ∧ a.val = b.val := by
  simp [hy, hx]

@[step] theorem same_spec (a b : Slice U64) {n f g} (ha : IsVec q n a.val f) (hb : IsVec q n b.val g) :
    nizk_vec.same a b ⦃ r => r = true ↔ ∀ i < n, f i = g i ⦄ := by
  unfold nizk_vec.same
  have l1 := ha.len
  have l2 := hb.len
  have key : nizk_vec.same_loop a b 0#u64 0#usize ⦃ d => d.val = 0 ↔ ∀ i < n, f i = g i ⦄ := by
    unfold nizk_vec.same_loop
    apply loop.spec_decr_nat (fun (p : U64 × Usize) => n - p.2.val)
      (fun p => p.2.val ≤ n ∧ (p.1.val = 0 ↔ ∀ i < p.2.val, f i = g i))
    · rintro ⟨d, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold nizk_vec.same_loop.body
      dsimp only
      split
      · have hi : i.val < n := by scalar_tac
        step with idx_spec as ⟨x, hx⟩
        step with idx_spec as ⟨y, hy⟩
        have hx' := hx ▸ ha.get hi
        have hy' := hy ▸ hb.get hi
        step as ⟨u, hu, _⟩
        step as ⟨w, hw, _⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [or_xor_zero d x y u w hu hw, h2, hi1, Nat.forall_lt_succ_right, ← hx'.2, ← hy'.2,
          ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx'.1, Nat.mod_eq_of_lt hy'.1]
      · simp only [WP.spec_ok]
        have : i.val = n := by scalar_tac
        exact this ▸ h2
    · exact ⟨by simp, by simp⟩
  step with key as ⟨d, hd⟩
  rw [← hd, decide_eq_true_eq]
  exact ⟨fun e => by simp [e], fun e => UScalar.eq_of_val_eq (by simpa using e)⟩

end Sylvanite.Impl
