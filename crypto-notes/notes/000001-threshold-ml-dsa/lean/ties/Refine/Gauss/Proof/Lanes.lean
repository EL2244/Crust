import Refine.Gauss.Proof.Find
import Refine.Gauss.Proof.Compare
import Refine.Gauss.Proof.Sum
import Refine.Gauss.Proof.Planes
import Refine.Gauss.Proof.Size
/-! # Four lanes, one part, and the whole draw -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

/-- One if lane g ties. -/
def tieOf (L : ℕ) (X : ℕ → Bool) (B : Blk) (g : ℕ) : ℕ := if tied L X B g then 1 else 0
theorem ties_sum (L a b : ℕ) (X : ℕ → Bool) (b1 b2 : Blk) :
    ((List.range (a + b)).filter fun g => tied L X (if g < a then b1 else b2) g).length =
      ∑ g ∈ range a, tieOf L X b1 g + ∑ g ∈ range b, tieOf L X b2 (a + g) := by
  have h : ∀ (p : ℕ → Bool) n, ((List.range n).filter p).length = ∑ g ∈ range n, if p g then 1 else 0 := by
    intro p n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]; cases e : p n <;> simp [e]
  rw [h, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun g hg => ?_) (sum_congr rfl fun g hg => ?_)
  · simp only [tieOf, if_pos (mem_range.1 hg)]
  · simp only [tieOf, if_neg (show ¬ a + g < a by omega)]

theorem idx_lt (L : ℕ) (X : ℕ → Bool) (g : ℕ) : index L X g < 256 := by rw [index, bitsNat_eq]; exact num_lt _ 8
theorem entry_parts {B : Blk} (h : Narrow B) {c : ℕ} (hc : c < 256) :
    ((entryOf B c % 2 ^ 96 : ℕ) : ℤ) = B.thr.getD c 0 ∧ entryOf B c / 2 ^ 96 % 256 = B.al.getD c 0 := by
  obtain ⟨h0, h1, h2⟩ := h.cells c hc
  unfold entryOf
  generalize B.thr.getD c 0 = t at *
  generalize B.al.getD c 0 = a at *
  omega
theorem col_single (x : Number) (j : ℕ) (s : Four) (hj : j < 24)
    (h : ∀ b, x.val[b]! = if b = j then s else (Array.repeat 24#usize sampler.ZERO).val[b]!) (z : Col) :
    col x z = if fb s z then 2 ^ j else 0 := by
  unfold col num
  rw [sum_eq_single_of_mem j (mem_range.2 (show j < (24#usize).val from hj)) fun b hb e => by
    show (if fb x.val[b]! z then 2 ^ b else 0) = 0
    rw [h, if_neg e, repeat_at _ _ _ (mem_range.1 hb), fb_zero]; rfl]
  show (if fb x.val[j]! z then 2 ^ j else 0) = _
  rw [h, if_pos rfl]
theorem set_at {T : Type} [Inhabited T] (l : List T) (i j : ℕ) (x : T) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases e : j = i
  · subst e; simp [h]
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem TiesIs.congr {t : sampler.Ties} {n m : ℕ → ℕ} (h : TiesIs t n) (e : ∀ i < 64, n i = m i) : TiesIs t m :=
  fun i hi => e i hi ▸ h i hi
theorem total {s : Bool} {j mag off : ℕ} {lad hf : ℤ} {y1 x1 c2 y2 y3 : ℕ} (hj : j ≤ 12) (hm : mag < 256)
    (hl : 0 ≤ lad ∧ lad ≤ 57330) (hh : 0 ≤ hf ∧ hf ≤ 28665) (ho : (off : ℤ) = 2 ^ 23 - hf)
    (e1 : y1 = if s then 2 ^ 24 - 2 ^ j * (mag + 1) else 2 ^ j * mag) (e2 : x1 = if s then 2 ^ j else 0)
    (e3 : (c2 : ℤ) = (x1 + lad) % 2 ^ 24) (e4 : y2 = (y1 + c2) % 2 ^ 24) (e5 : y3 = (y2 + off % 2 ^ 24) % 2 ^ 24) :
    (y3 : ℤ) - 2 ^ 23 = 2 ^ j * (mag : ℤ) * (1 - 2 * (if s then 1 else 0)) + lad - hf := by
  have p : 2 ^ j ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hj
  have q : 2 ^ j * mag ≤ 2 ^ 12 * 255 := Nat.mul_le_mul p (by omega)
  have r : (2 : ℤ) ^ j * mag = (2 ^ j * mag : ℕ) := by push_cast; rfl
  rw [Nat.mul_succ] at e1
  rw [r]
  generalize 2 ^ j * mag = M at *
  generalize 2 ^ j = P at *
  cases s <;> simp only [Bool.false_eq_true, if_true, if_false] at * <;> omega

theorem four_lanes_spec (work : sampler.Work) (w : width.Width) (L g p step : Usize)
    (out : Poly) (B : Blk) (n : ℕ → ℕ) (hw : WidthIs w B) (hL : L.val ≤ 60) (hg : g.val + 3 < L.val)
    (hp : p.val ≤ 8000) (hs : step.val ≤ 60) (hr : ∀ r < B.m.sum, p.val + step.val * r + 3 < 7616) (ht : TiesIs work.ties n) :
    sampler.four_lanes work w L g p step out ⦃ r => r.1.planes = work.planes ∧
      TiesIs r.1.ties (fun i => n i + ∑ l ∈ range 4, tieOf L.val (plane work.planes i) B (g.val + l)) ∧
      ∀ z : Col, (r.2.val[64 * z.1.val + z.2.val]!).val = lane L.val (plane work.planes z.2) B (g.val + z.1)
        fun r => plane work.planes z.2 (p.val + step.val * r + z.1) ⦄ := by
  have hj : w.levels.val ≤ 12 := hw.levels ▸ hw.fit.few
  let idx (z : Col) := index L.val (plane work.planes z.2) (g.val + z.1)
  have hi (z : Col) : idx z < 256 := idx_lt _ _ _
  unfold sampler.four_lanes
  refine spec_bind (find_spec _ L g _ hL hg) fun cells hc => ?_
  refine spec_bind (join_spec _ _ idx hi hc) fun sets hsets => ?_
  refine spec_bind (look_up_spec _ w _ B hw idx hi hsets) fun entry he => ?_
  refine spec_bind (compare_low_spec _ L g _ _ hL hg he) fun lo hl => ?_
  refine spec_bind (compare_high_spec _ L g _ _ _ hL hg he hl) ?_
  rintro ⟨below, tie⟩ hb
  dsimp only at hb ⊢
  step with at_spec as ⟨t0, e0⟩
  refine spec_bind (count_spec _ _ ht t0) fun c0 h0 => ?_
  step with at_spec as ⟨t1, e1⟩
  refine spec_bind (count_spec _ _ h0 t1) fun c1 h1 => ?_
  step with at_spec as ⟨t2, e2⟩
  refine spec_bind (count_spec _ _ h1 t2) fun c2 h2 => ?_
  step with at_spec as ⟨t3, e3⟩
  refine spec_bind (count_spec _ _ h2 t3) fun c3 h3 => ?_
  step as ⟨i8, h8⟩
  step as ⟨i4, h4⟩
  step as ⟨sign, hsign⟩
  refine spec_bind (magnitude_spec _ L g _ below sign _ _ _ hL hg hj he fun b hb z => by
    rw [repeat_at _ _ _ (show b < 24 by omega), fb_zero]) fun y1 hy1 => ?_
  refine spec_bind (put_spec _ _ _ (show _ < 24 by omega)) fun x1 hx1 => ?_
  refine spec_bind (climb_spec _ w p step x1 B hw hp hs hr) fun x2 hx2 => ?_
  refine spec_bind (add_spec _ _) fun y2 hy2 => ?_
  refine spec_bind (constant_spec _) fun a3 ha3 => ?_
  refine spec_bind (add_spec _ _) fun y3 hy3 => ?_
  refine spec_bind (write_spec _ _) fun o ho => ?_
  refine spec_bind (wipe_fours _) fun _ _ => spec_bind (wipe_fours _) fun _ _ => ?_
  rw [spec_ok]
  refine ⟨rfl, fun i hi' => ?_, fun z => ?_⟩
  · have k (l : ℕ) (h4 : l < 4) : (if (tie.val[l]!).val.testBit i then 1 else 0) = tieOf L.val (plane work.planes i) B (g.val + l) := by
      have := (hb (⟨l, h4⟩, ⟨i, hi'⟩)).2
      have e := (entry_parts hw.fit (hi (⟨l, h4⟩, ⟨i, hi'⟩))).1
      unfold fb at this; dsimp only [idx] at this e
      rw [this, tieOf, tied, ← e, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
      refine if_congr ?_ rfl rfl
      rw [decide_eq_true_eq, decide_eq_true_eq]; omega
    have := h3 i hi'
    dsimp only at this ⊢
    rw [e0, e1, e2, e3] at this
    simp only [sum_range_succ, sum_range_zero, Nat.zero_add, ← Nat.add_assoc]
    rw [← k 0 (by decide), ← k 1 (by decide), ← k 2 (by decide), ← k 3 (by decide)]
    exact this
  · obtain ⟨p1, p2⟩ := entry_parts hw.fit (hi z)
    have hm : magOf B (idx z) (high L.val (plane work.planes z.2) (g.val + z.1)) (low L.val (plane work.planes z.2) (g.val + z.1)) =
        if fb below z then idx z else entryOf B (idx z) / 2 ^ 96 % 256 := by
      rw [magOf, (hb z).1, p2, ← p1]
      exact if_congr (by rw [decide_eq_true_eq, Nat.cast_lt]) rfl rfl
    have hs' : fb sign z = plane work.planes z.2 (8 * L.val + (g.val + z.1)) := by
      rw [hsign, h4, h8]; congr 1; simp; omega
    rw [ho z, lane, ← hs', ← hw.levels]
    refine total hj ?_ (ladSum_bound hw.fit.few hw.fit.small _) (half_le hw.fit.few hw.fit.small) hw.offset
      (hy1 z _ hm) (col_single x1 _ sign (by omega) hx1 z) (hx2 z) (hy2 z) (by rw [hy3 z, ha3 z])
    rw [hm]; have := hi z; split_ifs <;> omega

theorem part_spec (work : sampler.Work) (w : width.Width) (L g p : Usize)
    (out : Slice Poly) (B : Blk) (n : ℕ → ℕ) (len : ℕ) (hw : WidthIs w B)
    (hl : out.val.length = len) (hL : L.val ≤ 60) (hg : g.val + 4 * len ≤ L.val) (hp : p.val ≤ 7616)
    (hr : p.val + 4 * len * B.m.sum ≤ 7616) (ht : TiesIs work.ties n) :
    sampler.part work w L g p out ⦃ r => r.1.planes = work.planes ∧ r.2.val.length = len ∧
      TiesIs r.1.ties (fun i => n i + ∑ l ∈ range (4 * len), tieOf L.val (plane work.planes i) B (g.val + l)) ∧
      ∀ k < len, ∀ z : Col, ((r.2.val[k]!).val[64 * z.1.val + z.2.val]!).val =
        lane L.val (plane work.planes z.2) B (g.val + (4 * k + z.1))
          fun r => plane work.planes z.2 (p.val + 4 * len * r + (4 * k + z.1)) ⦄ := by
  unfold sampler.part
  step as ⟨step, hstep⟩
  have hstep : step.val = 4 * len := by rw [hstep, ← hl]; simp
  unfold sampler.part_loop
  refine range_loop _ len (fun j (s : sampler.Work × Slice Poly) =>
    s.1.planes = work.planes ∧ s.2.val.length = len ∧
      TiesIs s.1.ties (fun i => n i + ∑ l ∈ range (4 * j), tieOf L.val (plane work.planes i) B (g.val + l)) ∧
      ∀ k < j, ∀ z : Col, ((s.2.val[k]!).val[64 * z.1.val + z.2.val]!).val =
        lane L.val (plane work.planes z.2) B (g.val + (4 * k + z.1))
          fun r => plane work.planes z.2 (p.val + 4 * len * r + (4 * k + z.1))) _ _ (work, out)
    (by simpa using hl) (by simp) ⟨rfl, hl, by simpa using ht, fun k hk => by simp at hk⟩ ?_ ?_
  · rintro j it it' ⟨wk, o⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [sampler.part_loop.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨q, back, hq, hback⟩
    refine spec_bind (four_lanes_spec wk w L i1 i3 step q B _ hw hL (by omega) (by omega) (by omega) (fun r hr' => ?_) h3) ?_
    · have : 4 * len * (r + 1) ≤ 4 * len * B.m.sum := Nat.mul_le_mul_left _ hr'
      rw [hstep]; rw [Nat.mul_succ] at this; omega
    rintro ⟨wk', q'⟩ ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3
    simp only [Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, k1.trans h1, by simp [hback, h2], k2.congr fun i hi => ?_, fun k hk z => ?_⟩
    · rw [h1, e1, e0, Nat.mul_succ, sum_range_add]
      simp only [Nat.add_assoc]
    · dsimp only
      rw [hback, Slice.set_val_eq, set_at _ _ _ _ (by omega)]
      by_cases c : k = j.val
      · subst c
        rw [if_pos rfl, k3 z, h1, e1, e0, e3, e2, hstep]
        congr 1
        · omega
        · funext r; congr 1; omega
      · rw [if_neg c]
        exact h4 k (by omega) z
  · rintro it ⟨wk, o⟩ e h
    simp only [sampler.part_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

theorem void_eq {t : sampler.Ties} {n : ℕ → ℕ} (h : TiesIs t n) :
    (t.four != 0#u64) = (List.range 64).any fun i => decide (4 ≤ n i) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, List.any_eq_true]
  constructor
  · intro h0
    by_contra c
    refine h0 (UScalar.eq_of_val_eq (Nat.zero_of_testBit_eq_false fun i => ?_))
    by_cases hi : i < 64
    · rw [(h i hi).2.2]; exact Bool.eq_false_iff.2 fun e => c ⟨i, List.mem_range.2 hi, e⟩
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le t.four.bv.isLt (Nat.pow_le_pow_right (by decide) (not_lt.1 hi)))
  · rintro ⟨i, hi, e⟩ h0
    rw [← (h i (List.mem_range.1 hi)).2.2, h0] at e
    exact absurd e (by simp)

theorem sample_core (w1 w2 : width.Width) (blocks : Slice Block) (one two : Slice Poly) (b1 b2 : Blk) (l k : ℕ)
    (h1 : WidthIs w1 b1) (h2 : WidthIs w2 b2) (hl : one.val.length = l) (hk : two.val.length = k) (h15 : l + k ≤ 15)
    (hb : blocks.val.length = 64 * ((l + k) / 2))
    (fit : 48 * (4 * (l + k)) + 177 + 4 * (l * b1.m.sum + k * b2.m.sum) ≤ 1088 * ((l + k) / 2)) :
    sampler.sample w1 w2 blocks one two ⦃ r => r.1 = fails l k (bit ((l + k) / 2) blocks.val) b1 b2 ∧
      r.2.1.val.length = l ∧ r.2.2.val.length = k ∧
      (∀ j < l, ∀ c < 256, coeff r.2.1.val j c = first l k (bit ((l + k) / 2) blocks.val) b1 j c) ∧
      ∀ j < k, ∀ c < 256, coeff r.2.2.val j c = second l k (bit ((l + k) / 2) blocks.val) b1 b2 j c ⦄ := by
  have m1 := h1.bits
  have f1 : 4 * l * b1.m.sum = 4 * (l * b1.m.sum) := Nat.mul_assoc ..
  have f2 : 4 * k * b2.m.sum = 4 * (k * b2.m.sum) := Nat.mul_assoc ..
  unfold sampler.sample
  step as ⟨i2, e2⟩
  have e2 : i2.val = l + k := by rw [e2, ← hl, ← hk]; simp
  step as ⟨L, eL⟩
  step as ⟨i3, e3⟩
  step as ⟨p, ep⟩
  step as ⟨per, eper⟩
  have eper : per.val = (l + k) / 2 := by omega
  refine spec_bind (lay_spec blocks per _ (by omega) (by omega) fun q => ?_) fun planes hX => ?_
  · by_cases hq : q < 7616
    · rw [repeat_at _ _ _ hq]; rfl
    · rw [getElem!_neg _ q (by rw [Array.property]; exact hq)]; rfl
  rw [eper] at hX
  rw [← hX]
  refine spec_bind (part_spec _ w1 L 0#usize p one b1 (fun _ => 0) l h1 hl (by omega) (by simp; omega)
    (by omega) (by omega) fun i _ => by simp) ?_
  rintro ⟨wk, s1⟩ ⟨a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3 a4 ⊢
  step as ⟨g, eg⟩
  have eg : g.val = 4 * l := by rw [eg, ← a2]; simp
  step as ⟨i8, e8⟩
  have e8 : i8.val = 4 * l := by rw [e8, ← a2]; simp
  have : i8.val * w1.bits.val = 4 * l * b1.m.sum := by rw [e8, m1]
  step as ⟨i9, e9⟩
  step as ⟨p2, ep2⟩
  refine spec_bind (part_spec wk w2 L g p2 two b2 _ k h2 hk (by omega) (by omega) (by omega) (by omega) a3) ?_
  rintro ⟨wk', s3⟩ ⟨-, c2, c3, c4⟩
  dsimp only at c2 c3 c4
  rw [a1] at c3 c4
  have eL' : L.val = 4 * (l + k) := by omega
  simp only [Std.uncurry_apply_pair, spec_ok]
  refine ⟨?_, a2, c2, fun j hj c hc => ?_, fun j hj c hc => ?_⟩
  · rw [void_eq c3, fails]
    refine congrArg _ (funext fun i => ?_)
    rw [show 4 * (l + k) = 4 * l + 4 * k by omega, ties_sum, eL', eg, show 4 * (l + k) = 4 * l + 4 * k by omega]
    simp
  · have := a4 j hj (⟨c / 64, by omega⟩, ⟨c % 64, by omega⟩)
    dsimp only at this
    rw [show 64 * (c / 64) + c % 64 = c by omega] at this
    rw [coeff, this, first, eL', ep, e3, eL']
    simp
  · have := c4 j hj (⟨c / 64, by omega⟩, ⟨c % 64, by omega⟩)
    dsimp only at this
    rw [show 64 * (c / 64) + c % 64 = c by omega] at this
    rw [coeff, this, second, eL', eg, ep2, ep, e3, eL', e9, e8, m1]
end Refine.Gauss
