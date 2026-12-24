import Refine.Pingo.Proof.Seeds.Take
/-! # The limbs of a batch -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem cut_even_run (s : seeds.Sums) (block : Std.Array Lanes 17#usize) {st} (h : Bits block.val st 17) (a : Usize)
    (ha : a.val + 8 ≤ s.limbs.length) : seeds.Sums.cut_even s block a ⦃ r => r.weighed = s.weighed ∧ r.plain = s.plain ∧
      r.limbs.length = s.limbs.length ∧ (∀ i < a.val, r.limbs.val[i]! = s.limbs.val[i]!) ∧
      ∀ l < 4, ∀ e < 8, limbs r.limbs.val l (a.val + e) = Masks.read 52 (st l) (136 * e) ⦄ := by
  unfold seeds.Sums.cut_even
  have ha' : a.val + 8 ≤ s.limbs.val.length := ha
  have hm := s.limbs.property
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨v, back, hv, hl, hb⟩
  have hl : v.length = 8 := by rw [hl]; simp [hi]
  step with even_spec block h 0#usize 32#usize 84#usize 0 (by norm_num) rfl rfl rfl as ⟨x0, h0⟩
  step as ⟨v0, e0⟩
  have l0 : v0.length = 8 := by rw [e0]; simpa using hl
  step with even_spec block h 136#usize 168#usize 220#usize 1 (by norm_num) rfl rfl rfl as ⟨x1, h1⟩
  step as ⟨v1, e1⟩
  have l1 : v1.length = 8 := by rw [e1]; simpa using l0
  step with even_spec block h 272#usize 304#usize 356#usize 2 (by norm_num) rfl rfl rfl as ⟨x2, h2⟩
  step as ⟨v2, e2⟩
  have l2 : v2.length = 8 := by rw [e2]; simpa using l1
  step with even_spec block h 408#usize 440#usize 492#usize 3 (by norm_num) rfl rfl rfl as ⟨x3, h3⟩
  step as ⟨v3, e3⟩
  have l3 : v3.length = 8 := by rw [e3]; simpa using l2
  step with even_spec block h 544#usize 576#usize 628#usize 4 (by norm_num) rfl rfl rfl as ⟨x4, h4⟩
  step as ⟨v4, e4⟩
  have l4 : v4.length = 8 := by rw [e4]; simpa using l3
  step with even_spec block h 680#usize 712#usize 764#usize 5 (by norm_num) rfl rfl rfl as ⟨x5, h5⟩
  step as ⟨v5, e5⟩
  have l5 : v5.length = 8 := by rw [e5]; simpa using l4
  step with even_spec block h 816#usize 848#usize 900#usize 6 (by norm_num) rfl rfl rfl as ⟨x6, h6⟩
  step as ⟨v6, e6⟩
  have l6 : v6.length = 8 := by rw [e6]; simpa using l5
  step with even_spec block h 952#usize 984#usize 1036#usize 7 (by norm_num) rfl rfl rfl as ⟨x7, h7⟩
  step as ⟨v7, e7⟩
  have e : v7.val = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    have hl : v.val.length = 8 := hl
    rw [e7, e6, e5, e4, e3, e2, e1, e0]
    simp only [Slice.set_val_eq]
    generalize v.val = z at hl
    match z, hl with
    | [_, _, _, _, _, _, _, _], _ => rfl
  have g : ∀ j, (back v7).val[j]! = if a.val ≤ j ∧ j < a.val + 8 then [x0, x1, x2, x3, x4, x5, x6, x7][j - a.val]! else s.limbs.val[j]! := by
    intro j
    rw [hb, e]
    rw [show (alloc.vec.Vec.setSlice! s.limbs a.val [x0, x1, x2, x3, x4, x5, x6, x7]).val = s.limbs.val.setSlice! a.val _ from
      Slice.setSlice!_val _ _ _]
    exact slice_get s.limbs.val [x0, x1, x2, x3, x4, x5, x6, x7] a.val j ha'
  refine ⟨by rw [hb]; simp, fun j hj => by rw [g, if_neg (by omega)], fun l hl k hk => ?_⟩
  rw [limbs, g, if_pos (by omega), Nat.add_sub_cancel_left]
  interval_cases k
  exacts [h0 l hl, h1 l hl, h2 l hl, h3 l hl, h4 l hl, h5 l hl, h6 l hl, h7 l hl]

theorem nats_get (m : List U8) (e : ℕ) (h : e < m.length) : (nats m)[e]! = m[e].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [nats]
theorem intAt_congr {L L' : ℕ → ℤ} {m : List ℕ} {e : ℕ} (he : e < m.length) (h : ∀ i < slot m (e + 1), L i = L' i) :
    intAt L m e = intAt L' m e := by
  have := slot_succ m e he
  unfold intAt
  split <;> rename_i c <;> simp only [c, if_true, if_false] at this
  · exact h _ (by omega)
  · rw [h _ (by omega), h _ (by omega)]
theorem wide_read (st : Masks.Stream) (o r : ℕ) : Masks.read (53 + r) st o =
    ((Masks.number st (o + 32) 53 : ℤ) + Masks.number st (o + (32 + (53 + r))) 53 + 1) + 2 ^ 53 *
      (2 ^ r * ((Masks.ones st o 32 : ℤ) - 17) + Masks.number st (o + 32 + 53) r + Masks.number st (o + (32 + (53 + r)) + 53) r + 0) := by
  rw [Masks.read, num_add, num_add, Nat.add_assoc o 32 (53 + r)]; push_cast; ring

/-- The limbs from a on hold the first k integer pieces. -/
def Ints (v v0 : List Lanes) (st : ℕ → Masks.Stream) (m : List ℕ) (a k : ℕ) : Prop := v.length = v0.length ∧ (∀ i < a, v[i]! = v0[i]!) ∧
  ∀ l < 4, ∀ e < k, intAt (fun i => limbs v l (a + i)) m e = Masks.read (m[e]! + 43) (st l) (place m e)

theorem Ints.step {v v0 st m a k} (h : Ints v v0 st m a k) (hk : k < m.length) {v' : List Lanes} (hl : v'.length = v.length)
    (hv : ∀ i < a + slot m k, v'[i]! = v[i]!)
    (hn : ∀ l < 4, intAt (fun i => limbs v' l (a + i)) m k = Masks.read (m[k]! + 43) (st l) (place m k)) : Ints v' v0 st m a (k + 1) := by
  refine ⟨hl.trans h.1, fun i hi => (hv i (by omega)).trans (h.2.1 i hi), fun l hl e he => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 he with c | rfl
  · rw [← h.2.2 l hl e c]
    refine intAt_congr (by omega) fun i hi => ?_
    have := slot_mono m (show e + 1 ≤ k by omega) hk.le
    simp only [limbs]; rw [hv _ (by omega)]
  · exact hn l hl

theorem narrow_limb {x : U64} {st : Masks.Stream} {o w : ℕ} (hw : w ≤ 58) (h : (x.val : ℤ) % 2 ^ 64 =
    (2 ^ w * ((Masks.ones st o 32 : ℤ) - 17) + (Masks.number st (o + 32) w : ℕ) + (Masks.number st (o + 32 + w) w : ℕ) + (1 : ℕ)) % 2 ^ 64) :
    sw x = Masks.read w st o := by
  rw [sw_limb hw (ones_le _ _ _) (num_lt _ _ _) (num_lt _ _ _) le_rfl h, Masks.read]; rfl
theorem wide_limbs {x y : U64} {st : Masks.Stream} {o r : ℕ} (hr : r ≤ 53) (hx : (x.val : ℤ) % 2 ^ 64 =
    (2 ^ 0 * 0 + (Masks.number st (o + 32) 53 : ℕ) + (Masks.number st (o + (32 + (53 + r))) 53 : ℕ) + (1 : ℕ)) % 2 ^ 64)
    (hy : (y.val : ℤ) % 2 ^ 64 = (2 ^ r * ((Masks.ones st o 32 : ℤ) - 17) + (Masks.number st (o + 32 + 53) r : ℕ) +
      (Masks.number st (o + (32 + (53 + r)) + 53) r : ℕ) + (0 : ℕ)) % 2 ^ 64) : sw x + 2 ^ 53 * sw y = Masks.read (53 + r) st o := by
  have n1 := num_lt st (o + 32) 53
  have n2 := num_lt st (o + (32 + (53 + r))) 53
  rw [sw_of hx (by rw [abs_lt]; constructor <;> omega),
    sw_limb (by omega) (ones_le _ _ _) (num_lt _ _ _) (num_lt _ _ _) (by norm_num) hy, wide_read]
  push_cast; ring
theorem zero_lanes (l : ℕ) (hl : l < 4) : ((((Array.repeat 4#usize 0#u64).val[l]!).val : ℕ) : ℤ) % 2 ^ 64 = 0 % 2 ^ 64 := by
  interval_cases l <;> rfl

theorem cut_ints (hw : Words64) (w : Slice Lanes) {st c} (h : Bits w.val st c) (hc : c < w.length) (m : Slice U8) (a : Usize)
    (hm : ∀ k ∈ m.val, k.val ≤ 63) (hl : m.length < 2 ^ 16) (hs : place (nats m.val) m.length ≤ 64 * c) (v : Slice Lanes)
    (ha : a.val + slot (nats m.val) m.length ≤ v.length) : seeds.Sums.cut_loop0 ⟨0#usize, m.len⟩ w m a v 0#usize ⦃ a' v' b =>
      a'.val = a.val + slot (nats m.val) m.length ∧ b.val = place (nats m.val) m.length ∧ Ints v'.val v.val st (nats m.val) a.val m.length ⦄ := by
  unfold seeds.Sums.cut_loop0
  have mx := hw.max
  have hv := v.property
  have ln : (nats m.val).length = m.length := by simp
  have lm : m.length = m.val.length := rfl
  refine index_loop _ (fun k (x : Usize × Slice Lanes × Usize) => x.1.val = a.val + slot (nats m.val) k ∧ x.2.2.val = place (nats m.val) k ∧
    Ints x.2.1.val v.val st (nats m.val) a.val k) _ _ _ _ (by simp) ⟨by simp [slot], by simp [place], rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro e it it' ⟨p, y, bit⟩ he en ⟨hp, hb, hy⟩
    have he : e.val < m.val.length := by simpa using he
    dsimp only at hp hb hy
    simp only [seeds.Sums.cut_loop0.body, en, bind_tc_ok]
    have sb := step_bits
    step as ⟨i, hi⟩
    have vi : (nats m.val)[e.val]! = i.val := by rw [nats_get _ _ he, hi]
    have bi : i.val ≤ 63 := hi ▸ hm _ (List.getElem_mem he)
    step as ⟨i1, hi1⟩
    have v1 : i1.val = i.val := by rw [hi1]; simp
    step as ⟨k, hk⟩
    have q1 := place_succ (nats m.val) e.val (by omega)
    have q2 := place_mono (nats m.val) (show e.val + 1 ≤ m.length from he) ln.ge
    have q3 := place_le (nats m.val) (by simpa [nats] using hm) m.length ln.ge
    have q4 := slot_succ (nats m.val) e.val (by omega)
    have q5 := slot_mono (nats m.val) (show e.val + 1 ≤ m.length from he) ln.ge
    rw [vi] at q1 q4
    have c32 : seeds.COUNTED.val = 32 := by simp [seeds.COUNTED]
    have c53 : seeds.CUT.val = 53 := by simp [seeds.CUT]
    have c58 : seeds.NARROW.val = 58 := by simp [seeds.NARROW]
    have yl : y.val.length = v.val.length := hy.1
    have ha : a.val + slot (nats m.val) m.length ≤ v.val.length := ha
    step with take_run w h bit seeds.COUNTED (by omega) (by omega) (by omega) hc as ⟨x, hx⟩
    rw [c32] at hx
    step with counted_spec x (st := st) (o := bit.val) hx as ⟨s, hs'⟩
    step as ⟨i2, hi2⟩
    have v2 : i2.val = 32 := by rw [hi2]; simp [c32]
    step as ⟨one, h1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have v4 : i4.val = i3.val := by rw [hi4]; simp
    step as ⟨two, h2⟩
    refine spec_bind (Pₘ := fun z => z.1.val = a.val + slot (nats m.val) (e.val + 1) ∧ Ints z.2.val v.val st (nats m.val) a.val (e.val + 1)) ?_ ?_
    · split
      · rename_i d
        have d : k.val ≤ seeds.NARROW.val := d
        rw [if_pos (by omega)] at q4
        step with take_run w h one k (by omega) (by omega) (by omega) hc as ⟨x1, g1⟩
        step with take_run w h two k (by omega) (by omega) (by omega) hc as ⟨x2, g2⟩
        step with limb_spec s x1 x2 k 1#u64 (by omega) hs' as ⟨x3, g3⟩
        step as ⟨y1, e1⟩
        step as ⟨p1, hp1⟩
        refine ⟨show p1.val = _ by omega, hy.step (by omega) (by simp [e1]) (fun j hj => ?_) fun l hl => ?_⟩
        · rw [e1, Slice.set_val_eq, set_get _ _ _ _ (by omega), if_neg (by omega)]
        · have := g3 l hl
          rw [g1 l hl, g2 l hl, show one.val = bit.val + 32 by omega, show two.val = bit.val + 32 + k.val by omega] at this
          rw [intAt, vi, if_pos (by omega), limbs, e1, Slice.set_val_eq, set_get _ _ _ _ (by omega), if_pos hp.symm, ← hb,
            show i.val + 43 = k.val by omega]
          exact narrow_limb (by omega) this
      · rename_i d
        have d : ¬ k.val ≤ seeds.NARROW.val := d
        rw [if_neg (by omega)] at q4
        step as ⟨cut, hcut⟩
        have vc : cut.val = 53 := by rw [hcut]; simp [c53]
        step as ⟨r, hr⟩
        step with take_run w h one seeds.CUT (by omega) (by omega) (by omega) hc as ⟨x1, g1⟩
        step with take_run w h two seeds.CUT (by omega) (by omega) (by omega) hc as ⟨x2, g2⟩
        step with limb_spec (Array.repeat 4#usize 0#u64) x1 x2 0#u32 1#u64 (by simp) (v := fun _ => 0) zero_lanes as ⟨x3, g3⟩
        step as ⟨y1, e1⟩
        step as ⟨i5, hi5⟩
        step with take_run w h i5 r (by omega) (by omega) (by omega) hc as ⟨x4, g4⟩
        step as ⟨i6, hi6⟩
        step with take_run w h i6 r (by omega) (by omega) (by omega) hc as ⟨x5, g5⟩
        step with limb_spec s x4 x5 r 0#u64 (by omega) hs' as ⟨x6, g6⟩
        step as ⟨i7, hi7⟩
        have l1 : y1.val.length = y.val.length := by simp [e1]
        step as ⟨y2, e2⟩
        step as ⟨p1, hp1⟩
        have get (j : ℕ) : y2.val[j]! = if j = p.val + 1 then x6 else if j = p.val then x3 else y.val[j]! := by
          rw [e2, Slice.set_val_eq, set_get _ _ _ _ (by omega), e1, Slice.set_val_eq, set_get _ _ _ _ (by omega), hi7]
        refine ⟨show p1.val = _ by omega, hy.step (by omega) (by simp [e1, e2]) (fun j hj => ?_) fun l hl => ?_⟩
        · rw [get, if_neg (by omega), if_neg (by omega)]
        · have t3 := g3 l hl
          have t6 := g6 l hl
          rw [g1 l hl, g2 l hl, c53, show one.val = bit.val + 32 by omega, show two.val = bit.val + (32 + (53 + r.val)) by omega] at t3
          rw [g4 l hl, g5 l hl, show i5.val = bit.val + 32 + 53 by omega, show i6.val = bit.val + (32 + (53 + r.val)) + 53 by omega] at t6
          rw [intAt, vi, if_neg (by omega), limbs, limbs, get, get, if_neg (by omega), if_pos hp.symm, if_pos (by omega), ← hb,
            show i.val + 43 = 53 + r.val by omega]
          exact wide_limbs (by omega) t3 t6
    · rintro ⟨p1, y1⟩ ⟨g1, g2⟩
      dsimp only at g1 g2 ⊢
      step as ⟨i5, hi5⟩
      have v5 : i5.val = k.val := by rw [hi5]; simp
      step as ⟨b1, hb1⟩
      exact ⟨_, rfl, g1, by dsimp only; omega, g2⟩
  · rintro it it' ⟨p, y, bit⟩ en hI
    simpa [seeds.Sums.cut_loop0.body, en] using hI

end Sd
end Refine.Pingo
