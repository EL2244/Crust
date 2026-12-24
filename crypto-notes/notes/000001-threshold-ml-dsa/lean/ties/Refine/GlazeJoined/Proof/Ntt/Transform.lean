import Refine.GlazeJoined.Proof.Ntt.Fn
import Refine.GlazeJoined.Proof.Ntt.Reverse
/-! # The transform and its inverse -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open glaze_proof.poly

theorem size_big : 2 ^ 15 < Usize.size := by
  rw [Usize.size, Usize.numBits, UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp [*]
theorem shr_one (x : Usize) : x >>> 1#i32 ⦃ (y : Usize) => y.val = x.val / 2 ⦄ := by
  step as ⟨y, hy⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  rw [hy, Nat.shiftRight_eq_div_pow]
theorem next_reversed_spec (j n : Usize) (k : ℕ) (hn : n.val = 2 ^ k) (hj : j.val < 2 ^ k) :
    next_reversed j n ⦃ r => r.val = bumped k j.val ⦄ := by
  unfold next_reversed next_reversed_loop
  step with shr_one n as ⟨bit, hb⟩
  refine spec_bind (Pₘ := fun x : Usize × Usize => x.1.val ||| x.2.val = bumped k j.val) ?_ ?_
  · apply loop.spec_decr_nat (fun x => x.2.val)
      (fun x => ∃ m, x.2.val = 2 ^ m / 2 ∧ x.1.val < 2 ^ m ∧ bumped m x.1.val = bumped k j.val)
    · rintro ⟨a, b⟩ ⟨m, h1, h2, h3⟩
      dsimp only at *
      unfold next_reversed_loop.body
      step as ⟨i, hi⟩
      have vi : i.val = a.val &&& b.val := by rw [hi]; simp
      cases m with
      | zero =>
        have z : b.val = 0 := by simpa using h1
        rw [if_neg (by simp [UScalar.eq_equiv, vi, z])]
        exact (spec_ok _).2 (by simpa [z, bumped] using h3)
      | succ m =>
        have e : b.val = 2 ^ m := by rw [h1, pow_succ]; omega
        rw [bumped] at h3
        split
        · rename_i c
          have c : 2 ^ m ≤ a.val := (and_top h2).1 (by rw [← e, ← vi]; simpa [UScalar.eq_equiv] using c)
          step as ⟨a1, ha⟩
          step with shr_one b as ⟨b1, hb1⟩
          have va : a1.val = a.val - 2 ^ m := by rw [ha, ← xor_top h2 c, ← e]; simp
          have : 0 < 2 ^ m := by positivity
          rw [if_pos c] at h3
          exact ⟨⟨m, by rw [hb1, e], by rw [va]; rw [pow_succ] at h2; omega, by rw [va, h3]⟩, by omega⟩
        · rename_i c
          have c : ¬ 2 ^ m ≤ a.val := fun q => c (by simpa [UScalar.eq_equiv, vi, e] using (and_top h2).2 q)
          rw [if_neg c] at h3
          exact (spec_ok _).2 (show a.val ||| b.val = _ by rw [e, or_top (by omega), h3])
    · exact ⟨k, by rw [hb, hn], hj, rfl⟩
  · rintro ⟨a, b⟩ h
    exact (spec_ok _).2 (by simpa using h)
theorem permute_spec (a : Slice Fp) (g : ℕ → F) (k : ℕ) (n : Usize) (hn : n.val = 2 ^ k) (ha : Fn a.val (2 ^ k) g) :
    ntt_loop0 ⟨1#usize, n⟩ a n 0#usize ⦃ r => Fn r.val (2 ^ k) fun p => g (rev k p) ⦄ := by
  unfold ntt_loop0
  have p : 0 < 2 ^ k := by positivity
  refine index_loop _ (fun i (x : Slice Fp × Usize) => 1 ≤ i ∧ x.2.val = rev k (i - 1) ∧
    Fn x.1.val (2 ^ k) fun p => if p < i ∨ rev k p < i then g (rev k p) else g p) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by simp [rev_zero], ha.congr fun q hq => ?_⟩ ?_ ?_
  · split
    · rename_i c
      have : q = 0 := by
        rcases c with c | c
        · simpa using c
        · rw [← rev_rev k q hq, show rev k q = 0 by simpa using c, rev_zero]
      rw [this, rev_zero]
    · rfl
  · rintro i it it' ⟨x, j⟩ hi e ⟨h0, h1, h2⟩
    dsimp only at h1 h2
    have l := h2.length
    simp only [ntt_loop0.body, e, bind_tc_ok]
    step with next_reversed_spec j n k hn (h1 ▸ rev_lt _ _) as ⟨j1, hj⟩
    rw [h1, bumped_rev _ _ (by omega), show i.val - 1 + 1 = i.val by omega] at hj
    have lt := rev_lt k i.val
    have inv := rev_rev k i.val (by omega)
    split
    · rename_i c
      have c : i.val < rev k i.val := by rw [← hj]; scalar_tac
      refine spec_bind (core.slice.Slice.swap_spec x i j1 (show _ < x.val.length by omega) (show _ < x.val.length by omega)) ?_
      rintro y ⟨y1, y2, y3, y4⟩
      refine (spec_ok _).2 ⟨(y, j1), rfl, by omega, by simpa using hj, Fn.of (y1.trans l) fun q hq => ?_⟩
      have hq' : q < x.val.length := (show y.val.length = x.val.length from y1) ▸ hq
      dsimp only at hq ⊢
      have rq := rev_rev k q (by omega)
      rw [← getElem!_pos y.val q hq]
      by_cases q1 : q = i.val
      · subst q1
        have := h2.get (i := j1.val) (by omega)
        rw [y2, getElem!_pos x.val j1.val (by omega), if_pos (by omega), ← hj]
        rwa [if_neg (by rw [hj, inv]; omega)] at this
      · by_cases q2 : q = j1.val
        · have := h2.get (i := i.val) (by omega)
          rw [q2, y3, getElem!_pos x.val i.val (by omega), if_pos (by rw [hj, inv]; omega), hj, inv]
          rwa [if_neg (by omega)] at this
        · have := h2.get hq'
          rw [y4 q q1 q2, getElem!_pos x.val q hq']
          have : rev k q ≠ i.val := fun z => q2 (by rw [hj, ← z, rq])
          rwa [if_congr (show q < i.val + 1 ∨ rev k q < i.val + 1 ↔ q < i.val ∨ rev k q < i.val by omega) rfl rfl]
    · rename_i c
      have c : rev k i.val ≤ i.val := by rw [← hj]; scalar_tac
      refine (spec_ok _).2 ⟨(x, j1), rfl, by omega, by simpa using hj, h2.congr fun q hq => ?_⟩
      have rq := rev_rev k q hq
      by_cases q1 : q < i.val ∨ rev k q < i.val
      · rw [if_pos q1, if_pos (by omega)]
      · rw [if_neg q1]
        split
        · rename_i z
          have : q = i.val ∨ rev k q = i.val := by omega
          rcases this with z | z
          · subst z; rw [show rev k i.val = i.val by omega]
          · have : q = rev k i.val := by rw [← z, rq]
            rw [z, show q = i.val by omega]
        · rfl
  · rintro it it' ⟨x, j⟩ e ⟨-, -, h2⟩
    simp only [ntt_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2.congr fun q hq => if_pos (.inl (by omega))⟩
theorem set_powers_spec (v : Fps) (w : Fp) (hw : Canon w) (n : Usize) : set_powers v w n ⦃ r => Fn r.val n.val (fp w ^ ·) ⦄ := by
  unfold set_powers set_powers_loop
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine index_loop _ (fun i (x : Fps × Fp) => Fn x.1.val i (fp w ^ ·) ∧ Canon x.2 ∧ fp x.2 = fp w ^ i) _ _ _ _ (by simp)
    ⟨Fn.nil, Glaze.one_canon, by simp [Glaze.one_fp]⟩ ?_ ?_
  · rintro i it it' ⟨x, t⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have := h1.length
    simp only [set_powers_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨t1, c, et⟩
    exact ⟨(y, t1), rfl, hy ▸ h1.push h2 h3, c, by rw [et, h3, pow_succ]⟩
  · rintro it it' ⟨x, t⟩ e h
    simp only [set_powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1⟩
/-- The butterflies turn g into g', if g' has these values in each block. -/
theorem butterflies_spec (a tw : Slice Fp) (g g' t : ℕ → F) (h B : ℕ) (h0 : 0 < h) (hn : 2 * h * B ≤ 2 ^ 20) (hB : 0 < B) (ha : Fn a.val (2 * h * B) g)
    (ht : Fn tw.val h t) (e : ∀ b < B, ∀ k < h, g' (2 * h * b + k) = g (2 * h * b + k) + g (2 * h * b + k + h) * t k ∧
      g' (2 * h * b + k + h) = g (2 * h * b + k) - g (2 * h * b + k + h) * t k) : butterflies a tw ⦃ r => Fn r.val (2 * h * B) g' ⦄ := by
  unfold butterflies butterflies_loop0
  have := usize_big
  have l1 := ha.length
  have l2 := ht.length
  have le : 2 * h ≤ 2 * h * B := Nat.le_mul_of_pos_right _ hB
  have hv : tw.len.val = h := by simp [l2]
  generalize tw.len = half at *
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have v2 : i2.val = B := by rw [e2, e1, hv]; simp only [Slice.len_val, Slice.length, l1]; exact Nat.mul_div_cancel_left _ (by omega)
  refine index_loop _ (fun b (x : Slice Fp) => Fn x.val (2 * h * B) fun p => if p < 2 * h * b then g' p else g p) _ _ _ _ (by simp)
    (ha.congr fun p _ => by simp) ?_ ?_
  · intro b it it' x hb e' hx
    have up : 2 * h * b.val + 2 * h ≤ 2 * h * B := by rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    simp only [butterflies_loop0.body, e', bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨st, es⟩
    · rw [ei, hv]; omega
    have vs : st.val = 2 * h * b.val := by rw [es, ei, hv]
    refine spec_bind (Pₘ := fun y : Slice Fp => Fn y.val (2 * h * B) fun p => if p < 2 * h * (b.val + 1) then g' p else g p) ?_
      fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
    unfold butterflies_loop0_loop0
    refine index_loop _ (fun k (y : Slice Fp) => Fn y.val (2 * h * B) fun p =>
      if p < st.val + k ∨ st.val + h ≤ p ∧ p < st.val + h + k then g' p else g p) _ _ _ _ (by simp)
      (hx.congr fun p _ => if_congr (by simp; omega) rfl rfl) ?_ ?_
    · intro k it it' y hk e'' hy
      have ly := hy.length
      simp only [butterflies_loop0_loop0.body, e'', bind_tc_ok]
      step as ⟨j, ej⟩
      step as ⟨u, eu⟩
      step as ⟨j1, ej1⟩
      step as ⟨j2, ej2⟩
      step as ⟨f, ef⟩
      step as ⟨f1, ef1⟩
      have a1 := hy.get (i := j.val) (by omega)
      have a2 := hy.get (i := j2.val) (by omega)
      have a3 := ht.get (i := k.val) (by omega)
      rw [← eu, if_neg (by omega)] at a1
      rw [← ef, if_neg (by omega)] at a2
      rw [← ef1] at a3
      obtain ⟨c1, d1⟩ := a1
      obtain ⟨c2, d2⟩ := a2
      obtain ⟨c3, d3⟩ := a3
      step as ⟨v, cv, ev⟩
      step as ⟨s, cs, es'⟩
      step as ⟨j3, ej3⟩
      step as ⟨y1, ey1⟩
      step as ⟨d, cd, ed⟩
      step as ⟨j4, ej4⟩
      step as ⟨j5, ej5⟩
      step as ⟨y2, ey2⟩
      obtain ⟨n1, n2⟩ := e b.val (by omega) k.val (by omega)
      refine ⟨y2, rfl, ?_⟩
      rw [ey2, ey1]
      simp only [Slice.set_val_eq]
      refine ((hy.set j3.val cs rfl).set j5.val cd rfl).congr fun p _ => ?_
      by_cases q1 : p = j5.val
      · rw [q1, Function.update_self, if_pos (by omega), ed, ev, d1, d2, d3, show j5.val = 2 * h * b.val + k.val + h by omega, n2]
        congr <;> omega
      · rw [Function.update_of_ne q1]
        by_cases q2 : p = j3.val
        · rw [q2, Function.update_self, if_pos (by omega), es', ev, d1, d2, d3, show j3.val = 2 * h * b.val + k.val by omega, n1]
          congr <;> omega
        · rw [Function.update_of_ne q2]
          exact if_congr (by omega) rfl rfl
    · intro it it' y e'' hy
      simp only [butterflies_loop0_loop0.body, e'', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy.congr fun p _ => if_congr (by rw [mul_add_one]; omega) rfl rfl⟩
  · intro it it' x e' hx
    simp only [butterflies_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun p hp => if_pos (by rw [v2]; exact hp)⟩

theorem ntt_fn (a : Slice Fp) (g : ℕ → F) (k : ℕ) (hk : k ≤ 14) (ha : Fn a.val (2 ^ k) g) (w : Fp) (hw : Canon w)
    (ho : IsPrimitiveRoot (fp w) (2 ^ k)) : ntt a w ⦃ r => Fn r.val (2 ^ k) fun i => ∑ u ∈ range (2 ^ k), g u * (fp w ^ i) ^ u ⦄ := by
  unfold ntt ntt_loop1
  have big := usize_big
  have hv : a.len.val = 2 ^ k := by simp [ha.length]
  generalize a.len = n at *
  have pow : (n &&& core.num.Usize.wrapping_sub n 1#usize) = 0#usize := by
    have p : 0 < 2 ^ k := by positivity
    have l : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos hk
    have s : (core.num.Usize.wrapping_sub n 1#usize).val = 2 ^ k - 1 := by
      have := n.hBounds
      simp only [core.num.Usize.wrapping_sub_val_eq, hv, UScalar.size_def] at *
      rw [show (1#usize).val = 1 from rfl, show 2 ^ k + (2 ^ UScalarTy.Usize.numBits - 1) = 2 ^ k - 1 + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine UScalar.eq_of_val_eq ?_
    rw [UScalar.val_and, s, hv, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]; rfl
  simp only [lift, bind_tc_ok, pow, massert, if_true]
  step with permute_spec a g k n hv ha as ⟨a1, h1⟩
  step as ⟨i, _⟩
  apply loop.spec_decr_nat (fun x => 2 ^ 16 - x.2.1.val)
    (fun x => ∃ m s, m + s = k ∧ x.2.1.val = 2 ^ (s + 1) ∧ Fn x.1.val (2 ^ k) (stage g (fp w) m s))
  · rintro ⟨x, len, tw⟩ ⟨m, s, h2, h3, h4⟩
    dsimp only at *
    unfold ntt_loop1.body
    split
    · rename_i c
      have c : 2 ^ (s + 1) ≤ 2 ^ k := by rw [← h3, ← hv]; scalar_tac
      have c' : s + 1 ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 c
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have p : 0 < 2 ^ s := by positivity
      have top : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos hk
      have ek : 2 ^ k = 2 * 2 ^ s * 2 ^ m := by rw [← h2]; ring
      step as ⟨j, ej⟩
      have vj : j.val = 2 ^ m := by rw [ej, hv, h3, ek, pow_succ', Nat.mul_div_cancel_left _ (by omega)]
      step as ⟨j1, ej1⟩
      step as ⟨f, cf, ef⟩
      step as ⟨j2, ej2⟩
      have v2 : j2.val = 2 ^ s := by rw [ej2, h3, pow_succ]; omega
      step with set_powers_spec tw f cf j2 as ⟨tw1, ht⟩
      rw [v2, ef, ej1, usize_cast_u64, vj] at ht
      have neg : fp w ^ 2 ^ (m + s) = -1 := by
        have : IsPrimitiveRoot (fp w ^ 2 ^ (m + s)) 2 := ho.pow (by positivity) (by rw [← h2]; ring)
        exact this.eq_neg_one_of_two_right
      refine spec_bind (butterflies_spec x tw1.deref _ (stage g (fp w) m (s + 1)) _ (2 ^ s) (2 ^ m) p (by omega) (by positivity) (ek ▸ h4)
        (by simpa using ht) fun b _ t ht => stage_step g (fp w) m s b t ht neg) fun y hy => ?_
      step as ⟨len1, el⟩
      · cases System.Platform.numBits_eq <;> simp [*]
      have vl : len1.val = 2 ^ (s + 1 + 1) := by
        have : 2 ^ (s + 1 + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right two_pos (by omega)
        rw [el, h3, Nat.shiftLeft_eq, ← pow_add, Nat.mod_eq_of_lt (this.trans_lt size_big)]
      exact ⟨⟨m, s + 1, by omega, vl, ek ▸ hy⟩, by rw [vl, h3, pow_succ 2 (s + 1)]; omega⟩
    · rename_i c
      have c : 2 ^ k < 2 ^ (s + 1) := by rw [← h3, ← hv]; scalar_tac
      have c' : k < s + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).1 c
      obtain rfl : m = 0 := by omega
      obtain rfl : s = k := by omega
      exact (spec_ok _).2 (h4.congr fun p hp => stage_last _ _ _ _ hp)
  · exact ⟨k, 0, rfl, rfl, h1.congr fun p _ => (stage_first ..).symm⟩
theorem intt_fn (a : Slice Fp) (g : ℕ → F) (k : ℕ) (hk : k ≤ 14) (w : Fp) (hw : Canon w) (ho : IsPrimitiveRoot (fp w) (2 ^ k))
    (ha : Fn a.val (2 ^ k) fun i => ∑ u ∈ range (2 ^ k), g u * (fp w ^ i) ^ u) : intt a w ⦃ r => Fn r.val (2 ^ k) g ⦄ := by
  unfold intt intt_loop
  step as ⟨f, cf, ef⟩
  step with ntt_fn a _ k hk ha f cf (ef ▸ ho.inv) as ⟨a1, h1⟩
  have l := h1.length
  have top : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos hk
  have ne : ((2 ^ k : ℕ) : F) ≠ 0 := by push_cast; exact pow_ne_zero _ (by decide)
  have h2 : Fn a1.val (2 ^ k) fun j => g j * (2 ^ k : ℕ) := h1.congr fun j hj => by
    simp only [sum_mul, ef, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_eq_single j (fun u hu q => by rw [sum_root ho (mem_range.1 hu) hj, if_neg q, mul_zero]) (by simp [hj]),
      sum_root ho hj hj, if_pos rfl]
  step as ⟨i1, e1⟩
  step as ⟨f1, c1, ef1⟩
  step as ⟨sc, cs, es⟩
  rw [ef1, e1, usize_cast_u64, show a1.len.val = 2 ^ k by simp [l]] at es
  refine index_loop _ (fun i (x : Slice Fp) => Fn x.val (2 ^ k) fun j => if j < i then g j else g j * (2 ^ k : ℕ)) _ _ _ _ (by simp)
    (h2.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' x hi e hx
    have := hx.length
    have hi : i.val < x.val.length := by simp at hi; omega
    simp only [intt_loop.body, e, bind_tc_ok]
    step as ⟨y, back, ey, eb⟩
    obtain ⟨c, d⟩ := hx.get hi
    rw [← ey] at c d
    step as ⟨z, cz, ez⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb]
    simp only [Slice.set_val_eq]
    refine (hx.set i.val cz rfl).congr fun p _ => ?_
    by_cases q : p = i.val
    · rw [q, Function.update_self, if_pos (by omega), ez, d, if_neg (by omega), es, mul_inv_cancel_right₀ ne]
    · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [intt_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun p hp => if_pos (by simpa [l] using hp)⟩

end Refine.GlazeJoined
