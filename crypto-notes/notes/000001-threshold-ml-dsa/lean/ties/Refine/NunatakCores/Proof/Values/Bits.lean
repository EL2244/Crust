import Refine.NunatakCores.Proof.Profile.Facts
import Refine.NunatakCores.Proof.Values.Bits.Turn
import Refine.Mldsa.Proof.Wipe
/-! # Bits of numbers -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof

theorem Bits.get_set {α : Type} [Inhabited α] (l : List α) (k : ℕ) (v : α) (hk : k < l.length) (i : ℕ) :
    (l.set k v)[i]! = if i = k then v else l[i]! := by
  split
  · subst i; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hk]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem Bits.add_half (w half : U32) (part : Slice U32) (e : Usize) (he : e.val ≤ part.val.length) (h32 : e.val ≤ 32) :
    values.add_plane_loop0_loop0 ⟨0#usize, e⟩ w half part ⦃ r => r.val.length = part.val.length ∧ ∀ j, (r.val[j]!).val =
      if j < e.val then ((part.val[j]!).val + w.val * (half.val.testBit j).toNat) % 2 ^ 32 else (part.val[j]!).val ⦄ := by
  unfold values.add_plane_loop0_loop0
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = part.val.length ∧ ∀ j, (r.val[j]!).val =
      if j < k then ((part.val[j]!).val + w.val * (half.val.testBit j).toNat) % 2 ^ 32 else (part.val[j]!).val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' r hk en ⟨hl, hr⟩
    simp only [values.add_plane_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    step as ⟨s, hs⟩
    have eb : b.val = (half.val.testBit k.val).toNat := by
      rw [hb, UScalar.val_and, ha, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    have ec : c.val = w.val * (half.val.testBit k.val).toNat := by
      have hw : w.val < 2 ^ 32 := w.hBounds
      rw [hc, UScalar.val_and, hm, eb]
      cases half.val.testBit k.val
      · simp
      · exact (Nat.and_two_pow_sub_one_eq_mod w.val 32).trans (by simp)
    have ex : x.val = (part.val[k.val]!).val := by
      have := hr k.val
      rwa [if_neg (by omega), getElem!_pos r.val _ (by omega), ← hx] at this
    refine ⟨_, rfl, by simp [hs, hl], fun j => ?_⟩
    rw [hs, Slice.set_val_eq, Bits.get_set _ _ _ (by omega)]
    split
    · subst j
      rw [if_pos (by omega), hy, core.num.U32.wrapping_add_val_eq, ex, ec, Rust.Scalar.size_eq]; rfl
    · rw [hr j]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r en h
    simp only [values.add_plane_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, h⟩

@[step] theorem add_plane_spec (W : Words64) (v : Slice U32) (b : Slice U64) (w : U32) (hv : v.val.length < 2 ^ 32)
    (hb : v.val.length ≤ 64 * b.val.length) : values.add_plane v b w
    ⦃ r => nats r.val = (nats v.val).mapIdx fun i x => (x + w.val * (bit b.val i).toNat) % 2 ^ 32 ⦄ := by
  have M := Copy.usize_max W
  unfold values.add_plane values.add_plane_loop0
  step as ⟨n, hn⟩
  have en : n.val = (v.val.length + 31) / 32 := by rw [hn]; simp
  refine index_loop _ (fun h (r : Slice U32) => r.val.length = v.val.length ∧ ∀ j < v.val.length, (r.val[j]!).val =
      if j < 32 * h then ((v.val[j]!).val + w.val * (bit b.val j).toNat) % 2 ^ 32 else (v.val[j]!).val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro h it it' r hh en' ⟨hl, hr⟩
    simp only [values.add_plane_loop0.body, en', bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨y, hy⟩
    step as ⟨half, hhalf⟩
    step as ⟨i5, hi5⟩
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨i5⟩ r (by simp; omega)) ?_
    rintro ⟨part, back⟩ ⟨p1, p2, p3⟩
    have pl : part.val.length = v.val.length - 32 * h.val := by rw [p1]; simp; omega
    refine spec_bind (Pₘ := fun e : Usize => e.val = min part.val.length 32) ?_ fun e he => ?_
    · split <;> simp only [spec_ok] <;> scalar_tac
    refine spec_bind (Bits.add_half w half part e (by omega) (by omega)) fun s ⟨sl, hs⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [p3, hl], fun j hj => ?_⟩
    dsimp only at p1 p3
    rw [p3]
    by_cases c : j < 32 * h.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hr j hj, if_pos c, if_pos (by omega)]
    · have ep : part.val[j - i5.val]! = r.val[j]! := by
        rw [p1, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_drop]
        congr 1; omega
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), hs, ep, hr j hj, if_neg c]
      by_cases d : j < 32 * (h.val + 1)
      · rw [if_pos (by omega), if_pos d, hhalf, UScalar.cast_val_eq, hy, bit_eq, show j / 64 = i.val by omega,
          getElem!_pos b.val _ (by omega), ← hx]
        show (_ + _ * (Nat.testBit (_ % 2 ^ 32) _).toNat) % _ = _
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.true_and,
          show i3.val + (j - i5.val) = j % 64 by omega]
      · rw [if_neg (by omega), if_neg d]
  · rintro it it' r en' ⟨hl, hr⟩
    simp only [values.add_plane_loop0.body, en', bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
    have hj : j < v.val.length := by simpa using h2
    have := hr j hj
    rw [if_pos (by omega), getElem!_pos r.val _ (by omega), getElem!_pos v.val _ hj] at this
    simpa [nats] using this

theorem Bits.nat_at (v : List U32) (i : ℕ) : (nats v)[i]! = (v[i]!).val := by
  by_cases h : i < v.length
  · rw [getElem!_pos (nats v) i (by simpa using h), getElem!_pos v i h]; simp [nats]
  · rw [getElem!_neg (nats v) i (by simpa using h), getElem!_neg v i h]; rfl

open Turn in
theorem Bits.fill (v : Slice U32) (a e : Usize) (w : ℕ) (ha : a.val = 64 * w) (he : e.val = min v.val.length (64 * (w + 1)))
    (hw : 64 * w ≤ v.val.length) : values.planes_loop0_loop0 ⟨a, e⟩ v (Array.repeat 32#usize 0#u64) ⦃ x => ∀ i < 32, ∀ j < 64,
      at' x i j = ((nats v.val)[64 * w + i + 32 * (j / 32)]!).testBit (j % 32) ⦄ := by
  unfold values.planes_loop0_loop0
  refine index_loop _ (fun k x => a.val ≤ k ∧ ∀ i < 32, ∀ j < 64,
    at' x i j = (decide (64 * w + i + 32 * (j / 32) < k) && ((nats v.val)[64 * w + i + 32 * (j / 32)]!).testBit (j % 32))) _ _ _ _ (by omega)
    ⟨le_rfl, fun i hi j hj => ?_⟩ ?_ ?_
  · have : ¬ 64 * w + i + 32 * (j / 32) < a.val := by omega
    rw [at', getElem!_pos (Array.repeat 32#usize 0#u64).val i (by simpa using hi)]
    simp only [Array.repeat_val, List.getElem_replicate]; simp [this]
  · rintro k it it' x hk en ⟨h0, hx⟩
    simp only [values.planes_loop0_loop0.body, en, bind_tc_ok]
    have xl : x.val.length = 32 := by simp
    step as ⟨y, hy⟩
    step as ⟨y2, hy2⟩
    step as ⟨s, hs⟩
    have es : s.val = 32 * (k.val / 32 % 2) := by
      rw [hs, UScalar.val_and]
      show k.val &&& 2 ^ 5 = _
      rw [Nat.and_two_pow, Nat.toNat_testBit]; omega
    step as ⟨z, hz⟩
    step as ⟨i5, hi5⟩
    step as ⟨u, hu⟩
    step as ⟨n, hn⟩
    step as ⟨x', hx'⟩
    have y32 : y.val < 2 ^ 32 := y.hBounds
    have ey : y2.val = (nats v.val)[k.val]! ∧ y2.val < 2 ^ 32 := by
      have : y2.val = y.val := by rw [hy2]; scalar_tac
      rw [this, Bits.nat_at, getElem!_pos v.val _ (by omega), ← hy]
      exact ⟨rfl, y32⟩
    refine ⟨_, rfl, by omega, fun i hi j hj => ?_⟩
    rw [hx', at_set _ _ _ (by omega)]
    split
    · rename_i c
      have eu : u.val.testBit j = at' x i j := by rw [at', c, getElem!_pos x.val _ (by omega), hu]
      rw [hn, UScalar.val_or, Nat.testBit_or, Copy.shl_bit hz j hj, eu, hx i hi j hj]
      by_cases d : 64 * w + i + 32 * (j / 32) = k.val
      · have : s.val ≤ j := by omega
        rw [d, ey.1, show j - s.val = j % 32 by omega]
        simp [this]
      · have : (decide (s.val ≤ j) && y2.val.testBit (j - s.val)) = false := by
          by_cases f : s.val ≤ j
          · rw [Nat.testBit_lt_two_pow (ey.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), Bool.and_false]
          · simp [f]
        rw [this, Bool.or_false]
        congr 1
        exact decide_eq_decide.2 (by omega)
    · rw [hx i hi j hj]
      congr 1
      exact decide_eq_decide.2 (by omega)
  · rintro it it' x en ⟨-, hx⟩
    simp only [values.planes_loop0_loop0.body, en, bind_tc_ok]
    refine ⟨_, rfl, fun i hi j hj => ?_⟩
    rw [hx i hi j hj]
    by_cases c : 64 * w + i + 32 * (j / 32) < e.val
    · simp [c]
    · rw [getElem!_neg (nats v.val) _ (by simp; omega)]; simp

theorem Bits.write (x : Array U64 32#usize) (out : alloc.vec.Vec (alloc.vec.Vec U64)) (count w : Usize) (hc : count.val ≤ 32)
    (hl : out.val.length = count.val) (hw : ∀ b < count.val, w.val < (out.val[b]!).val.length) :
    values.planes_loop0_loop1 ⟨0#usize, count⟩ x out w ⦃ r => r.val.length = count.val ∧
      ∀ b < count.val, (r.val[b]!).val = (out.val[b]!).val.set w.val x.val[b]! ⦄ := by
  unfold values.planes_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U64)) => r.val.length = count.val ∧
    ∀ b < count.val, (r.val[b]!).val = if b < k then (out.val[b]!).val.set w.val x.val[b]! else (out.val[b]!).val) _ _ _ _ (by simp)
    ⟨hl, by simp⟩ ?_ ?_
  · rintro k it it' r hk en ⟨rl, hr⟩
    simp only [values.planes_loop0_loop1.body, en, bind_tc_ok]
    have xl : x.val.length = 32 := by simp
    have ek := hr k.val hk
    rw [if_neg (by omega), getElem!_pos r.val _ (by omega)] at ek
    have := hw k.val hk
    step as ⟨y, hy⟩
    step as ⟨u, back, hu, hback⟩
    have eu : u.val = (out.val[k.val]!).val := by rw [hu, ek]
    step as ⟨u2, back2, hu2, hback2⟩
    refine ⟨_, rfl, by simp [hback, rl], fun b hb => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, Bits.get_set _ _ _ (by omega)]
    split
    · subst b
      rw [if_pos (by omega), hback2, alloc.vec.Vec.set_val_eq, eu, hy, getElem!_pos x.val _ (by omega)]
    · rw [hr b hb]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r en ⟨rl, hr⟩
    simp only [values.planes_loop0_loop1.body, en, bind_tc_ok]
    exact ⟨_, rfl, rl, fun b hb => by rw [hr b hb, if_pos hb]⟩

theorem Bits.words (W : Words64) (v : Slice U32) (count n : Usize) (x : Array U64 32#usize) (out : alloc.vec.Vec (alloc.vec.Vec U64))
    (hv : v.val.length < 2 ^ 32) (hc : count.val ≤ 32) (en : n.val = (v.val.length + 63) / 64) (hl : out.val.length = count.val)
    (ho : ∀ b < count.val, (out.val[b]!).val = List.replicate n.val 0#u64) :
    values.planes_loop0 ⟨0#usize, n⟩ v count x out ⦃ _ r => r.val.length = count.val ∧
      ∀ b < count.val, (r.val[b]!).val.length = n.val ∧ ∀ i, bit (r.val[b]!).val i = ((nats v.val)[i]!).testBit b ⦄ := by
  have M := Copy.usize_max W
  unfold values.planes_loop0
  refine index_loop _ (fun w (s : Array U64 32#usize × alloc.vec.Vec (alloc.vec.Vec U64)) => s.2.val.length = count.val ∧
      ∀ b < count.val, (s.2.val[b]!).val.length = n.val ∧ ∀ i, bit (s.2.val[b]!).val i = (decide (i < 64 * w) && ((nats v.val)[i]!).testBit b))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨hl, fun b hb => ?_⟩
    dsimp only
    rw [ho b hb]
    refine ⟨by simp, fun i => ?_⟩
    rw [bit_eq]
    by_cases c : i / 64 < n.val
    · rw [getElem!_pos (List.replicate n.val 0#u64) _ (by simpa using c)]; simp
    · rw [getElem!_neg (List.replicate n.val 0#u64) _ (by simpa using c)]; simp
  · rintro w it it' ⟨x, r⟩ hw en' ⟨rl, hr⟩
    dsimp only at rl hr
    simp only [values.planes_loop0.body, en', bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨w1, hw1⟩
    step as ⟨a1, ha1⟩
    refine spec_bind (Pₘ := fun e : Usize => e.val = min v.val.length (64 * (w.val + 1))) ?_ fun e he => ?_
    · split
      · simp only [spec_ok]; scalar_tac
      · step as ⟨w2, hw2⟩
        step as ⟨a2, ha2⟩
        scalar_tac
    refine spec_bind (Bits.fill v a e w.val ha he (by omega)) fun x2 h2 => ?_
    refine spec_bind (Turn.turn_spec x2) fun x3 h3 => ?_
    refine spec_bind (Bits.write x3 r count w hc rl fun b hb => by rw [(hr b hb).1]; exact hw) fun r' ⟨rl', hr'⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, rl', fun b hb => ?_⟩
    dsimp only
    rw [hr' b hb]
    refine ⟨by rw [List.length_set, (hr b hb).1], fun i => ?_⟩
    rw [Copy.bit_set _ _ _ (by rw [(hr b hb).1]; exact hw)]
    split
    · have := h3 b (by omega) (i % 64) (by omega)
      rw [h2 _ (by omega) _ (by omega), Turn.at', show 64 * w.val + i % 64 % 32 + 32 * ((b + 32 * (i % 64 / 32)) / 32) = i by omega,
        show (b + 32 * (i % 64 / 32)) % 32 = b by omega] at this
      have lt : i < 64 * (w.val + 1) := by omega
      rw [this]; simp [lt]
    · rw [(hr b hb).2]
      congr 1
      exact decide_eq_decide.2 (by omega)
  · rintro it it' ⟨x, r⟩ en' ⟨rl, hr⟩
    simp only [values.planes_loop0.body, en', bind_tc_ok]
    refine ⟨_, rfl, rl, fun b hb => ⟨(hr b hb).1, fun i => ?_⟩⟩
    rw [(hr b hb).2]
    by_cases c : i < 64 * n.val
    · simp [c]
    · rw [getElem!_neg (nats v.val) _ (by simp; omega)]; simp

@[step] theorem planes_spec (W : Words64) (v : Slice U32) (count : Usize) (hv : v.val.length < 2 ^ 32) (hc : count.val ≤ 32) :
    values.planes v count ⦃ r => r.val.length = count.val ∧
      ∀ x ∈ r.val.zipIdx, x.1.val.length = (v.val.length + 63) / 64 ∧ ∀ i, bit x.1.val i = ((nats v.val)[i]!).testBit x.2 ⦄ := by
  unfold values.planes
  step as ⟨n, hn⟩
  have en : n.val = (v.val.length + 63) / 64 := by rw [hn]; simp
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ ?_) fun out ⟨ho, _⟩ => ?_
  · obtain ⟨s, e, hs⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := z.slice) fun _ _ => rfl)
    simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok, ← hs]
  refine spec_bind (Bits.words W v count n _ out hv hc en (by simp [ho]) fun b hb => ?_) ?_
  · rw [ho, getElem!_pos (List.replicate count.val z) _ (by simpa using hb), List.getElem_replicate, hz]
  · rintro ⟨x, r⟩ ⟨rl, hr⟩
    obtain ⟨y, hy⟩ := Refine.Mldsa.array_zeroize_returns _ Refine.Mldsa.u64_returns x
    refine spec_bind (Pₘ := fun _ => True) (by erw [hy]; exact (spec_ok _).2 trivial) fun _ _ => (spec_ok _).2 ?_
    refine ⟨rl, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
    have := hr p.2 (by omega)
    rwa [getElem!_pos r.val _ h1, ← h2, en] at this

end Refine.NunatakCores.Proof
