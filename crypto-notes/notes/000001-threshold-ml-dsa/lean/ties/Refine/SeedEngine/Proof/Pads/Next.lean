import Refine.SeedEngine.Proof.Lanes
import Refine.SeedEngine.Proof.Wire.Take
/-! # The next bytes of a pad -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

theorem Pads.size (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem Pads.take_setSlice {α : Type} (x s : List α) (i : ℕ) (h : i + s.length ≤ x.length) :
    (x.setSlice! i s).take (i + s.length) = x.take i ++ s := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_length, List.take_append_of_le_length (by simp; omega),
    List.take_of_length_le (by simp)]
theorem Pads.block_loop (s : lanes.States) (l : Usize) (hl : l.val < 4) (b : Array U8 136#usize) :
    pads.Pads.next_loop0_loop0_loop0 ⟨0#usize, lanes.WORDS⟩ s l b ⦃ s' r =>
      s' = s ∧ bytes r.val = read (readByte (side s l.val)) 0 136 ⦄ := by
  have hw : lanes.WORDS.val = 17 := by simp [lanes.WORDS]
  unfold pads.Pads.next_loop0_loop0_loop0
  refine index_loop _ (fun k (x : Array U8 136#usize) => bytes (x.val.take (8 * k)) = read (readByte (side s l.val)) 0 (8 * k))
    _ _ _ _ (by simp) (by simp [Refine.Mldsa.read]) ?_ ?_
  · rintro w it it' x hi e h
    simp only [pads.Pads.next_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨s1, back, _, l1, hb⟩
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨s3, h3⟩
    refine ⟨_, rfl, ?_⟩
    have hx : x.val.length = 136 := by simp
    have ey : y = (s.words.val[w.val]!).val[l.val]! := by
      rw [hy, ha, getElem!_pos s.words.val _ (by simp; omega), getElem!_pos _ l.val (by simp; omega)]
    have l3 : s3.val.length = 8 := by rw [h3]; simp
    have tk := take_setSlice x.val s3.val (8 * w.val) (by omega)
    rw [l3] at tk
    rw [hb, e0, mul_add, mul_one, read_add, ← h, tk, bytes_append, h3, Nat.zero_add,
      ← side_bytes s l.val w.val (by omega), ← ey, to_slice_val]
  · rintro it it' x e h
    simp only [pads.Pads.next_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [hw, List.take_of_length_le (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
theorem Pads.give_loop (W : Words64) (s : lanes.States) (v : alloc.vec.Vec (alloc.vec.Vec U8)) (hn : v.val.length ≤ 4)
    (hv : ∀ l < v.val.length, (v.val[l]!).val.length < 2 ^ 60) :
    pads.Pads.next_loop0_loop0 ⟨0#usize, v.len⟩ s v ⦃ s' r => s' = s ∧ r.val.length = v.val.length ∧ ∀ l < v.val.length,
      bytes (r.val[l]!).val = bytes (v.val[l]!).val ++ read (readByte (side s l)) 0 136 ⦄ := by
  have M := size W
  unfold pads.Pads.next_loop0_loop0
  refine index_loop _ (fun k (x : lanes.States × alloc.vec.Vec (alloc.vec.Vec U8)) => x.1 = s ∧ x.2.val.length = v.val.length ∧
      ∀ l < v.val.length, bytes (x.2.val[l]!).val = bytes (v.val[l]!).val ++ if l < k then read (readByte (side s l)) 0 136 else [])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s1, x⟩ hi e ⟨rfl, h2, h3⟩
    simp only [pads.Pads.next_loop0_loop0.body, e, bind_tc_ok]
    have hi : i.val < v.val.length := by simpa using hi
    dsimp only at h2 h3
    step with block_loop s1 i (by omega) as ⟨s2, b, hs, hb⟩
    step as ⟨v1, back, h4, h5⟩
    step as ⟨sl, hsl⟩
    have e1 : bytes v1.val = bytes (v.val[i.val]!).val := by
      have := h3 i.val hi
      rwa [if_neg (lt_irrefl _), List.append_nil, getElem!_pos x.val _ (by omega), ← h4] at this
    have l1 : v1.val.length < 2 ^ 60 := by
      have := congrArg List.length e1
      rw [bytes_length, bytes_length] at this
      rw [this]; exact hv _ hi
    have l2 : sl.val.length = 136 := by rw [hsl]; simp
    step as ⟨v2, h6⟩
    refine ⟨_, rfl, hs, by simp [h5, h2], fun l hl => ?_⟩
    dsimp only
    rw [h5, alloc.vec.Vec.set_val_eq]
    by_cases c : l = i.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, h6, bytes_append, e1, hsl, to_slice_val, hb, if_pos (by omega)]
    · have : (x.val.set i.val v2)[l]! = x.val[l]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
      rw [this, h3 l hl]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s1, x⟩ e ⟨h1, h2, h3⟩
    simp only [pads.Pads.next_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun l hl => ?_⟩
    have := h3 l hl
    rwa [if_pos (by simpa using hl)] at this
theorem Pads.turn_tape {t : Tape} {A : State} {k} (h : ∀ j, t (136 * k + j) = readByte (keccakF^[j / 136 + 1] A) (j % 136)) :
    read t 0 (136 * (k + 1)) = read t 0 (136 * k) ++ read (readByte (keccakF A)) 0 136 ∧
      ∀ j, t (136 * (k + 1) + j) = readByte (keccakF^[j / 136 + 1] (keccakF A)) (j % 136) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [mul_add, mul_one, read_add]
    congr 1
    refine read_congr fun j hj => ?_
    rw [Nat.zero_add, Nat.zero_add, h, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; rfl
  · rw [show 136 * (k + 1) + j = 136 * k + (j + 136) by omega, h, show (j + 136) / 136 = j / 136 + 1 by omega,
      show (j + 136) % 136 = j % 136 by omega, Function.iterate_succ_apply]
theorem Pads.fill_loop (W : Words64) {p n t next} (i count : Usize) (h : Holds p n t next) (hi : i.val < n)
    (hc : next i.val + count.val ≤ 2 ^ 56) : pads.Pads.next_loop0 p i count ⦃ s v a =>
      Holds ⟨s, v, a⟩ n t next ∧ next i.val + count.val ≤ (v.val[i.val]!).val.length ⦄ := by
  have M := size W
  unfold pads.Pads.next_loop0
  refine loop.spec_decr_nat (fun x => next i.val + count.val - (x.given.val[i.val]!).val.length) (fun x => Holds x n t next) _ _ _ ?_ h
  rintro x ⟨h1, h2, h3, k, hk, h4⟩
  have len : ∀ l < n, (x.given.val[l]!).val.length = 136 * k := fun l hl => by
    simpa using congrArg List.length (h4 l hl).1
  unfold pads.Pads.next_loop0.body
  step as ⟨v, hv⟩
  step as ⟨i1, e1⟩
  have ev : v.val.length = 136 * k := by rw [← len _ hi, hv, getElem!_pos x.given.val _ (by omega)]
  have e1 : i1.val = next i.val := by rw [← h3 _ (by omega), e1, getElem!_pos x.read.val _ (by simp; omega)]
  step as ⟨i2, e2⟩
  split
  · rename_i c
    have c : 136 * k < next i.val + count.val := by scalar_tac
    step as ⟨s, hs⟩
    step with give_loop W s x.given (by omega) (fun l hl => by rw [len l (by omega)]; omega) as ⟨s1, v1, e3, e4, e5⟩
    have g : ∀ l < n, bytes (v1.val[l]!).val = read (t l) 0 (136 * (k + 1)) := fun l hl => by
      rw [e5 l (by omega), (h4 l hl).1, hs l (by omega), (turn_tape (h4 l hl).2).1]
    refine ⟨⟨h1, e4.trans h2, h3, k + 1, by omega, fun l hl => ⟨g l hl, ?_⟩⟩, ?_⟩
    · dsimp only
      rw [e3, hs l (by omega)]
      exact (turn_tape (h4 l hl).2).2
    · have := congrArg List.length (g _ hi)
      rw [bytes_length, read_length] at this
      rw [this, len _ hi]; omega
  · rename_i c
    have c : next i.val + count.val ≤ 136 * k := by scalar_tac
    exact (spec_ok _).2 ⟨⟨h1, h2, h3, k, hk, h4⟩, by rw [len _ hi]; exact c⟩
open Pads

variable (W : Words64)
include W
theorem pads_next_spec {p n t next} (i count : Usize) (h : Holds p n t next) (hi : i.val < n) (hc : next i.val + count.val ≤ 2 ^ 56) :
    pads.Pads.next p i count ⦃ b p' => bytes b.val = read (t i.val) (next i.val) count.val ∧
      Holds p' n t (Function.update next i.val (next i.val + count.val)) ⦄ := by
  have M := size W
  unfold pads.Pads.next
  step with fill_loop W i count h hi hc as ⟨s, v, a, h0, far⟩
  obtain ⟨h1, h2, h3, k, hk, h4⟩ := h0
  dsimp only at h2 h3 h4
  have la : a.val.length = 4 := by simp
  step as ⟨i0, e0⟩
  have e0 : i0.val = next i.val := by rw [← h3 _ (by omega), e0, getElem!_pos a.val _ (by omega)]
  step as ⟨i1, e1⟩
  step as ⟨a1, ha⟩
  step as ⟨v1, hv⟩
  have ev : v1 = v.val[i.val]! := by rw [hv, getElem!_pos v.val _ (by omega)]
  step as ⟨i2, e2⟩
  have e2 : i2 = i1 := by rw [e2]; simp [ha]
  subst e2
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4 : i4 = i2 := by rw [e4]; simp [ha]
  subst e4
  rw [← ev] at far
  step as ⟨s1, e5, _⟩
  have g := (h4 _ hi).1
  have len := congrArg List.length g
  rw [bytes_length, read_length, ← ev] at len
  refine ⟨?_, h1, h2, fun l hl => ?_, k, hk, h4⟩
  · rw [e5, List.slice, bytes_take, bytes_drop, ev, g, show i4.val - i3.val = count.val by omega, read_slice _ _ _ _ _ (by omega)]
    congr 1; omega
  · dsimp only
    rw [ha, Array.set_val_eq]
    by_cases c : l = i.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, Function.update_self]; omega
    · rw [Function.update_of_ne c, ← h3 l hl]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem add_bytes_spec {p n t next} (i : Usize) (x : alloc.vec.Vec U8) (plus : Bool) (h : Holds p n t next) (hi : i.val < n)
    (hc : next i.val + x.val.length ≤ 2 ^ 56) : pads.Pads.add p i (.Bytes x) plus ⦃ p' r => ∃ y, r = .Bytes y ∧
      bytes y.val = xorBytes (bytes x.val) (read (t i.val) (next i.val) x.val.length) ∧
      Holds p' n t (Function.update next i.val (next i.val + x.val.length)) ⦄ := by
  simp only [pads.Pads.add]
  step with pads_next_spec W i x.len h hi (by simpa using hc) as ⟨b, p', hb, hp⟩
  rw [vec_len_val] at hb hp
  have lb : b.val.length = x.val.length := by simpa using congrArg List.length hb
  apply spec_bind (Pₘ := fun y : alloc.vec.Vec U8 => y.val.length = x.val.length ∧
    ∀ j < x.val.length, (y.val[j]!).val = (x.val[j]!).val ^^^ (b.val[j]!).val)
  · unfold pads.Pads.add_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length = x.val.length ∧
      ∀ j < x.val.length, (y.val[j]!).val = if j < k then (x.val[j]!).val ^^^ (b.val[j]!).val else (x.val[j]!).val)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' y hj e ⟨h1, h2⟩
      have hj : j.val < x.val.length := by simpa using hj
      simp only [pads.Pads.add_loop0.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨w, back, hw, hb⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq]
      by_cases c : m = j.val
      · subst c
        have := h2 _ hj
        rw [if_neg (lt_irrefl _), getElem!_pos y.val _ (by omega), ← hw] at this
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (by omega), hz, UScalar.val_xor, this, hu,
          getElem!_pos b.val _ (by omega)]
      · have : (y.val.set j.val z)[m]! = y.val[m]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
        rw [this, h2 m hm]
        exact if_congr (by omega) rfl rfl
    · rintro it it' y e ⟨h1, h2⟩
      simp only [pads.Pads.add_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1, fun j hj => ?_⟩
      rw [h2 j hj, if_pos (by simpa using hj)]
  · rintro y ⟨h1, h2⟩
    refine (spec_ok _).2 ⟨y, rfl, ?_, hp⟩
    rw [← hb]
    refine List.ext_getElem (by simp [xorBytes, h1, lb]) fun j j1 j2 => Fin.ext ?_
    have hj : j < x.val.length := by simpa [h1] using j1
    have := h2 j hj
    rw [getElem!_pos y.val _ (by omega), getElem!_pos x.val _ hj, getElem!_pos b.val _ (by omega)] at this
    have lt : (y.val[j]).val < 256 := UScalar.hBounds _
    simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt lt).symm

end Refine.SeedEngine.Proof
