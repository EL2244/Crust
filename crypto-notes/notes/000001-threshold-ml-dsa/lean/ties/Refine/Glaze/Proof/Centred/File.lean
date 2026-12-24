import Refine.Glaze.Statement.Parts.Centred
import Refine.Glaze.Proof.Steer
/-! # The file -/
noncomputable section
namespace Refine.Glaze.Centred
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering Steer Steer.Tab
open Common (Bytes Fq q)
open Fips204 (R Rq highBits useHint)
open Mldsa (par read intProduct Gives Poly rq ri r2 Red)
open Ans (q_eq)
open Comb (vec_read format_set)

theorem take_succ' (l : List U8) (i n : ℕ) (h : i < l.length) :
    ((bytes l).drop i).take (n + 1) = byte l[i]! :: ((bytes l).drop (i + 1)).take n := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.take_succ_cons, getElem!_pos l i h]; simp [bytes]
theorem shift24 (n : ℕ) : ((0 + 256 * n : ℕ) : ℤ).bmod (2 ^ 32) / (2 ^ 8 : ℕ) = sgn 24 n := by
  have (x : ℤ) : (256 * x).bmod 4294967296 / 256 = (x + 8388608) % 16777216 - 8388608 := by
    rw [Int.bmod_def]; omega
  simpa [sgn] using this n
theorem sgn16 (x : ℤ) : sgn 16 x = x.bmod (2 ^ 16) := by simp only [sgn, Int.bmod]; omega
theorem signed24_spec (s : Slice U8) (h : 768 ≤ s.val.length) :
    centred.signed24 s ⦃ a => ∀ p < 256, (a.val[p]!).val = signed (bytes s.val) (3 * p) 3 ⦄ := by
  unfold centred.signed24 centred.signed24_loop
  refine spec_mono (fill_loop _ (fun p (v : I32) => v.val = signed (bytes s.val) (3 * p) 3) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr p hp => hr.1 p (Nat.zero_le _) hp
  · intro p it it' z _ hp e _ _
    have hp : p.val < 256 := hp
    simp only [centred.signed24_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    step with slice_get s i (by omega) as ⟨a, ea⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with slice_get s i3 (by omega) as ⟨b, eb⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with slice_get s i6 (by omega) as ⟨c, ec⟩
    step as ⟨v, ev⟩
    step as ⟨z', ez⟩
    refine ⟨v, ?_, by rw [ez]⟩
    rw [signed, take_succ' _ _ _ (by omega), take_succ' _ _ _ (by omega), take_succ' _ _ _ (by omega), List.take_zero, ← ei, ← ea,
      show i.val + 1 = i3.val by omega, ← eb, show i3.val + 1 = i6.val by omega, ← ec, ev, Int.shiftRight_eq_div_pow,
      UScalar.hcast_val_eq, u32_from_le]
    simp only [Array.make, Array.from_val, bytes_cons, bytes_nil]
    rw [number_cons]
    generalize number _ = n
    exact shift24 n
  · intro it it' z e; simp [centred.signed24_loop.body, e]
theorem tail_spec (b : Slice U8) (i : Usize) (h : i.val + 768 ≤ b.val.length) {β} (k : Std.Array I32 256#usize → Result β) (P)
    (hk : ∀ a, (∀ p < 256, (a.val[p]!).val = signed (bytes b.val) (i.val + 3 * p) 3) → k a ⦃ P ⦄) :
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨i⟩
        let a ← centred.signed24 s
        k a) ⦃ P ⦄ := by
  step as ⟨s, es, ls⟩
  step with signed24_spec s (by simp only [Slice.length] at *; omega) as ⟨a, ea⟩
  exact hk a fun p hp => by rw [ea p hp, es, signed, signed, bytes_drop, List.drop_drop]

theorem reads : Reads := by
  intro hw b
  have big := hw.max
  have c1 : centred.FILE_BYTES.val = 619072 := by simp [centred.FILE_BYTES]
  have c2 : centred.Y_AT.val = 225088 := by simp [centred.Y_AT]
  have c3 : centred.MU_AT.val = 65536 := by simp [centred.MU_AT]
  unfold centred.File.read
  rw [dim_val, planes_val]
  by_cases lb : b.val.length = 619072
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv, c1] using lb)]
    simp only [show ¬ b.length = 619072 from lb, if_false, spec_ok]
  rw [if_neg (by simpa [UScalar.eq_equiv, c1] using lb)]
  simp only [show b.length = 619072 from lb, if_true]
  step with rows_spec core.clone.CloneU8 (fun _ => rfl) 0#u8 512#usize as ⟨dual, ld, _⟩
  refine spec_bind (?_ : WP.spec _ fun s : Vec (Std.Array U8 256#usize) × Vec (Std.Array I32 256#usize) =>
    Upto u8 512 (decode (bytes b.val)).dual 512 s.1.val ∧ Has (·.val) s.2.val 512 (decode (bytes b.val)).y) ?_
  · unfold centred.File.read_loop0
    refine index_loop _ (fun n (s : Vec (Std.Array U8 256#usize) × Vec (Std.Array I32 256#usize)) =>
      Upto u8 512 (decode (bytes b.val)).dual n s.1.val ∧ Has (·.val) s.2.val n (decode (bytes b.val)).y) _ _ _ _ (by simp)
      ⟨⟨ld, nofun⟩, rfl, nofun⟩ ?_ ?_
    · rintro j it it' ⟨d, y⟩ hj e ⟨a1, a2⟩
      have hj : j.val < 512 := hj
      dsimp only at a1 a2
      simp only [centred.File.read_loop0.body, e, bind_tc_ok]
      refine spec_bind (fill_row u8 ((decode (bytes b.val)).dual j.val) j.val d _ (a1.1 ▸ hj) ?_ ?_) ?_
      · intro p it it' u hu hp e
        simp only [centred.File.read_loop0_loop0.body, e, bind_tc_ok, lift]
        step as ⟨i, ei⟩
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step with slice_get b i2 (by omega) as ⟨x, ex⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨a, back, ea, eb⟩
        step as ⟨a1, e7⟩
        refine ⟨_, _, rfl, by rw [eb, e7, ea, alloc.vec.Vec.set_val_eq], ?_⟩
        have : ((bytes b.val)[128 * j.val + p.val / 2]!).val = x.val := by
          rw [ex, e2, ei, e1, getElem!_pos _ _ (by simp; omega), getElem!_pos b.val _ (by omega)]; simp [bytes]
        rw [u8, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e6, Nat.shiftRight_eq_div_pow,
          e5, e4, pow_mul]
        simp only [decode, this]
        push_cast; rfl
      · intro it it' u e; simp only [centred.File.read_loop0_loop0.body, e, bind_tc_ok]; rfl
      rintro u ⟨b1, b2, b3⟩
      step as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      refine tail_spec b i1 (by omega) _ _ fun a ha => ?_
      have ly := a2.1
      step as ⟨y', ey⟩
      refine ⟨_, rfl, a1.next b1 b2 b3, ?_⟩
      dsimp only
      rw [ey]
      exact Each.push (P := fun k (a : Std.Array I32 256#usize) => ∀ i < 256, (a.val[i]!).val = (decode (bytes b.val)).y k i) ⟨a2.1, a2.2⟩
        fun p hp => by rw [ha p hp, e1, c2, ei]; rfl
    · rintro it it' ⟨d, y⟩ e a
      simp only [centred.File.read_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  rintro ⟨dual, y⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine spec_bind (alloc.vec.from_elem_spec _ _ 192#usize (clone_array core.clone.CloneI16 (fun _ => rfl) _)) fun mu ⟨emu, lm⟩ => ?_
  refine spec_bind (?_ : WP.spec _ fun m : Vec (Std.Array I16 512#usize) => m.val.length = 192 ∧ ∀ j < 192, ∀ i < 512,
    ((m.val[j]!).val[i]!).val = if j < i then (decode (bytes b.val)).mu j i else 0) fun m hm => ?_
  · unfold centred.File.read_loop1
    have top (n : ℕ) (hn : n ≤ 192) : ∑ r ∈ range n, (511 - r) ≤ 79776 :=
      (sum_le_sum_of_subset (range_subset_range.2 hn)).trans (by decide +kernel)
    refine index_loop _ (fun n (s : Vec (Std.Array I16 512#usize) × Usize) => s.1.val.length = 192 ∧
      s.2.val = 65536 + 2 * ∑ r ∈ range n, (511 - r) ∧ ∀ j < 192, ∀ i < 512,
        ((s.1.val[j]!).val[i]!).val = if j < i ∧ j < n then (decode (bytes b.val)).mu j i else 0) _ _ _ _ (by simp)
      ⟨lm, c3, fun j hj i hi => by
        rw [if_neg (by simp), emu, getElem!_pos (List.replicate _ _) j (by rw [List.length_replicate]; exact hj), List.getElem_replicate, repeat_get _ _ _ hi]; rfl⟩ ?_ ?_
    · rintro j it it' ⟨m, t⟩ hj e ⟨a1, a2, a3⟩
      have hj : j.val < 192 := hj
      dsimp only at a1 a2 a3
      have := top (j.val + 1) hj
      rw [sum_range_succ] at this
      simp only [centred.File.read_loop1.body, e, bind_tc_ok, dim_val]
      step as ⟨i0, e0⟩
      refine spec_bind (?_ : WP.spec _ fun s : Vec (Std.Array I16 512#usize) × Usize => s.1.val.length = 192 ∧
        s.2.val = 65536 + 2 * ∑ r ∈ range (j.val + 1), (511 - r) ∧ ∀ k < 192, ∀ i < 512,
          ((s.1.val[k]!).val[i]!).val = if k < i ∧ k < j.val + 1 then (decode (bytes b.val)).mu k i else 0)
        fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
      unfold centred.File.read_loop1_loop0
      refine span_loop stepsSize _ (fun n (s : Vec (Std.Array I16 512#usize) × Usize) => s.1.val.length = 192 ∧
        s.2.val = 65536 + 2 * (∑ r ∈ range j.val, (511 - r) + (n - j.val - 1)) ∧ ∀ k < 192, ∀ i < 512, ((s.1.val[k]!).val[i]!).val =
          if k < i ∧ (k < j.val ∨ k = j.val ∧ i < n) then (decode (bytes b.val)).mu k i else 0) _ _ _ _
        ⟨a1, by rw [a2, e0]; simp, fun k hk i hi => (a3 k hk i hi).trans (if_congr (by omega) rfl rfl)⟩ ?_ ?_
      · rintro i it it' ⟨m, t⟩ lo hi e ⟨b1, b2, b3⟩
        have hi : i.val < 512 := hi
        dsimp only at b1 b2 b3
        simp only [centred.File.read_loop1_loop0.body, e, bind_tc_ok, lift]
        step with slice_get b t (by omega) as ⟨x, ex⟩
        step as ⟨t1, e1⟩
        step with slice_get b t1 (by omega) as ⟨z, ez⟩
        step as ⟨a, back, ea, eb⟩
        step as ⟨a', e2⟩
        step as ⟨t2, e3⟩
        refine .inl ⟨_, rfl, by simp [eb, b1], by dsimp only; omega, fun k hk n hn => ?_⟩
        dsimp only
        rw [eb, alloc.vec.Vec.set_val_eq, Ans.get_set _ _ _ _ (by omega)]
        by_cases d : k = j.val
        · rw [if_pos d, e2, Mldsa.set_get _ _ _ _ hi]
          split
          · rename_i d'
            rw [if_pos (by omega), d, d', UScalar.hcast_val_eq, u16_from_le]
            show _ = signed _ _ _
            rw [← b2, signed, take_succ' _ _ _ (by omega), take_succ' _ _ _ (by omega), List.take_zero, ← ex, ← e1, ← ez]
            simp only [Array.make, Array.from_val, bytes_cons, bytes_nil]
            exact (sgn16 _).symm
          · rw [ea, ← getElem!_pos m.val j.val (by omega), ← d, b3 k hk n hn]; exact if_congr (by omega) rfl rfl
        · rw [if_neg d, b3 k hk n hn]; exact if_congr (by omega) rfl rfl
      · rintro it it' ⟨m, t⟩ e ⟨b1, b2, b3⟩
        simp only [centred.File.read_loop1_loop0.body, e, bind_tc_ok]
        rw [show max i0.val (512#usize : Usize).val = 512 by simp; omega] at b2 b3
        exact (spec_ok _).2 ⟨_, rfl, b1, by rw [b2, sum_range_succ]; omega,
          fun k hk i hi => (b3 k hk i hi).trans (if_congr (by omega) rfl rfl)⟩
    · rintro it it' ⟨m, t⟩ e ⟨a1, -, a3⟩
      simp only [centred.File.read_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, fun j hj i hi => (a3 j hj i hi).trans (if_congr (and_iff_left hj) rfl rfl)⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine tail_spec b i2 (by omega) _ _ fun a ha => (spec_ok _).2 ⟨_, rfl, ⟨h1.1, hm.1, h2.1⟩, h1.2, hm.2, h2.2, fun p hp => ?_⟩
  rw [ha p hp, e2, e1, c2]; rfl
theorem centres : Centres := fun f F h w hw => spec_mono (centre_spec h w _ fun i hi => ⟨rfl, by
    have := hw w.val[i]! (by rw [getElem!_pos _ _ (by simpa using hi)]; exact List.getElem_mem _)
    exact_mod_cast this⟩)
  fun _ hy p hp => ⟨hy p hp, hy p hp ▸ centre_range _ _ _⟩

end Refine.Glaze.Centred
