import Refine.MoulinUnaided.Proof.Program.Defs
import Refine.MoulinUnaided.Proof.Program.Each
import Refine.MoulinUnaided.Proof.CoreMaps
import Refine.MoulinUnaided.Proof.Scalar
/-! # src/maps.rs: the Hadamard matrix and its transpose -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Maps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset

/-- The word holds the integer. -/
def IsInt (w : I64) (v : ℤ) : Prop := w.val = v
theorem exact_word {z : ℤ} (h : |z| < 2 ^ 63) : z.bmod (2 ^ 64) = z := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wadd (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact exact_word h
theorem wmul (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact exact_word h
theorem syl_val : moulin_core.hadamard.SYLVESTER.val = 256 := by unfold moulin_core.hadamard.SYLVESTER; rfl
theorem paley_val : moulin_core.hadamard.PALEY.val = 44 := by unfold moulin_core.hadamard.PALEY; rfl
theorem order_spec : moulin_core.hadamard.ORDER ⦃ r => r.val = 11264 ⦄ := by
  have := usize_big
  unfold moulin_core.hadamard.ORDER
  exact spec_mono (Usize.mul_spec (by rw [syl_val, paley_val]; omega)) fun r h => by rw [h, syl_val, paley_val]
theorem lift_spec : maps.LIFT ⦃ r => r.val = 539904254127669248 ⦄ := by
  unfold maps.LIFT
  refine spec_bind p_spec fun p hp => ?_
  step as ⟨q, hq, _⟩
  rw [UScalar.hcast_val_eq, hq, hp]
  simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
theorem paley_abs (a b : ℕ) : |paley a b| = 1 := by unfold paley; split_ifs <;> simp
theorem syl_abs (a b : ℕ) : |syl a b| = 1 := by unfold syl; split_ifs <;> simp
theorem signed_le {s f : ℕ → ℤ} {n : ℕ} {B : ℤ} (hs : ∀ i, |s i| = 1) (hf : ∀ i < n, |f i| ≤ B) :
    |∑ i ∈ range n, s i * f i| ≤ n * B :=
  (abs_sum_le_sum_abs _ _).trans <| (sum_le_card_nsmul _ _ B fun i hi => by
    rw [abs_mul, hs, one_mul]; exact hf i (mem_range.1 hi)).trans (by simp)

variable {f g : ℕ → ℤ}
theorem add_run_spec {out x : Slice I64} (ho : Each IsInt out.val 11264 f) (hx : Each IsInt x.val 11264 g) {a b : Usize}
    (ha : a.val < 44) (hb : b.val < 44) {sign : I64} (hs : |sign.val| = 1) (bf : ∀ i < 256, |f (256 * a.val + i)| ≤ 2 ^ 61)
    (bg : ∀ i < 11264, |g i| ≤ 2 ^ 51) : maps.add_run out a sign x b ⦃ r => Each IsInt r.val 11264 fun i =>
      if i / 256 = a.val then f i + sign.val * g (256 * b.val + i % 256) else f i ⦄ := by
  have big := usize_big; have sy := syl_val
  unfold maps.add_run maps.add_run_loop
  refine spec_bind (Usize.mul_spec (by rw [sy]; omega)) fun i e1 => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i1 e2 => ?_
  replace e2 : i1.val = a.val + 1 := by simpa using e2
  refine spec_bind (Usize.mul_spec (by rw [sy]; omega)) fun i2 e3 => ?_
  rw [sy] at e1 e3
  refine spec_bind (ho.run (m := 256) (by omega) (by omega)) ?_
  rintro ⟨u, back⟩ ⟨hu, hback⟩
  dsimp only at hu hback
  refine spec_bind (Usize.mul_spec (by rw [sy]; omega)) fun i3 e4 => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i4 e5 => ?_
  replace e5 : i4.val = b.val + 1 := by simpa using e5
  refine spec_bind (Usize.mul_spec (by rw [sy]; omega)) fun i5 e6 => ?_
  rw [sy] at e4 e6
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i3, i5⟩ x (by scalar_tac)
    (by have := hx.1; scalar_tac)) fun w hw => ?_
  have hw : Each IsInt w.val 256 fun j => g (i3.val + j) := by
    rw [hw.1]; dsimp only; rw [show i5.val = i3.val + 256 by omega]; exact hx.slice (by omega)
  refine spec_bind (Pₘ := fun r => Each IsInt r.val 256 fun j => f (i.val + j) + sign.val * g (i3.val + j)) ?_ fun r hr => ?_
  · refine range_loop _ 256 (fun k (s : Slice I64) => Each IsInt s.val 256 fun j =>
      if j < k then f (i.val + j) + sign.val * g (i3.val + j) else f (i.val + j)) _ _ _ sy (by simp) (by simpa) ?_ ?_
    · intro j it it' s hj e h1
      simp only [maps.add_run_loop.body, e, bind_tc_ok]
      refine spec_bind (h1.read hj) fun p hp => ?_
      refine spec_bind (hw.read hj) fun q hq => ?_
      simp only [IsInt, lt_irrefl, if_false] at hp hq
      have b1 := bf j hj; have b2 := bg (i3.val + j.val) (by omega)
      have b3 : |sign.val * q.val| ≤ 2 ^ 51 := by rw [abs_mul, hs, one_mul, hq]; exact b2
      have em := wmul sign q (by omega)
      rw [← e1, ← hp] at b1
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (h1.write hj ?_ fun i _ c => if_congr (by omega) rfl rfl) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
      rw [IsInt, wadd _ _ (by rw [em]; have := abs_add_le p.val (sign.val * q.val); omega), em, hp, hq, if_pos (by omega)]
    · intro it s e h1
      simp only [maps.add_run_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i hi => if_pos hi⟩
  · refine (spec_ok _).2 ?_
    rw [hback]
    refine ho.setSlice (by omega) hr (fun j hj => ?_) fun j _ c => (if_neg (by omega)).symm
    rw [if_pos (by omega), e4, show (i.val + j) % 256 = j by omega]

/-- Paley's matrix, or its transpose. -/
def pal (tr : Bool) (a b : ℕ) : ℤ := if tr then paley b a else paley a b
theorem pal_abs (tr a b) : |pal tr a b| = 1 := by unfold pal; split <;> exact paley_abs ..
attribute [local irreducible] pal paley syl
variable [X : Ext]
theorem row_spec {out held : alloc.vec.Vec I64} (ho : Each IsInt out.val 11264 f) (hx : Each IsInt held.val 11264 g) {a : Usize}
    (ha : a.val < 44) (zero : ∀ i, i / 256 = a.val → f i = 0) (bg : ∀ i < 11264, |g i| ≤ 2 ^ 51) (tr : Bool) :
    maps.hadamard_loop1_loop0 ⟨0#usize, moulin_core.hadamard.PALEY⟩ tr held out a ⦃ r => r.1 = tr ∧ Each IsInt r.2.val 11264 fun i =>
      if i / 256 = a.val then ∑ b ∈ range 44, pal tr a b * g (256 * b + i % 256) else f i ⦄ := by
  unfold maps.hadamard_loop1_loop0
  refine range_loop _ 44 (fun k (s : Bool × alloc.vec.Vec I64) => s.1 = tr ∧ Each IsInt s.2.val 11264 fun i =>
    if i / 256 = a.val then ∑ b ∈ range k, pal tr a b * g (256 * b + i % 256) else f i) _ _ _ paley_val (by simp)
    ⟨rfl, ho.congr fun i _ => by split <;> simp [*]⟩ ?_ ?_
  · rintro b it it' ⟨tr, o⟩ hb e ⟨rfl, h1⟩
    have last {s : I64} (hs : s.val = pal tr a b) : maps.add_run o.slice a s held.deref b ⦃ r => Each IsInt r.val 11264 fun i =>
        if i / 256 = a.val then ∑ b ∈ range (b.val + 1), pal tr a b * g (256 * b + i % 256) else f i ⦄ := by
      refine spec_mono (add_run_spec (out := o.slice) (x := held.deref) h1 (by rwa [show held.deref.val = held.val by simp]) ha hb (by rw [hs]; exact pal_abs _ _ _) (fun i hi => ?_) bg) fun r hr => hr.congr fun i _ => ?_
      · rw [if_pos (by omega)]
        refine (signed_le (B := 2 ^ 51) (pal_abs _ _) fun c _ => bg _ (by omega)).trans ?_
        have : (b.val : ℤ) ≤ 44 := by omega
        omega
      · split
        · rw [sum_range_succ, hs]
        · rfl
    have sign {c d : Usize} (hc : c.val < 44) (hd : d.val < 44) {β : Type} {k : I64 → Result β} {post}
        (h : ∀ s : I64, s.val = paley c d → k s ⦃ post ⦄) : (do
          let a1 ← moulin_core.hadamard.PAL
          let a2 ← Array.index_usize a1 c
          let i ← Array.index_usize a2 d
          k i) ⦃ post ⦄ := by
      refine spec_bind pal_spec fun t ht => ?_
      refine spec_bind (Array.index_usize_spec _ _ (by simpa)) fun r hr => ?_
      refine spec_bind (Array.index_usize_spec _ _ (by simpa)) fun s hs => h s ?_
      have := (ht c hc).2 d hd
      rwa [getElem!_pos t.val _ (by simpa), ← hr, getElem!_pos r.val _ (by simpa), ← hs] at this
    simp only [maps.hadamard_loop1_loop0.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
      Std.lift, alloc.vec.Vec.deref_mut, secret_deref]
    cases tr
    · exact sign ha hb fun s hs => spec_bind (last (by rw [hs]; unfold pal; rfl)) fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, hr⟩
    · exact sign hb ha fun s hs => spec_bind (last (by rw [hs]; unfold pal; rfl)) fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, hr⟩
  · rintro it ⟨_, o⟩ e ⟨h0, h1⟩
    simp only [maps.hadamard_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, h1⟩
theorem rows_spec {out held : alloc.vec.Vec I64} (ho : Each IsInt out.val 11264 0) (hx : Each IsInt held.val 11264 g)
    (bg : ∀ i < 11264, |g i| ≤ 2 ^ 51) (tr : Bool) :
    maps.hadamard_loop1 ⟨0#usize, moulin_core.hadamard.PALEY⟩ tr held out ⦃ r => Each IsInt r.val 11264 fun i =>
      ∑ b ∈ range 44, pal tr (i / 256) b * g (256 * b + i % 256) ⦄ := by
  unfold maps.hadamard_loop1
  refine range_loop _ 44 (fun k (s : Bool × alloc.vec.Vec I64) => s.1 = tr ∧ Each IsInt s.2.val 11264 fun i =>
    if i / 256 < k then ∑ b ∈ range 44, pal tr (i / 256) b * g (256 * b + i % 256) else 0) _ _ _ paley_val (by simp)
    ⟨rfl, ho.congr fun i _ => by simp⟩ ?_ ?_
  · rintro a it it' ⟨tr, o⟩ ha e ⟨rfl, h1⟩
    simp only [maps.hadamard_loop1.body, e, bind_tc_ok]
    refine spec_bind (row_spec h1 hx ha (fun i c => if_neg (by omega)) bg tr) ?_
    rintro ⟨_, r⟩ ⟨rfl, hr⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, hr.congr fun i _ => ?_⟩
    split
    · rename_i c; rw [if_pos (by omega), c]
    · exact if_congr (by omega) rfl rfl
  · rintro it ⟨_, o⟩ e ⟨-, h1⟩
    simp only [maps.hadamard_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i hi => if_pos (by omega)⟩
omit X in
theorem centre_spec {s : Slice U64} {y : ℕ → Fp} (h : Each Word s.val 11264 y) {held : alloc.vec.Vec I64}
    (hh : Each IsInt held.val 11264 0) {n : Usize} (hn : n.val = 11264) :
    maps.hadamard_loop0 ⟨0#usize, n⟩ s held ⦃ r => Each IsInt r.val 11264 fun i => (y i).valMinAbs ⦄ := by
  unfold maps.hadamard_loop0
  refine range_loop _ 11264 (fun k (v : alloc.vec.Vec I64) => Each IsInt v.val 11264 fun i =>
    if i < k then (y i).valMinAbs else 0) _ _ _ hn (by simp) (hh.congr fun i _ => by simp) ?_ ?_
  · intro i it it' v hi e h1
    simp only [maps.hadamard_loop0.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
      alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (h.read hi) fun a ha => ?_
    refine spec_bind (fp_centred ha) fun c hc => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v _ (hi.trans_eq h1.1.symm)) ?_
    rintro ⟨_, _⟩ ⟨-, rfl⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    exact h1.set (by simpa [IsInt] using hc) fun j _ c => if_congr (by omega) rfl rfl
  · intro it v e h1
    simp only [maps.hadamard_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i hi => if_pos hi⟩
omit X in
theorem back_spec {s : Slice U64} {y : ℕ → Fp} (h : Each Word s.val 11264 y) {out : alloc.vec.Vec I64}
    (ho : Each IsInt out.val 11264 f) (bf : ∀ i < 11264, |f i| ≤ 2 ^ 57) {n : Usize} (hn : n.val = 11264) :
    maps.hadamard_loop2 ⟨0#usize, n⟩ s out ⦃ r => Each Word r.val 11264 fun i => (f i : Fp) ⦄ := by
  unfold maps.hadamard_loop2
  refine range_loop _ 11264 (fun k (v : Slice U64) => Each Word v.val 11264 fun i =>
    if i < k then (f i : Fp) else y i) _ _ _ hn (by simp) (by simpa) ?_ ?_
  · intro i it it' v hi e h1
    simp only [maps.hadamard_loop2.body, e, bind_tc_ok, secret_deref, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec out _ (hi.trans_eq ho.1.symm)) fun a ha => ?_
    replace ha : a.val = f i := by have := ho.2 _ hi; rwa [getElem!_pos out.val _ (hi.trans_eq ho.1.symm), ← ha] at this
    refine spec_bind lift_spec fun l hl => ?_
    have b := abs_le.1 (bf _ hi)
    have ea := wadd a l (by rw [abs_lt]; omega)
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (fp_reduce _) fun r hr => ?_
    refine spec_bind (h1.write hi (hr.congr ?_) fun j _ c => if_congr (by omega) rfl rfl) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    have ec : (((IScalar.hcast .U64 (core.num.I64.wrapping_add a l)).val : ℕ) : ℤ) = f i + (Moulin.P : ℕ) * 2 ^ 15 := by
      rw [IScalar.hcast_val_eq, ea, ha, hl]; simp; omega
    rw [if_pos (by omega), ← Int.cast_natCast, ec]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · intro it v e h1
    simp only [maps.hadamard_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i hi => if_pos hi⟩
theorem hadamard_spec {s : Slice U64} {y : ℕ → Fp} (h : Each Word s.val 11264 y) (tr : Bool) :
    maps.hadamard s tr ⦃ r => Each Word r.val 11264 fun i =>
      ∑ b ∈ range 44, ∑ j ∈ range 256, ((pal tr (i / 256) b * syl (i % 256) j : ℤ) : Fp) * y (256 * b + j) ⦄ := by
  have zeros {v : alloc.vec.Vec I64} {n : Usize} (hn : n.val = 11264) (hv : v.val = List.replicate n.val 0#i64) :
      Each IsInt v.val 11264 0 := ⟨by rw [hv, List.length_replicate, hn], fun i hi => by
      rw [hv, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl⟩
  unfold maps.hadamard
  refine spec_bind order_spec fun n hn => ?_
  simp only [massert, show s.len = n from UScalar.eq_of_val_eq (by simp [h.1, hn]), if_true, bind_tc_ok, secret_new,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind order_spec fun n1 hn1 => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  refine spec_bind order_spec fun n2 hn2 => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w hw => ?_
  refine spec_bind order_spec fun n3 hn3 => spec_bind (centre_spec h (zeros hn1 hv.1) hn3) fun c hc => ?_
  have small (i) : |(y i).valMinAbs| ≤ 2 ^ 43 := by
    have : _ ≤ 16476570255361 / 2 := ZMod.natAbs_valMinAbs_le (y i)
    rw [Int.abs_eq_natAbs]; omega
  refine spec_bind (sylvester_spec (x := c.slice) hc fun i _ => small i) fun m hm => ?_
  have mid (k) : |∑ j ∈ range 256, syl (k % 256) j * (y (256 * (k / 256) + j)).valMinAbs| ≤ 2 ^ 51 :=
    (signed_le (syl_abs _) fun j _ => small _).trans (by norm_num)
  refine spec_bind (rows_spec (held := ⟨m⟩) (zeros hn2 hw.1) hm (fun i _ => mid i) tr) fun o ho => ?_
  refine spec_bind order_spec fun n4 hn4 => spec_mono (back_spec h ho (fun i _ =>
    (signed_le (pal_abs _ _) fun b _ => mid _).trans (by norm_num)) hn4) fun r hr => hr.congr fun i _ => ?_
  push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, show (256 * b + i % 256) % 256 = i % 256 by omega, show (256 * b + i % 256) / 256 = b by omega]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
end Refine.MoulinUnaided.Prog.Maps
