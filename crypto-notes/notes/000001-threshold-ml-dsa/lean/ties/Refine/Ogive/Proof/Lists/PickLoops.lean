import Refine.Ogive.Proof.Bytes.Std
import Refine.AllLive.Proof.Piece
import Rust.Std.Spec
/-! # The loops of the late shift and of a pick -/
noncomputable section
namespace Refine.Ogive.Lists
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
variable [X : ogive.Ext] {φ : Fns}
open Refine.Mldsa (Red rq si norm1 IsMatrix)
open AllLive.Tie (int int_set fill_list vec_index slice_index fqs toVec_vq fqs_apply toRq_si)

omit X in
theorem sum_bits (y w : ℕ) : (∑ e ∈ Finset.range w, if y.testBit e then 2 ^ e else 0) = y % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ w) with h | h <;> simp [h]
omit X in
/-- Half-byte m of a string. -/
theorem field_half (b : Bytes) (m : ℕ) : field b (4 * m) 4 = (b.getD (m / 2) 0).val >>> (4 * (m % 2)) % 16 := by
  rw [show 16 = 2 ^ 4 from rfl, ← sum_bits]
  refine Finset.sum_congr rfl fun e he => ?_
  have := Finset.mem_range.1 he
  rw [bitAt, Nat.testBit_shiftRight, show (4 * m + e) / 8 = m / 2 by omega, show (4 * m + e) % 8 = 4 * (m % 2) + e by omega]
/-- The half-bytes below 9 among the first m. -/
def lowHalves (b : Bytes) (m : ℕ) : List ℕ := (upTo m fun m => field b (4 * m) 4).filter (· < 9)
omit X in
theorem lowHalves_succ (b : Bytes) (m : ℕ) :
    lowHalves b (m + 1) = lowHalves b m ++ if field b (4 * m) 4 < 9 then [field b (4 * m) 4] else [] := by
  simp only [lowHalves, upTo, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons,
    List.filter_nil, decide_eq_true_eq]
omit X in
theorem get_append_left {l k : List ℕ} {p : ℕ} (h : p < l.length) : (l ++ k)[p]! = l[p]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem five : params.L1 = 5#usize := by unfold params.L1; rfl
theorem six : params.K2 = 6#usize := by unfold params.K2; rfl

/-- What the loop of the shift holds after m half-bytes. -/
def Shifted (b : Bytes) (m : ℕ) (y : List SignedPoly) (n : ℕ) : Prop := n = min 1280 (lowHalves b m).length ∧ y.length = 5 ∧
  (∀ p < n, int y p = 4 - ((lowHalves b m)[p]! : ℤ)) ∧ ∀ p < 1280, -4 ≤ int y p ∧ int y p < 5
theorem shift_loop_spec (b : Array U8 1536#usize) (y : alloc.vec.Vec SignedPoly) (hy : y.val = List.replicate 5 (Array.repeat 256#usize 0#i32))
    (n : Usize) (hn : n.val = 3072) : list.shift_loop ⟨0#usize, n⟩ b y 0#usize ⦃ r => Shifted (bytes b.val) 3072 r.1.val r.2.val ⦄ := by
  unfold list.shift_loop
  refine index_loop _ (fun m (s : alloc.vec.Vec SignedPoly × Usize) => Shifted (bytes b.val) m s.1.val s.2.val) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [lowHalves, upTo], by simp [hy], fun p hp => by simp at hp, fun p hp => ?_⟩
    have : int y.val p = 0 := by
      rw [int, hy, AllLive.Tie.replicate_get _ _ _ (by omega), Array.repeat_val, AllLive.Tie.replicate_get _ _ _ (by simp; omega)]; rfl
    show -4 ≤ int y.val p ∧ int y.val p < 5
    omega
  · rintro m it it' ⟨y, a⟩ hm e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    unfold list.shift_loop.body
    simp only [e, bind_tc_ok, lift, five]
    step as ⟨i, hi⟩
    step as ⟨u, hu⟩
    rw [← getElem!_pos] at hu
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hv : (i4 &&& 15#u8).val = field (bytes b.val) (4 * m.val) 4 := by
      rw [field_half, AllLive.Tie.bytes_getD, Scalar.and_low (k := 4) rfl, hi4, hi3, hi2, hu, hi]; rfl
    generalize i4 &&& 15#u8 = v at hv
    have hs := lowHalves_succ (bytes b.val) m.val
    rw [← hv] at hs
    have keep (c : ¬ v.val < 9 ∨ ¬ a.val < 1280) : Shifted (bytes b.val) (m.val + 1) y.val a.val := by
      refine ⟨?_, h2, fun p hp => ?_, h4⟩
      · rw [hs, List.length_append]; split_ifs <;> simp <;> omega
      · rw [hs, get_append_left (by omega), h3 p hp]
    split
    · rename_i c9
      have c9 : v.val < 9 := by simpa using c9
      step as ⟨i5, hi5⟩
      split
      · rename_i c
        have c : a.val < 1280 := by scalar_tac
        step as ⟨i6, h6⟩
        step as ⟨x, hx⟩
        step as ⟨i7, hi7⟩
        step as ⟨p, back, hp, hback⟩
        step as ⟨i8, hi8⟩
        step as ⟨p', hp'⟩
        step as ⟨a', ha'⟩
        have l : (lowHalves (bytes b.val) m.val).length = a.val := by omega
        have ey (k : ℕ) : int (back p').val k = if k = a.val then x.val else int y.val k := by
          rw [hback, hp', hp, alloc.vec.Vec.set_val_eq, ← getElem!_pos, int_set _ _ _ _ (by omega) (by omega), hi7, hi8, Nat.div_add_mod]
        refine ⟨_, rfl, ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
        · show a'.val = _
          rw [hs, if_pos c9, List.length_append, l, ha']; simp; omega
        · show (back p').val.length = 5
          rw [hback]; simpa using h2
        · show int (back p').val k = _
          have hk : k < a.val + 1 := ha' ▸ hk
          rw [ey, hs, if_pos c9]
          split_ifs with ck
          · rw [ck, ← l, hx, h6]; simp
          · rw [get_append_left (by omega), h3 k (by omega)]
        · show -4 ≤ int (back p').val k ∧ int (back p').val k < 5
          rw [ey]
          split_ifs
          · omega
          · exact h4 k hk
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, keep (.inr (by scalar_tac))⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, keep (.inl (by simpa using c))⟩
  · rintro it it' ⟨y, a⟩ e h
    unfold list.shift_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩

theorem lift_loop_spec (y : alloc.vec.Vec SignedPoly) (hy : y.val.length = 5) (hb : In (-4) 5 y.val) (o : alloc.vec.Vec Poly)
    (ho : o.val.length = 5) : list.pick_loop0 ⟨0#usize, 5#usize⟩ y o ⦃ r => r.val.length = 5 ∧
      ∀ l < 5, Red r.val[l]! ∧ rq r.val[l]! = Fips204.toRq (si y.val[l]!) ⦄ := by
  unfold list.pick_loop0
  refine spec_mono (fill_list (fun s : alloc.vec.Vec Poly => s.val) _ (fun l (u : Poly) => Red u ∧ rq u = Fips204.toRq (si y.val[l]!))
    _ _ o (by simp) (by simp [ho]) ?_ ?_) fun r h => ⟨h.1.trans ho, fun l hl => h.2.1 l (by simp) hl⟩
  · intro l it it' s _ hl e ls _ _
    have hl' : l.val < 5 := hl
    unfold list.pick_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index y l (by omega)) fun c hc => ?_
    have : norm1 (si c) < q := (Refine.Mldsa.norm1_lt _ (by decide)).2 fun j => by
      have := hb c (hc ▸ (getElem!_pos y.val l.val (by omega) ▸ List.getElem_mem _)) j.val j.isLt
      rw [Fin.getElem_fin, Refine.Mldsa.si_getElem c j.val j.isLt]
      unfold Rime.Tie.co1 at this; unfold q; omega
    step as ⟨u, u1, u2⟩
    step as ⟨_, back, _, hback⟩
    exact ⟨_, u, u1, hc ▸ u2, by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [list.pick_loop0.body, e]
theorem add_loop_spec (w : Slice Poly) (hw : AllRed w.val 6) (t : alloc.vec.Vec Poly) (ht : AllRed t.val 6) (lt : t.val.length = 6) :
    list.pick_loop1 ⟨0#usize, 6#usize⟩ w t ⦃ r => IsImage r.val (fqs 6 w.val + fqs 6 t.val) ⦄ := by
  unfold list.pick_loop1
  refine spec_mono (fill_list (fun s : alloc.vec.Vec Poly => s.val) _ (fun l (u : Poly) => Red u ∧
    rq u = Vector.zipWith (· + ·) (rq t.val[l]!) (rq w.val[l]!)) _ _ t (by simp) (by simp [lt]) ?_ ?_) ?_
  · intro l it it' s _ hl e ls _ same
    have hl' : l.val < 6 := hl
    unfold list.pick_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨b, back, hb, hback⟩
    rw [← getElem!_pos, same _ (.inr le_rfl)] at hb
    refine spec_bind (slice_index w l (by have := hw.1; omega)) fun c hc => ?_
    refine spec_bind (Refine.Mldsa.add_assign_spec b c (hb ▸ ht.2 _ hl') (hc ▸ hw.2 _ hl')) fun u ⟨u1, u2⟩ => (spec_ok _).2 ?_
    exact ⟨back u, u, u1, by rw [u2, hc, hb], by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [list.pick_loop1.body, e]
  rintro r ⟨l2, k2, -⟩
  have l2 : r.val.length = 6 := l2.trans lt
  refine ⟨l2, ⟨l2.ge, fun l hl => (k2 l (by simp) hl).1⟩, funext fun i => ?_⟩
  have hi := i.isLt
  rw [fqs_apply, (k2 _ (by simp) (show i.val / 256 < 6 by omega)).2, Vector.getElem_zipWith, ← fqs_apply, ← fqs_apply, Pi.add_apply, add_comm]
end Refine.Ogive.Lists
