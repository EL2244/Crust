import Refine.LargeEngine.Proof.Laws.WordBytes
import Refine.LargeEngine.Proof.Laws.SmallSums
/-! # The ring modulo 2^32 meets the laws -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Refine.SeedEngine Refine.SeedEngine.Proof OnWords
open base.Small.Insts.Large_engineBaseBaseU32
open Refine.Mldsa (read)

namespace OnSmall
theorem narrow {x : U64} {n w : ℕ} (h : x.val = n % 2 ^ w) (hw : w ≤ 32) : (UScalar.cast .U32 x).val = n % 2 ^ w := by
  rw [UScalar.cast_val_eq, h]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) hw))
theorem masked {x : U32} {m : U64} {w : ℕ} (hm : m.val = 2 ^ w - 1) : (UScalar.cast .U64 x &&& m).val = x.val % 2 ^ w := by
  rw [Scalar.and_low hm]; simp

variable (W : Words64)
include W
theorem decode_spec (b : Slice U8) (out : Slice U32) (count bits : Usize) (hw : 1 ≤ bits.val ∧ bits.val ≤ 32) (hc : count.val < 2 ^ 52)
    (ho : out.val.length = count.val) : decode b out count bits ⦃ r out' => out'.val.length = out.val.length ∧
      Matches (fun _ v => Plane .Small count.val out'.val fun i => (v.getD i 0 : ℕ)) r
        (orElse .Malformed (unpack bits.val count.val (bytes b.val))) ⦄ := by
  unfold decode decode_loop0
  step with size_spec W count bits hc (by omega) as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 ⟨rfl, Take.refuse (if_neg fun c => by have := c.1; simp only [bytes_length] at this; scalar_tac)⟩
  have hl : b.val.length = (count.val * bits.val + 7) / 8 := by rw [← hn]; scalar_tac
  apply spec_bind (index_loop _ (fun i (s : Slice U32 × U128 × Usize × Usize) => s.1.val.length = count.val ∧
    (∀ j < i, num s.1.val j = number (bytes b.val) / 2 ^ (bits.val * j) % 2 ^ bits.val) ∧ s.2.2.1.val < 8 ∧
    8 * s.2.2.2.val = bits.val * i + s.2.2.1.val ∧ s.2.1.val = number (bytes b.val) / 2 ^ (bits.val * i) % 2 ^ s.2.2.1.val)
    (fun (r : Slice U32 × U128) => r.1.val.length = count.val ∧ (∀ j < count.val, num r.1.val j = number (bytes b.val) / 2 ^ (bits.val * j) % 2 ^ bits.val) ∧
      (r.2.val = 0 ↔ number (bytes b.val) < 2 ^ (bits.val * count.val))) _ _ _ (by simp) ⟨ho, by simp, by simp, by simp, by simp [Nat.mod_one]⟩ ?_ ?_)
  · rintro ⟨o, x⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    change (if _ then _ else _) ⦃ _ ⦄
    split
    · refine (spec_ok _).2 ⟨h1.trans ho.symm, Take.accept (if_pos ⟨by simpa using hl, h3.1 (by scalar_tac)⟩) (small.plane h1 fun i hi => ?_)⟩
      rw [small.see_eq, h2 i hi, Int.cast_natCast]; exact congrArg _ (by simp [split, hi])
    · exact (spec_ok _).2 ⟨h1.trans ho.symm, Take.refuse (if_neg fun c => by have := h3.2 c.2; scalar_tac)⟩
  · rintro i it it' ⟨o, x, u, c⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [decode_loop0.body, e, bind_tc_ok, lift]
    have hk : bits.val * i.val + bits.val ≤ count.val * bits.val := by nlinarith
    step with (show decode_loop0_loop0 b bits x u c ⦃ _ ⦄ from gather_spec W b bits x u c (bits.val * i.val) (by omega) h3 h4 (by omega) h5)
      as ⟨x1, u1, c1, f1, f2, f3, f4⟩
    step with Numbers.mask_spec bits hw.1 (by omega) as ⟨m, hm⟩
    step as ⟨o1, ho1⟩
    step as ⟨x2, hx2⟩
    step as ⟨u2, hu2⟩
    refine ⟨_, rfl, by simp [ho1, h1], fun j hj => ?_, by dsimp only; omega, by dsimp only; rw [mul_add]; omega, ?_⟩
    · rw [ho1, Slice.set_val_eq, num_set (by omega)]
      split
      · rename_i c; rw [c, narrow (taken (by omega) f1 f4 hm) hw.2]
      · exact h2 j (by omega)
    · dsimp only
      rw [hx2, f4, kept _ _ f1, hu2]
  · rintro it it' ⟨o, x, u, c⟩ e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [decode_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, ?_⟩
    rw [h5, spent _ (by rw [mul_comm count.val] at hl; omega)]
theorem encode_spec (out : alloc.vec.Vec U8) (x : Slice U32) (count bits : Usize) (hw : 1 ≤ bits.val ∧ bits.val ≤ 32) (hc : count.val < 2 ^ 52)
    (ho : out.val.length < 2 ^ 60) (hx : count.val ≤ x.val.length) : encode out x count bits ⦃ r =>
      bytes r.val = bytes out.val ++ pack bits.val ((List.range count.val).map fun i => num x.val i % 2 ^ bits.val) ⦄ := by
  have M := Take.usize_max W
  have hT : ∀ k ≤ count.val, bits.val * k ≤ 64 * 2 ^ 52 := fun k hk => Nat.mul_le_mul (by omega) (by omega)
  unfold encode encode_loop0
  step with size_spec W count bits hc (by omega) as ⟨n, hn⟩
  have := hT _ le_rfl
  rw [mul_comm] at hn
  step as ⟨o, ho'⟩
  subst ho'
  apply spec_bind (index_loop _ (fun k r => Pending (bytes o.val) (packed bits.val (num x.val) k) (bits.val * k) r ∧ r.2.2.val < 8)
    (fun r => Pending (bytes o.val) (packed bits.val (num x.val) count.val) (bits.val * count.val) r ∧ r.2.2.val < 8) _ _ _ (by simp)
    ⟨⟨0, by simp [le], by simp [packed], by simp⟩, by simp⟩ ?_ ?_)
  · rintro ⟨o1, y, k⟩ ⟨h1, h2⟩
    rw [pack_eq]
    exact h1.last W h2 (by rw [bytes_length]; omega)
  · rintro i it it' ⟨o1, y, k⟩ hi e ⟨h1, h2⟩
    dsimp only at h2
    simp only [encode_loop0.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step with Numbers.mask_spec bits hw.1 (by omega) as ⟨m, hm⟩
    step as ⟨z, hz⟩
    step as ⟨k1, hk1⟩
    rw [U64.cast_U128_val_eq, masked hm, num_get hv] at hz
    have := hT (i.val + 1) hi
    have h3 := h1.add h2 (packed_lt ..) ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) hz hk1
    rw [← packed_succ, ← mul_add_one] at h3
    step with (show encode_loop0_loop0 o1 _ k1 ⦃ _ ⦄ from flush_spec W o1 _ k1 (by rw [bytes_length]; omega) h3) as ⟨r, y', k', h4, h5⟩
    exact ⟨_, rfl, h4, h5⟩
  · rintro it it' ⟨o1, y, k⟩ e h
    simp only [encode_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem draw_spec (st s) (out : Slice U32) (count bits : Usize) (hs : From st s) (hw : 1 ≤ bits.val ∧ bits.val ≤ 32) (hc : count.val < 2 ^ 56)
    (ho : out.val.length = count.val) : draw st out count bits ⦃ st' r => From st' (s.1, s.2 + (bits.val + 7) / 8 * count.val) ∧
      Plane .Small count.val r.val fun i => (((List.range count.val).map fun i =>
        number (read s.1 (s.2 + (bits.val + 7) / 8 * i) ((bits.val + 7) / 8)) % 2 ^ bits.val).getD i 0 : ℕ) ⦄ := by
  have M := Take.usize_max W
  unfold draw draw_loop
  step as ⟨m, hm⟩
  have hm : (bits.val + 7) / 8 = m.val := hm.symm
  have hT : m.val * count.val ≤ 8 * 2 ^ 56 := Nat.mul_le_mul (by omega) hc.le
  rw [hm]
  step as ⟨n, hn⟩
  step as ⟨n1, hn1⟩
  step as ⟨z, hz, hz'⟩
  step as ⟨n2, hn2⟩
  step as ⟨t, back, ht, ht', hb⟩
  step with Refine.Mldsa.squeeze_spec st t hs as ⟨st', y, h1, h2, h3⟩
  have ht' : t.val.length = m.val * count.val := ht'.trans hn2
  rw [ht'] at h2 h3
  have hl : (back y).val.length = m.val * count.val + 8 := by rw [hb, List.length_setSlice!]; scalar_tac
  apply spec_bind (small.fill_loop _ out count (fun i => number (read s.1 (s.2 + m.val * i) m.val) % 2 ^ bits.val) ho ?_ ?_)
  · intro r hr
    step with wipe
    exact ⟨h3, hr⟩
  · intro i it it' o hi e ho
    have hk : m.val * i.val + m.val ≤ m.val * count.val := by nlinarith
    simp only [draw_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨c, hc⟩
    step as ⟨u, hu, hu'⟩
    step as ⟨u1, hu1⟩
    step with Numbers.mask_spec bits hw.1 (by omega) as ⟨k, hk'⟩
    step as ⟨o1, ho1⟩
    refine ⟨_, by rw [ho1], narrow ?_ hw.2⟩
    rw [Scalar.and_low hk', u64_from_le, hu1, Array.from_slice_val _ _ (by scalar_tac), hu, hb, ha]
    exact OnWords.drawn h2 (by scalar_tac) hk (by omega) (by omega) (by omega)
  · intro it it' o e
    simp [draw_loop.body, e]
end OnSmall

open OnSmall in
theorem held_small (W : Words64) : HeldLaws onSmall .Small where
  words64 := W
  kind := rfl
  ring := by simp [RING]
  block := (spec_ok _).2 (by simp [BLOCK, blockOf])
  zero := (spec_ok _).2 rfl
  clone _ := rfl
  words n := (spec_ok _).2 (small.words n.val).symm
  add _ _ _ _ _ ha hb := (spec_ok _).2 (plainSmall.add ha hb)
  neg _ _ _ ha := plainSmall.neg ha
  mul _ _ _ _ _ ha hb := (spec_ok _).2 (plainSmall.mul ha hb)
  unit _ _ _ ha := plainSmall.unit ha
  inverse _ _ _ ha := plainSmall.inverse (by simp) ha
  of _ _ := (spec_ok _).2 ⟨trivial, rfl⟩
  minus := plainSmall.neg plainSmall.one
  huge h := nomatch h
  add_scaled out x a s h _ _ ha := add_scaled_spec out x a s h ha
  add_product out x y h h' _ _ _ := add_product_spec out x y h h'
  add_rows out x a b f g cols _ ho hx ha hb _ _ hf hg := add_rows_spec out x a b f g cols ho hx ha hb hf hg
  add_high out _ _ _ _ _ _ _ _ _ _ := (spec_ok _).2 (small.became rfl fun _ _ => by simp [above])
  high x i _ := (spec_ok _).2 (Nat.div_eq_of_lt ((num_lt x.val i.val).trans_le (by decide))).symm
  put_high _ _ _ _ _ := (spec_ok _).2 (small.became rfl fun _ _ => by simp [above])
  fill out count v s h hv := fill_spec out count v s (h.trans (small.words _)) hv
  add_lanes out x a b len ha hb _ _ _ _ := add_lanes_spec out x a b len (by simpa [per] using ha) (by simpa [per] using hb)
  word h := nomatch h
  add_bits h := nomatch h
  get x i h := get_spec x i (by simpa [per] using h)
  put x i v h := spec_mono (put_spec x i v (by simpa [per] using h)) fun _ h => ⟨h.1, fun _ _ => h⟩
  draw st s out count bits _ _ hs hw hc ho e := by cases e; exact draw_spec W st s out count bits hs hw hc (ho.trans (small.words _))
  encode out x count bits hw hc ho hx _ := encode_spec W out x count bits hw hc ho (by simpa [per] using hx)
  decode b out count bits hw hc ho := decode_spec W b out count bits hw hc (ho.trans (small.words _))
  hold _ := (spec_ok _).2 ⟨rfl, fun _ => Iff.rfl⟩
  view d := by
    cases d <;> refine (spec_ok _).2 ?_
    case Small x =>
      refine ⟨rfl, fun v => ⟨fun h => ?_, fun ⟨g, e, h⟩ => e ▸ h⟩⟩
      rcases v with _ | ⟨_ | _ | _ | _ | _, g⟩ <;> first | exact h.elim | exact ⟨g, rfl, h⟩
    all_goals exact fun _ h => h

end Refine.LargeEngine.Proof
