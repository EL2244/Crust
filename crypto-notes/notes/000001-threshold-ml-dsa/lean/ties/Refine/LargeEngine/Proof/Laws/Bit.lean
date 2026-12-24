import Refine.LargeEngine.Proof.Laws.Bit.Rows
import Refine.SeedEngine.Proof.Wire.Put
import Refine.SeedEngine.Proof.Wire.Take
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Wipe
/-! # Bits meet the laws -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnBit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof Turns
open large_engine.base.Bit.Insts

/-- The lanes from count on are cleared. -/
theorem trim (out : Slice U64) (count : Usize) (b : Bool) (hl : out.val.length = (count.val + 63) / 64) (hb : b = true ↔ count.val % 64 = 0) :
    (if b then ok out else do
      let i ← count % 64#usize
      let m ← base.mask i
      let k ← count / 64#usize
      let w ← Slice.index_usize out k
      let v ← lift (w &&& m)
      Slice.update out k v) ⦃ r => r.val.length = out.val.length ∧ ∀ i, bit r.val i = (decide (i < count.val) && bit out.val i) ⦄ := by
  split
  · refine (spec_ok _).2 ⟨rfl, fun i => ?_⟩
    have := hb.1 ‹_›
    by_cases c : i < count.val
    · simp [c]
    · rw [bit_past _ _ (by omega), Bool.and_false]
  · have : count.val % 64 ≠ 0 := fun c => ‹¬ _› (hb.2 c)
    step as ⟨i, hi⟩
    refine spec_bind (mask i (by omega) (by omega)) fun m hm => ?_
    step as ⟨k, hk⟩
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    simp only [lift, bind_tc_ok]
    refine spec_mono (slice_put _ _ _ (by omega)) fun r hr => ⟨by simp [hr], fun j => ?_⟩
    rw [hr, Copy.bit_set _ _ _ (by omega)]
    split
    · rename_i c
      rw [UScalar.val_and, hm, Nat.testBit_and, Nat.testBit_two_pow_sub_one, bit_eq, c, Bool.and_comm]
      congr 1; exact decide_eq_decide.2 (by omega)
    · by_cases c : j < count.val
      · simp [c]
      · rw [bit_past _ _ (by omega), Bool.and_false]
theorem listed {r : List U64} {count n : ℕ} (hl : r.length = (count + 63) / 64) (h : ∀ i, bit r i = (decide (i < count) && n.testBit i)) :
    Plane .Bit count r fun i => ((split 1 count n).getD i 0 : ℕ) := by
  refine plane hl (fun i hi => ?_) fun i hi => by rw [h, decide_eq_false (by omega), Bool.false_and]
  rw [h, decide_eq_true hi, Bool.true_and, val, Nat.toNat_testBit, Int.cast_natCast]
  simp [split, hi]

theorem fill (out : Slice U64) (count : Usize) (v s) (hl : out.val.length = wordsFor .Bit count.val) (hv : IsScalar .Bit v s) :
    Large_engineBaseBaseU64.fill out count v ⦃ r => Plane .Bit count.val r.val fun _ => s ⦄ := by
  rw [words_eq] at hl
  obtain ⟨h, e⟩ := scalar_is.1 hv
  unfold Large_engineBaseBaseU64.fill
  rw [lift, bind_tc_ok]
  refine spec_bind (spread _ (by rw [low]; omega)) fun m hm => ?_
  refine spec_bind (core.slice.Slice.fill.spec _ out _ ((spec_ok _).2 rfl)) fun y hy => ?_
  have ey : y.val = List.replicate out.val.length m := hy.2
  step as ⟨b, hb⟩
  refine spec_mono (trim y count b (by simp [ey, hl]) (by simp [hb])) fun r hr =>
    plane (by simp [hr.1, ey, hl]) (fun i hi => ?_) fun i hi => by rw [hr.2, decide_eq_false (by omega), Bool.false_and]
  rw [hr.2, decide_eq_true hi, Bool.true_and, bit_eq, ey, getElem!_pos _ _ (by simp; omega), List.getElem_replicate, hm _ (by omega), low,
    Nat.mod_eq_of_lt (by omega), e]
theorem words_of (out : Slice U64) (all : Slice (Array U8 8#usize)) (h : out.val.length ≤ all.val.length) :
    base.words_of out all ⦃ r => r.val.length = out.val.length ∧ ∀ k < out.val.length, (r.val[k]!).val = number (bytes (all.val[k]!).val) ⦄ := by
  unfold base.words_of base.words_of_loop
  refine spec_mono (slice_loop _ (fun k v => v.val = number (bytes (all.val[k]!).val)) 0 _ out (by simp) ?_ ?_)
    fun r h => ⟨h.1, fun i hi => by simpa only [Nat.zero_add] using h.2.1 i (by simpa using hi)⟩
  · intro i it it' w hi e h0 hw
    have hi : i.val < out.val.length := by simpa using hi
    simp only [base.words_of_loop.body, e, bind_tc_ok, lift, Nat.zero_add]
    refine spec_bind (slice_at _ _ (by omega)) ?_; rintro _ rfl
    exact spec_bind (slice_put _ _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨z, _, rfl, hz, u64_from_le _⟩
  · intro it it' y e
    simp only [base.words_of_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
theorem draw (W : Words64) (st s) (out : Slice U64) (count bits : Usize) (v s') (hs : From st s) (hc : count.val < 2 ^ 56)
    (hl : out.val.length = wordsFor .Bit count.val) (e : drawPlane .Bit bits.val count.val s = some (v, s')) :
    Large_engineBaseBaseU64.draw st out count bits ⦃ st' r => From st' s' ∧ Plane .Bit count.val r.val fun i => (v.getD i 0 : ℕ) ⦄ := by
  have M := Copy.usize_max W
  rw [words_eq] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  unfold Large_engineBaseBaseU64.draw
  step as ⟨n, hn⟩
  have hn : n.val = 8 * out.val.length := by simpa using hn
  step as ⟨z, hz⟩
  step as ⟨m, hm⟩
  have hm : m.val = (count.val + 7) / 8 := by simpa using hm
  have lz : z.val.length = n.val := by simp [hz]
  step as ⟨p, back, h1, h2, h3⟩
  have h2 : p.val.length = m.val := h2
  refine spec_bind (Refine.Mldsa.squeeze_spec st p hs) ?_
  rintro ⟨st', y⟩ ⟨ly, hy, hs'⟩
  rw [h2] at ly hy hs'
  have eb : (back y).val = y.val ++ List.replicate (n.val - m.val) 0#u8 := by
    rw [h3, hz]; simp [List.setSlice!, ly, show m.val ≤ n.val by omega]
  have lb : (back y).val.length = out.val.length * 8 := by simp [eb, ly]; omega
  have nb : number (bytes (back y).val) = number (Refine.Mldsa.read s.1 s.2 m.val) := by
    rw [eb, bytes_append, hy, ← number_zeros (Refine.Mldsa.read ..) (n.val - m.val)]; simp [bytes]; rfl
  obtain ⟨c, rest, ec, lc, hc⟩ := chunks 8#usize (by simp) (alloc.vec.Vec.deref (back y)) out.val.length (by simpa using lb)
  show (do let (s5, _) ← core.slice.Slice.as_chunks 8#usize (alloc.vec.Vec.deref (back y)); _) ⦃ _ ⦄
  simp only [ec, bind_tc_ok]
  refine spec_bind (words_of out c (by omega)) fun o ho => ?_
  step as ⟨b, hb⟩
  refine spec_bind (trim o count b (by omega) (by simp [hb])) fun r hr => ?_
  obtain ⟨_, ez⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩)
    (back y).val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, ez, bind_tc_ok]
  refine (spec_ok _).2 ⟨hm ▸ hs', listed (by omega) fun i => ?_⟩
  rw [hr.2]
  by_cases ci : i < count.val
  · rw [bit_eq, ho.2 _ (by omega), getElem!_pos _ _ (by omega), hc, deref_val, bytes_take, bytes_drop, Take.number_take, Take.number_drop, nb, hm,
      show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [show (8#usize).val = 8 from rfl]
    rw [decide_eq_true (p := i % 64 < _) (by omega), Bool.true_and, show i % 64 + 8 * (8 * (i / 64)) = i by omega]
  · simp [ci]
theorem low_bits (n count : ℕ) : Nat.ofDigits (2 ^ 1) ((List.range count).map fun i => (n.testBit i).toNat % 2 ^ 1) = n % 2 ^ count := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Nat.mod_pow_succ]
    simp [Nat.toNat_testBit]
theorem digit_low (n count i : ℕ) (h : 8 * (i + 1) ≤ count) : n % 2 ^ count / 256 ^ i % 256 = n / 256 ^ i % 256 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : j < 8
  · simp [show j + 8 * i < count by omega]
  · simp [c]
theorem encode (W : Words64) (out : alloc.vec.Vec U8) (x : Slice U64) (count bits : Usize) (hw : Width .Bit bits.val) (hc : count.val < 2 ^ 52)
    (ho : out.val.length < 2 ^ 60) (hl : count.val ≤ per .Bit * x.val.length) :
    Large_engineBaseBaseU64.encode out x count bits ⦃ r =>
      bytes r.val = bytes out.val ++ pack bits.val ((List.range count.val).map fun i => lane .Bit x.val i % 2 ^ bits.val) ⦄ := by
  have hw : bits.val = 1 := hw
  simp only [hw, pack, lane_eq, bit, low_bits, List.length_map, List.length_range, mul_one]
  unfold Large_engineBaseBaseU64.encode
  refine spec_bind (put_bits_spec W out x count ho hl (by omega)) fun o h => ?_
  step as ⟨b, hb⟩
  split
  · have : count.val % 8 = 0 := by simp_all
    rw [spec_ok, h]
    exact congrArg _ (Put.le_congr fun i hi => (digit_low _ _ _ (by omega)).symm)
  · have : count.val % 8 ≠ 0 := by simp_all
    obtain ⟨m, hm⟩ : ∃ m, (count.val + 7) / 8 = m + 1 := ⟨count.val / 8, by omega⟩
    have lo : o.val.length = out.val.length + (m + 1) := by simpa [hm] using congrArg List.length h
    step as ⟨last, hlast⟩
    have hlast : last.val = out.val.length + m := by simp at hlast; omega
    step as ⟨k, hk⟩
    refine spec_bind (mask k (by omega) (by omega)) fun w hw => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨u, back, hu, hb⟩
    have eo : o.val = o.val.take last.val ++ [u] := by
      rw [hu, List.take_append_getElem, List.take_of_length_le (by omega)]
    rw [hm, Put.le_add, ← List.append_assoc] at h
    rw [eo, bytes_append] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
    have eu : u.val = wide x.val / 256 ^ m % 256 := by simpa [le] using congrArg (fun l => (l.getD 0 0).val) h2
    have es : (back (u &&& UScalar.cast .U8 w)).val = o.val.take last.val ++ [u &&& UScalar.cast .U8 w] := by
      rw [hb]; simp [List.set_eq_take_append_cons_drop, show last.val < o.val.length by omega, List.drop_of_length_le (show o.val.length ≤ last.val + 1 by omega)]
    rw [es, bytes_append, h1, hm, Put.le_push m _ (u &&& UScalar.cast .U8 w), List.append_assoc]
    · exact congrArg _ (congrArg (· ++ _) (Put.le_congr fun i hi => (digit_low _ _ _ (by omega)).symm))
    · refine Nat.eq_of_testBit_eq fun j => ?_
      rw [UScalar.val_and, eu, Put.low_byte, hw]
      simp only [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_two_pow_sub_one]
      rw [show decide (j + 8 * m < count.val) = decide (j < k.val) from decide_eq_decide.2 (by omega)]
      cases decide (j < 8) <;> simp [Bool.and_comm]
theorem decode (W : Words64) (b : Slice U8) (out : Slice U64) (count bits : Usize) (hw : Width .Bit bits.val) (hc : count.val < 2 ^ 52)
    (hl : out.val.length = wordsFor .Bit count.val) : Large_engineBaseBaseU64.decode b out count bits ⦃ r out' =>
      out'.val.length = out.val.length ∧ Matches (fun _ v => Plane .Bit count.val out'.val fun i => (v.getD i 0 : ℕ)) r
        (orElse .Malformed (planeOf .Bit bits.val count.val (bytes b.val))) ⦄ := by
  have hw : bits.val = 1 := hw
  have key : planeOf .Bit bits.val count.val (bytes b.val) = (unpackBits count.val (bytes b.val)).map (split 1 count.val) := by
    simp only [planeOf, hw, unpack, unpackBits, mul_one, one_mul]
    split <;> rfl
  rw [words_eq] at hl
  unfold Large_engineBaseBaseU64.decode
  refine spec_bind (take_bits_spec W b count (by omega)) fun r hr => ?_
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, n, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨rfl, Take.refuse (by rw [key, e]; rfl)⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have lv := hv.1
    obtain ⟨_, ez⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) v.val
    simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, ez, bind_tc_ok]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ out _ (by simp [lv, hl])) fun y hy => (spec_ok _).2 ?_
    have ey : y.val = v.val := by simp [hy]
    refine ⟨by rw [ey, lv, hl], Take.accept (by rw [key, e]; rfl) (listed (by rw [ey, lv]) fun i => ?_)⟩
    rw [ey, bit, hv.2]
    by_cases c : i < count.val
    · simp [c]
    · have : n < 2 ^ count.val := by
        unfold unpackBits at e
        split at e
        · rename_i h; cases e; exact h.2
        · cases e
      rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), Bool.and_false]

theorem same {l : List U64} {f : ℕ → R} (e : ∀ i, f i = see .Bit l i) : Became .Bit l l f := ⟨rfl, reduced l, fun i _ => (e i).symm⟩

theorem laws (W : Words64) : Laws Large_engineBaseBaseU64 .Bit where
  words64 := W
  kind := rfl
  ring := by unfold Large_engineBaseBaseU64 Large_engineBaseBaseU64.RING; rfl
  block := (spec_ok _).2 (by unfold Large_engineBaseBaseU64.BLOCK; rfl)
  zero := (spec_ok _).2 rfl
  clone _ := rfl
  words n := spec_mono (core.num.Usize.div_ceil_spec n 64#usize (by simp)) fun r h => by rw [words_eq]; simpa using h
  add _ := add
  neg _ := neg
  mul _ := mul
  unit _ := unit
  inverse _ := inverse
  of a _ := of a
  minus := neg 1#u64 1 ⟨le_refl 1, rfl⟩
  huge h := nomatch h
  add_scaled out x a s h _ _ := add_scaled out x a s h
  add_product out x y h h' _ _ _ := add_product out x y h h'
  add_rows out x a b f g cols _ ho hl ha hb _ _ := add_rows out x a b f g cols ho hl ha hb
  add_high out x a b cols _ _ _ _ _ _ := (spec_ok _).2 (same fun i => by simp [above])
  high x i _ := (spec_ok _).2 (Nat.div_eq_of_lt (lt_trans (reduced _ _) (by decide))).symm
  put_high x i v _ _ := (spec_ok _).2 (same fun i => by simp [above])
  fill := fill
  add_lanes out x a b len h1 h2 c1 c2 _ _ := add_lanes W out x a b len h1 h2 c1 c2
  word _ x i h := spec_mono (slice_at x i h) fun _ e => by rw [e, nats_getD]
  add_bits _ out x a b len := add_lanes W out x a b len
  get := get
  put x i v h := spec_mono (put x i v h) fun _ h => ⟨h.1, fun _ _ => h⟩
  draw st s out count bits v s' hs _ := draw W st s out count bits v s' hs
  encode out x count bits hw hc ho hl _ := encode W out x count bits hw hc ho hl
  decode := decode W

end Refine.LargeEngine.Proof.OnBit

namespace Refine.LargeEngine.Proof
open Aeneas.Std.WP large_engine Refine.SeedEngine
theorem held_bit (W : Words64) : HeldLaws onBit .Bit where
  toLaws := OnBit.laws W
  hold x := (spec_ok _).2 ⟨rfl, fun _ => Iff.rfl⟩
  view d := by
    cases d
    case Bit x =>
      refine (spec_ok _).2 ⟨rfl, fun v => ⟨fun h => ?_, fun ⟨g, e, h⟩ => e ▸ h⟩⟩
      rcases v with _ | ⟨_ | _ | _ | _ | _, g⟩ <;> first | exact ⟨g, rfl, h⟩ | exact h.elim
    all_goals exact (spec_ok _).2 fun _ h => h
end Refine.LargeEngine.Proof
