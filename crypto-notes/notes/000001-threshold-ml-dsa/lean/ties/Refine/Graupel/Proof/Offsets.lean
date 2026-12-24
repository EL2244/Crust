import Refine.Graupel.Proof.Filters
import Common.Tools.RingRot
/-! # The offsets and their scores -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)
namespace Picking

@[step] theorem Q_spec : fips.Q ⦃ r => r.val = 8380417 ⦄ := by
  unfold fips.Q mldsa.ring.Q; simp only [WP.spec_ok]; rfl
@[step] theorem ROUNDED_spec : pick.ROUNDED ⦃ r => r.val = 16384 ⦄ := by unfold pick.ROUNDED; step*
@[step] theorem RECIPROCAL_spec : pick.RECIPROCAL ⦃ r => r.val = 550293143937 ⦄ := by
  unfold pick.RECIPROCAL; step*
@[step] theorem MASK_spec : pick.MASK ⦃ r => r.val = 16383 ⦄ := by unfold pick.MASK; step*
@[step] theorem ROWS_spec : pick.ROWS ⦃ r => r.val = 6 ⦄ := by unfold pick.ROWS; rw [N_eq]; step*
@[step] theorem RANGE_spec : pick.RANGE ⦃ r => r.val = 1024 ⦄ := by unfold pick.RANGE; step*
@[step] theorem HALF_spec : pick.HALF ⦃ r => r.val = 512 ⦄ := by unfold pick.HALF; step*
@[step] theorem FREE_spec : pick.FREE ⦃ r => r.val = 390 ⦄ := by unfold pick.FREE; step*
@[step] theorem OFFSETS_spec : pick.OFFSETS ⦃ r => r.val = 8192 ⦄ := by
  unfold pick.OFFSETS
  have := System.Platform.numBits_eq
  step*
  · rcases this with h | h <;> simp [h]
  · rw [r_post]; simp only [Usize.size, Usize.numBits]; rcases this with h | h <;> simp [h]


theorem sz16 : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; rfl
theorem sz32 : UScalar.size .U32 = 4294967296 := by rw [UScalar.size_def]; rfl
theorem sz64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
theorem sz128 : UScalar.size .U128 = 340282366920938463463374607431768211456 := by rw [UScalar.size_def]; rfl
theorem div_recip (n : ℕ) (h : n < 274700000000) : n * 550293143937 / 9223372036854775808 = n / 16760834 := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 16760834 ∧ n = 16760834 * t + r :=
    ⟨n / 16760834, n % 16760834, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  rw [show (16760834 * t + r) / 16760834 = t by omega]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)
theorem add16 (a b : U16) : (core.num.U16.wrapping_add a b).val = (a.val + b.val) % 65536 := by
  rw [core.num.U16.wrapping_add_val_eq, sz16]
theorem sub16 (a b : U16) (h : b.val ≤ a.val) : (core.num.U16.wrapping_sub a b).val = a.val - b.val := by
  have : a.val < 65536 := by scalar_tac
  rw [core.num.U16.wrapping_sub_val_eq, sz16]; omega
theorem and_mask {ty : UScalarTy} (a b : UScalar ty) (k : ℕ) (h : b.val = 2 ^ k - 1) : (a &&& b).val = a.val % 2 ^ k := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem round_w_holds (w : U64) (h : w.val < q) :
    pick.round_w w ⦃ r => r.val = (2 ^ 15 * w.val + q) / (2 * q) % 2 ^ 14 ⦄ := by
  have hq : q = 8380417 := rfl
  rw [hq] at h ⊢
  unfold pick.round_w
  step*
  have e1 : i.val = 32768 * w.val := by
    rw [i_post, Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by scalar_tac)]; omega
  have e2 : n.val = 32768 * w.val + 8380417 := by
    rw [n_post, core.num.U64.wrapping_add_val_eq, e1, i1_post, sz64]; omega
  have e3 : i5.val = n.val * 550293143937 := by
    rw [i5_post, core.num.U128.wrapping_mul_val_eq, show i2.val = n.val by scalar_tac, show i4.val = 550293143937 by scalar_tac, sz128]
    omega
  rw [and_mask _ _ 14 i8_post, i7_post, UScalar.cast_val_eq, i6_post, e3, e2, Nat.shiftRight_eq_div_pow]
  show _ / 9223372036854775808 % 65536 % 16384 = (32768 * w.val + 8380417) / 16760834 % 16384
  rw [div_recip _ (by omega)]; omega

@[step] theorem cost_spec (p : U16) :
    pick.cost p ⦃ r => (r.val : ℤ) = max 0 ((122 : ℤ) - 512 + |((p.val + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2 ∧ r.val ≤ 14884 ⦄ := by
  unfold pick.cost
  step*
  have e1 : off.val = (p.val + 512) % 1024 := by
    rw [off_post, and_mask _ _ 10 (by omega), i1_post, add16, i_post]; omega
  rw [← e1]
  have hoff : off.val < 1024 := by omega
  have hfar : (if off < i4 then do
        let i5 ← pick.HALF
        Result.ok (core.num.U16.wrapping_sub i5 off)
      else do
        let i5 ← pick.HALF
        Result.ok (core.num.U16.wrapping_sub off i5)) ⦃ far => (far.val : ℤ) = |(off.val : ℤ) - 512| ∧ far.val ≤ 512 ⦄ := by
    split_ifs with h
    · step as ⟨t, ht⟩
      have : off.val < 512 := by scalar_tac
      rw [sub16 _ _ (by omega), abs_of_nonpos (by omega)]; omega
    · step as ⟨t, ht⟩
      have : 512 ≤ off.val := by scalar_tac
      rw [sub16 _ _ (by omega), abs_of_nonneg (by omega)]; omega
  step with hfar as ⟨far, h1, h2⟩
  step as ⟨fr, hfr⟩
  have hpast : (if far < fr then Result.ok 0#u16 else do
        let i6 ← pick.FREE
        Result.ok (core.num.U16.wrapping_sub far i6)) ⦃ past => past.val = far.val - 390 ⦄ := by
    split_ifs with h
    · simp only [WP.spec_ok]; scalar_tac
    · step as ⟨t, ht⟩
      rw [sub16 _ _ (by scalar_tac), ht]
  step with hpast as ⟨past, h3⟩
  step as ⟨s, hs⟩
  have hb : past.val * past.val ≤ 122 * 122 := Nat.mul_le_mul (by omega) (by omega)
  have e : (UScalar.cast .U32 s).val = past.val * past.val := by
    rw [show (UScalar.cast .U32 s).val = s.val by scalar_tac, hs, core.num.U16.wrapping_mul_val_eq, sz16]
    omega
  rw [e, ← h1, show max 0 ((122 : ℤ) - 512 + far.val) = past.val by omega]
  exact ⟨by push_cast; ring, hb⟩

/-- The rounding of one value. -/
def round1 (a : Fq) : ℕ := (round14 (fun _ => a) 0).val
theorem round1_eq (a : Fq) : round1 a = (2 ^ 15 * a.val + q) / (2 * q) % 2 ^ 14 := by
  simp only [round1, round14, roundTo, ZMod.val_natCast]
theorem round14_val (v : Vec 6 Fq) (i : Fin (6 * 256)) : (roundTo 14 v i).val = round1 (v i) := rfl

@[step] theorem turns_spec (a : Std.Array U32 256#usize) (v : Fin 256 → Fq) (ha : nats a.val = vals v) :
    pick.turns a ⦃ r => ∀ n < 768, r.val[n]!.val = round1 (if n / 256 = 1 then v (.ofNat 256 n) else -v (.ofNat 256 n)) ⦄ := by
  unfold pick.turns
  rw [N_eq]
  step as ⟨e, he⟩
  unfold pick.turns_loop
  refine spec_mono (fill_loop _ (fun n (x : U16) => x.val = round1 (if n / 256 = 1 then v (.ofNat 256 n) else -v (.ofNat 256 n)))
    _ _ _ (by scalar_tac) (by scalar_tac) ?_ ?_) fun r h k hk => h.1 k (by simp) (by scalar_tac)
  · rintro n it it' x - hn en - -
    simp only [pick.turns_loop.body, en, bind_tc_ok, N_eq]
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    step as ⟨y', hy'⟩
    step as ⟨d, hd⟩
    have ey : y'.val = (v (.ofNat 256 n.val)).val := by
      rw [show y'.val = y.val by scalar_tac, hy, get_bang, nats_get ha _ (by scalar_tac)]
      exact congrArg (fun k => (v k).val) (Fin.ext hi)
    have hlt : y'.val < 8380417 := ey ▸ ZMod.val_lt _
    have hx : (if d = 1#usize then Result.ok (it', y') else do
        let i3 ← if y' = 0#u64 then Result.ok y' else do
          let i4 ← fips.Q
          i4 - y'
        Result.ok (it', i3)) ⦃ r => r.1 = it' ∧
          r.2.val = (if n.val / 256 = 1 then v (.ofNat 256 n.val) else -v (.ofNat 256 n.val)).val ⦄ := by
      by_cases h : d = 1#usize
      · rw [if_pos h, if_pos (by scalar_tac)]; exact ⟨rfl, ey⟩
      · rw [if_neg h, if_neg (show ¬ n.val / 256 = 1 by scalar_tac), ZMod.neg_val, ← ey]
        by_cases h0 : y' = 0#u64
        · rw [if_pos h0, if_pos ((ZMod.val_eq_zero _).1 (by rw [← ey, h0]; rfl)), bind_tc_ok]; exact ⟨rfl, by rw [h0]; rfl⟩
        · rw [if_neg h0, if_neg (mt (ZMod.val_eq_zero _).2 (by rw [← ey]; scalar_tac))]
          step*
    step with hx as ⟨it2, x1, h1, h2⟩
    step with round_w_holds x1 (h2 ▸ ZMod.val_lt _) as ⟨u, hu⟩
    step as ⟨b, hb⟩
    exact ⟨u, by rw [hu, h2, round1_eq], by rw [hb, h1]⟩
  · rintro it it' x en
    simp only [pick.turns_loop.body, en, bind_tc_ok]
    step*

/-- Entry n of row k of the table of offsets. -/
def _root_.Refine.Graupel.Setting.turnAt (k n : ℕ) : ℕ :=
  let a := C.p.table.A (.ofNat 6 k) (.ofNat 5 (k / 6)) (.ofNat 256 n)
  round1 (if n / 256 = 1 then a else -a)
theorem holdsOffsets_iff (x : pick.Offsets) : C.HoldsOffsets x ↔
    x.entries.val.length = 12 ∧ ∀ k < 12, ∀ n < 768, (x.entries.val[k]!).val[n]!.val = C.turnAt k n := by
  refine and_congr_right fun hl => ⟨fun h k hk n hn => ?_, fun h c r => ?_⟩
  · obtain ⟨y, hy, e⟩ := h ⟨k / 6, by omega⟩ ⟨k % 6, by omega⟩
    simp only [show 6 * (k / 6) + k % 6 = k by omega, Option.mem_def] at hy
    rw [List.getElem!_of_getElem? hy]
    have := congrArg (·[n]?) e
    simp only [nats, List.getElem?_map, List.getElem?_ofFn, hn, dif_pos] at this
    rw [List.getElem?_eq_getElem (by scalar_tac), Option.map_some, Option.some.injEq, get_bang] at this
    rw [this, Setting.turnAt]
    rw [show Fin.ofNat 5 (k / 6) = Fin.castLE (by decide) (⟨k / 6, by omega⟩ : Fin 2) from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    rfl
  · refine ⟨x.entries.val[6 * c.val + r.val]'(by omega), List.getElem?_eq_getElem _, ?_⟩
    refine List.ext_getElem (by rw [Rust.nats_length, List.length_ofFn]; scalar_tac) fun n h1 h2 => ?_
    rw [List.length_ofFn] at h2
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rw [get_bang, get_bang, h _ (by omega) n h2, Setting.turnAt]
    rw [show Fin.ofNat 5 ((6 * c.val + r.val) / 6) = Fin.castLE (by decide) c from Fin.ext (by simp only [Fin.val_ofNat, Fin.val_castLE]; omega),
      show Fin.ofNat 6 (6 * c.val + r.val) = r from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
    rfl

theorem offsets_new_holds (k : fips.PublicKey) (hk : C.HoldsKey k) : pick.Offsets.new k ⦃ o => C.HoldsOffsets o ⦄ := by
  unfold pick.Offsets.new
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨e, he⟩
  have : pick.Offsets.new_loop ⟨0#usize, e⟩ k (alloc.vec.Vec.with_capacity (Std.Array U16 768#usize) i1) ⦃ l =>
      l.val.length = 12 ∧ ∀ k < 12, ∀ n < 768, (l.val[k]!).val[n]!.val = C.turnAt k n ⦄ := by
    unfold pick.Offsets.new_loop
    refine index_loop _ (fun m (l : alloc.vec.Vec (Std.Array U16 768#usize)) => l.val.length = m ∧
      ∀ k < m, ∀ n < 768, (l.val[k]!).val[n]!.val = C.turnAt k n) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
    · rintro m it it' l hm en ⟨h1, h2⟩
      have hm : m.val < 12 := by omega
      simp only [pick.Offsets.new_loop.body, en, bind_tc_ok]
      step as ⟨s, hs⟩; step as ⟨r, hr⟩; step as ⟨s', hs'⟩; step as ⟨c, hc⟩
      step with entry_spec C k r c (.ofNat 6 m.val) (.ofNat 5 (m.val / 6)) hk (by rw [hr, hs]; rfl)
        (by rw [hc, hs', Fin.val_ofNat]; omega) as ⟨a, ha⟩
      step with turns_spec a _ ha as ⟨t, ht⟩
      have := usize_big
      step as ⟨l', hl'⟩
      refine ⟨l', rfl, by rw [hl', List.length_append, h1]; rfl, fun j hj n hn => ?_⟩
      rw [hl']
      by_cases e : j = m.val
      · rw [get_push_eq _ _ (e.trans h1.symm), ht n hn, e]; rfl
      · rw [get_push_lt _ _ (by omega)]; exact h2 j (by omega) n hn
    · rintro it it' l en h
      simp only [pick.Offsets.new_loop.body, en, bind_tc_ok]
      exact ⟨l, rfl, by rwa [show e.val = 12 by omega] at h⟩
  step with this as ⟨l, h1, h2⟩
  exact (holdsOffsets_iff C _).2 ⟨h1, h2⟩

/-- Where the product with X^e starts in a row of the table. -/
def startAt (e : ℕ) : ℕ := if e < 256 then 256 - e else 768 - e
@[step] theorem pick_start_spec (e : Usize) (h : e.val < 512) : pick.start e ⦃ r => r.val = startAt e.val ⦄ := by
  unfold pick.start startAt
  rw [N_eq]
  split_ifs with h1 h2 h2
  · step*
  · scalar_tac
  · scalar_tac
  · step*
/-- Column c of A times X^e, rounded. -/
def _root_.Refine.Graupel.Setting.turned (c : Fin 5) (e : ℕ) : Rounded := roundTo 14 (rot (e : ZMod 512) (column C.p.table.A c))
theorem turnAt_eq (c : Fin 5) (hc : c.val < 2) {e : ℕ} (he : e < 512) (m : Fin (6 * 256)) :
    C.turnAt (6 * c.val + m.val / 256) (startAt e + m.val % 256) = (C.turned c e m).val := by
  have hm := m.isLt
  have hv : ((e : ZMod 512)).val = e := ZMod.val_cast_of_lt he
  rw [Setting.turned, round14_val, Negacyclic.rot_apply, Setting.turnAt]
  have e1 : column C.p.table.A c (Negacyclic.shiftE (e : ZMod 512) 6 m) = C.p.table.A (.ofNat 6 (6 * c.val + m.val / 256))
      (.ofNat 5 ((6 * c.val + m.val / 256) / 6)) (.ofNat 256 (startAt e + m.val % 256)) := by
    rw [column, Negacyclic.shiftE_divNat, Negacyclic.shiftE_apply]
    congr 1
    · exact Fin.ext (by simp only [Fin.val_ofNat, Fin.coe_divNat]; omega)
    · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
    · refine Fin.ext ?_
      simp only [finProdFinEquiv_apply_val, Fin.val_ofNat, Fin.coe_modNat, Fin.val_sub, hv, startAt]
      split_ifs <;> omega
  have e2 : Negacyclic.flip (e : ZMod 512) 6 m = true ↔ ¬ (startAt e + m.val % 256) / 256 = 1 := by
    simp only [Negacyclic.flip, hv, Fin.le_def, Fin.val_sub, Fin.coe_modNat, startAt, Bool.xor_iff_ne, ne_eq, decide_eq_decide]
    split_ifs <;> omega
  rw [e1]
  by_cases h : (startAt e + m.val % 256) / 256 = 1
  · rw [if_pos h, if_neg (fun x => e2.1 x h)]
  · rw [if_neg h, if_pos (e2.2 h)]

/-- The low 14 bits of the words are the vector w. -/
def Low (l : List U16) (w : Rounded) : Prop := l.length = 1536 ∧ ∀ m : Fin (6 * 256), l[m.val]!.val % 16384 = (w m).val
theorem low_of {l : List U16} {w : Rounded} (h : (nats l).map (· % 2 ^ 14) = vals w) : Low l w := by
  have hl : l.length = 1536 := by
    have := congrArg List.length h
    rwa [List.length_map, Rust.nats_length, vals, List.length_ofFn] at this
  refine ⟨hl, fun m => ?_⟩
  have := congrArg (·[m.val]?) h
  simp only [nats, vals, List.getElem?_map, List.getElem?_ofFn, m.isLt, dif_pos] at this
  rw [List.getElem?_eq_getElem (by omega), Option.map_some, Option.map_some, Option.some.injEq, get_bang] at this
  exact this
theorem val_add14 (a b : ZMod (2 ^ 14)) : (a + b).val = (a.val + b.val) % 16384 := ZMod.val_add a b

theorem added_spec (o : pick.Offsets) (w : Slice U16) (column e : Usize) (v : Rounded) (c : Fin 5) (ho : C.HoldsOffsets o)
    (hw : Low w.val v) (hc : column.val = c.val) (hc2 : c.val < 2) (he : e.val < 512) :
    pick.Offsets.added o w column e ⦃ r => Low r.val (v + C.turned c e.val) ⦄ := by
  obtain ⟨hl, ho⟩ := (holdsOffsets_iff C o).1 ho
  unfold pick.Offsets.added
  step as ⟨s, hs⟩; step as ⟨i, hi⟩; step as ⟨n, hn⟩
  unfold pick.Offsets.added_loop
  refine index_loop _ (fun k (l : alloc.vec.Vec U16) => l.val.length = k ∧
    ∀ m : Fin (6 * 256), m.val < k → l.val[m.val]!.val % 16384 = ((v + C.turned c e.val) m).val) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro m it it' l hm en ⟨h1, h2⟩
    have hm : m.val < 1536 := by omega
    have hwl := hw.1
    have hst : s.val ≤ 512 := by rw [hs, startAt]; split_ifs <;> omega
    have := usize_big
    simp only [pick.Offsets.added_loop.body, en, bind_tc_ok, N_eq]
    step as ⟨x, hx⟩; step as ⟨r, hr⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨l', hl'⟩
    refine ⟨l', rfl, by rw [hl', List.length_append, h1]; rfl, fun j hj => ?_⟩
    rw [hl']
    by_cases e' : j.val = m.val
    · rw [get_push_eq _ _ (e'.trans h1.symm), hz, add16, Pi.add_apply, val_add14, ← hw.2 j, ← turnAt_eq C c hc2 he j, e',
        ← ho _ (by omega) _ (by omega), hx, get_bang, hy, get_bang, ha, get_bang, hi6, hi5, hi4, hi3, hi2, hr, hs, hc]
      omega
    · rw [get_push_lt _ _ (by omega)]; exact h2 j (by omega)
  · rintro it it' l en ⟨h1, h2⟩
    simp only [pick.Offsets.added_loop.body, en, bind_tc_ok]
    exact ⟨l, rfl, h1.trans hn, fun m => h2 m (hn ▸ m.isLt)⟩

theorem offsetPoint_eq (w : Rounded) (k : Fin 8192) :
    offsetPoint C.p.table.A w k = w + C.turned 0 (k.val % 512) + C.turned 1 (k.val / 512) := by
  simp only [offsetPoint, Setting.turned, ZMod.natCast_mod]

theorem moved_spec (o : pick.Offsets) (w : Slice U16) (n : Usize) (v : Rounded) (k : Fin 8192) (ho : C.HoldsOffsets o)
    (hw : Low w.val v) (hn : n.val = k.val) : pick.Offsets.moved o w n ⦃ r => Low r.val (offsetPoint C.p.table.A v k) ⦄ := by
  unfold pick.Offsets.moved
  step as ⟨i, hi⟩
  step with added_spec C o w 0#usize i v 0 ho hw rfl (by decide) (by omega) as ⟨x, hx⟩
  step as ⟨j, hj⟩
  refine spec_mono (added_spec C o _ 1#usize j _ 1 ho (by rwa [Rust.deref_val]) rfl (by decide) (by omega)) fun r h => ?_
  rwa [offsetPoint_eq, ← hn, ← hi, ← hj]

theorem high_bits_spec (x : Slice U16) (v : Rounded) (hx : Low x.val v) :
    pick.high_bits x ⦃ r => IntsAre r.val fun i => ((roundedHigh v i).val : ℤ) ⦄ := by
  unfold pick.high_bits
  step as ⟨i, hi⟩; step as ⟨n, hn⟩
  unfold pick.high_bits_loop
  refine index_loop _ (fun k (l : alloc.vec.Vec I64) => l.val.length = k ∧
    ∀ m : Fin (6 * 256), m.val < k → l.val[m.val]!.val = ((roundedHigh v m).val : ℤ)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro m it it' l hm en ⟨h1, h2⟩
    have hm : m.val < 1536 := by omega
    have hwl := hx.1
    have := usize_big
    simp only [pick.high_bits_loop.body, en, bind_tc_ok]
    step as ⟨y, hy⟩; step as ⟨h, hh⟩; step as ⟨s, hs⟩; step as ⟨k, hk⟩; step as ⟨t, ht⟩; step as ⟨g, hg⟩
    step as ⟨d, hd⟩; step as ⟨z, hz⟩; step as ⟨l', hl'⟩
    refine ⟨l', rfl, by rw [hl', List.length_append, h1]; rfl, fun j hj => ?_⟩
    rw [hl']
    by_cases e' : j.val = m.val
    · have e1 := hx.2 j
      rw [e', ← get_bang _ _ (by omega), ← hy] at e1
      rw [and_mask _ _ 14 hk, hs, add16, hh] at ht
      rw [get_push_eq _ _ (e'.trans h1.symm), show z.val = d.val by
        rw [hz, UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact Int.bmod_eq_of_le (by omega) (by scalar_tac), hd, hg, ht, roundedHigh, ZMod.val_natCast,
        val_add14, ← e1, show (512 : ZMod (2 ^ 14)).val = 512 from rfl]
      omega
    · rw [get_push_lt _ _ (by omega)]; exact h2 j (by omega)
  · rintro it it' l en ⟨h1, h2⟩
    simp only [pick.high_bits_loop.body, en, bind_tc_ok]
    exact ⟨l, rfl, ints_of_get (h1.trans hn) fun m hm => h2 ⟨m, hm⟩ (hn ▸ hm)⟩

/-- What a value adds to the score. -/
def costOf (p : ℕ) : ℤ := max 0 ((122 : ℤ) - 512 + |((p + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2
theorem costOf_congr {p p' : ℕ} (h : p % 16384 = p' % 16384) : costOf p = costOf p' := by
  rw [costOf, costOf, show (p + 512) % 1024 = (p' + 512) % 1024 by omega]

@[step] theorem polynomial_score_spec (b t : Slice U16) (hb : b.length = 256) (ht : t.length = 256) :
    pick.polynomial_score b t ⦃ r => (r.val : ℤ) = ∑ n ∈ range 256, costOf (b.val[n]!.val + t.val[n]!.val) ∧
      r.val ≤ 14884 * 256 ⦄ := by
  unfold pick.polynomial_score pick.polynomial_score_loop
  rw [N_eq]
  refine index_loop _ (fun k (s : U32) => (s.val : ℤ) = ∑ n ∈ range k, costOf (b.val[n]!.val + t.val[n]!.val) ∧
    s.val ≤ 14884 * k) _ _ _ _ (by decide) (by simp) ?_ ?_
  · rintro n it it' s hn en ⟨h1, h2⟩
    have hn : n.val < 256 := hn
    simp only [pick.polynomial_score_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨c, hc, hc'⟩; step as ⟨s', hs'⟩
    have e : s'.val = s.val + c.val := by rw [hs', core.num.U32.wrapping_add_val_eq, sz32]; omega
    refine ⟨s', rfl, ?_, by omega⟩
    rw [sum_range_succ, ← h1, e, Nat.cast_add, hc, ← get_bang _ _ (by scalar_tac), ← get_bang _ _ (by scalar_tac), ← hx, ← hy]
    exact congrArg _ (costOf_congr (p := z.val) (by rw [hz, add16]; omega))
  · rintro it it' s en h
    simp only [pick.polynomial_score_loop.body, en, bind_tc_ok]
    exact ⟨s, rfl, h⟩

theorem sum_blocks (f : ℕ → ℤ) (k : ℕ) : ∑ m ∈ range ((k + 1) * 256), f m = ∑ m ∈ range (k * 256), f m +
    ∑ n ∈ range 256, f (k * 256 + n) := by rw [Nat.add_mul, one_mul, sum_range_add]

theorem score_spec (o : pick.Offsets) (w : Slice U16) (e : Usize) (v : Rounded) (ho : C.HoldsOffsets o) (hw : Low w.val v)
    (he : e.val < 512) : pick.Offsets.score o w e ⦃ r => (r.val : ℤ) = score (v + C.turned 0 e.val) ⦄ := by
  obtain ⟨hl, ho⟩ := (holdsOffsets_iff C o).1 ho
  unfold pick.Offsets.score
  step as ⟨s, hs⟩; step as ⟨n, hn⟩
  unfold pick.Offsets.score_loop
  refine index_loop _ (fun k (x : U32) => (x.val : ℤ) = ∑ m ∈ range (k * 256),
    costOf ((v + C.turned 0 e.val) (.ofNat _ m)).val ∧ x.val ≤ 14884 * 256 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi en ⟨h1, h2⟩
    have hi : i.val < 6 := by omega
    have hwl := hw.1
    have hst : s.val ≤ 512 := by rw [hs, startAt]; split_ifs <;> omega
    simp only [pick.Offsets.score_loop.body, en, bind_tc_ok, N_eq]
    step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨b, hb, hb'⟩; step as ⟨a, ha⟩; step as ⟨i4, hi4⟩
    step as ⟨t, ht, ht'⟩
    step as ⟨c, hc, hc'⟩
    step as ⟨x', hx'⟩
    refine ⟨x', rfl, ?_, by omega⟩
    rw [sum_blocks, ← h1, hx', Nat.cast_add, hc]
    refine congrArg _ (sum_congr rfl fun m hm => costOf_congr ?_)
    have hm := mem_range.1 hm
    have e1 : b.val[m]! = w.val[i.val * 256 + m]! := by
      rw [hb, List.getElem!_slice _ _ _ _ (by scalar_tac), hi1]; congr 1; scalar_tac
    have e2 : t.val[m]! = (o.entries.val[i.val]!).val[startAt e.val + m]! := by
      rw [ht, List.getElem!_slice _ _ _ _ (by scalar_tac), to_slice_val, ha, get_bang, hs]
    have e3 := turnAt_eq C 0 (by decide) he (.ofNat _ (i.val * 256 + m))
    have e4 := hw.2 (.ofNat _ (i.val * 256 + m))
    have e5 : (Fin.ofNat (6 * 256) (i.val * 256 + m)).val = i.val * 256 + m := Nat.mod_eq_of_lt (by omega)
    rw [e5] at e3 e4
    rw [show 6 * (0 : Fin 5).val + (i.val * 256 + m) / 256 = i.val by simp only [Fin.val_zero]; omega,
      show (i.val * 256 + m) % 256 = m by omega] at e3
    rw [e1, e2, ho _ (by omega) _ (by omega), e3, Pi.add_apply, val_add14, ← e4]
    omega
  · rintro it it' x en ⟨h1, -⟩
    simp only [pick.Offsets.score_loop.body, en, bind_tc_ok]
    refine ⟨x, rfl, ?_⟩
    rw [h1, hn, sum_range, score]
    exact sum_congr rfl fun m _ => by rw [Fin.ofNat_val_eq_self]; rfl

/-- The list holds the scores of the first n offsets. -/
def _root_.Refine.Graupel.Setting.Scores (v : Rounded) (l : List U32) (n : ℕ) : Prop :=
  l.length = n ∧ ∀ k : Fin 8192, k.val < n → (l[k.val]!.val : ℤ) = score (offsetPoint C.p.table.A v k)

theorem add_scores_spec (o : pick.Offsets) (w : Slice U16) (j : Usize) (l : alloc.vec.Vec U32) (v : Rounded)
    (ho : C.HoldsOffsets o) (hw : Low w.val v) (hj : j.val < 16) (hl : C.Scores v l.val (512 * j.val)) :
    pick.Offsets.add_scores o w j l ⦃ r => C.Scores v r.val (512 * j.val + 512) ⦄ := by
  unfold pick.Offsets.add_scores
  step with added_spec C o w 1#usize j v 1 ho hw rfl (by decide) (by omega) as ⟨b, hb⟩
  unfold pick.Offsets.add_scores_loop
  refine index_loop _ (fun k (l : alloc.vec.Vec U32) => C.Scores v l.val (512 * j.val + k)) _ _ _ _ (by decide) hl ?_ ?_
  · rintro i it it' l hi en ⟨h1, h2⟩
    have hi : i.val < 512 := hi
    have := usize_big
    simp only [pick.Offsets.add_scores_loop.body, en, bind_tc_ok]
    step with score_spec C o _ i _ ho (by rwa [Rust.deref_val]) hi as ⟨x, hx⟩
    step as ⟨l', hl'⟩
    refine ⟨l', rfl, by rw [hl', List.length_append, h1]; rfl, fun k hk => ?_⟩
    rw [hl']
    by_cases e : k.val = 512 * j.val + i.val
    · rw [get_push_eq _ _ (e.trans h1.symm), hx, offsetPoint_eq, add_right_comm, show k.val % 512 = i.val by omega,
        show k.val / 512 = j.val by omega]
    · rw [get_push_lt _ _ (by omega)]; exact h2 k (by omega)
  · rintro it it' l en h
    simp only [pick.Offsets.add_scores_loop.body, en, bind_tc_ok]
    exact ⟨l, rfl, h⟩

theorem scores_spec (o : pick.Offsets) (w : Slice U16) (v : Rounded) (ho : C.HoldsOffsets o) (hw : Low w.val v) :
    pick.Offsets.scores o w ⦃ r => C.Scores v r.val 8192 ⦄ := by
  unfold pick.Offsets.scores
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨n, hn⟩
  unfold pick.Offsets.scores_loop
  refine index_loop _ (fun k (l : alloc.vec.Vec U32) => C.Scores v l.val (512 * k)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro j it it' l hj en h
    simp only [pick.Offsets.scores_loop.body, en, bind_tc_ok]
    step with add_scores_spec C o w j l v ho hw (by omega) h as ⟨l', hl'⟩
    exact ⟨l', rfl, hl'⟩
  · rintro it it' l en h
    simp only [pick.Offsets.scores_loop.body, en, bind_tc_ok]
    exact ⟨l, rfl, by rwa [show n.val = 16 by omega] at h⟩

end Picking
end Refine.Graupel
