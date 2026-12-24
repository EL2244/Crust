import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinUnaided.Proof.Engine.Codes
import Refine.MoulinUnaided.Proof.CoreStream
/-! # src/engine/relations.rs: the challenge -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.relations
/-- The challenge has coefficients 0, 1 and -1, and at most 32 are not 0. -/
def ChIs (c : Challenge) (γ : O) : Prop := ∃ y, Ints c.val 128 y ∧ γ = poly 128 y ∧ (∀ i < 128, |y i| ≤ 1) ∧
  #{i ∈ range 128 | y i ≠ 0} ≤ 32

theorem signed_add (a x mask : I64) {s : ℤ} (hs : s = 1 ∧ mask.val = 0 ∨ s = -1 ∧ mask.val = -1) (h : |a.val + s * x.val| < 2 ^ 63) :
    (core.num.I64.wrapping_add a (core.num.I64.wrapping_sub (x ^^^ mask) mask)).val = a.val + s * x.val := by
  have e : (core.num.I64.wrapping_add a (core.num.I64.wrapping_sub (x ^^^ mask) mask)).bv = a.bv + ((x.bv ^^^ mask.bv) - mask.bv) := rfl
  rw [abs_lt] at h
  show (core.num.I64.wrapping_add a (core.num.I64.wrapping_sub (x ^^^ mask) mask)).bv.toInt = a.bv.toInt + s * x.bv.toInt
  rcases hs with ⟨rfl, m⟩ | ⟨rfl, m⟩
  · have : mask.bv = 0#64 := BitVec.eq_of_toInt_eq m
    rw [e, this, BitVec.xor_zero, BitVec.sub_zero, BitVec.toInt_add, one_mul]
    exact Int.bmod_eq_of_le (by change _ ≤ a.val + x.val; simp; omega) (by change a.val + x.val < _; simp; omega)
  · have : mask.bv = BitVec.allOnes 64 := BitVec.eq_of_toInt_eq m
    rw [e, this, BitVec.xor_allOnes, show ~~~x.bv - BitVec.allOnes 64 = -x.bv by
      rw [← BitVec.neg_one_eq_allOnes, BitVec.sub_neg, BitVec.neg_eq_not_add], ← BitVec.sub_eq_add_neg, BitVec.toInt_sub]
    refine (Int.bmod_eq_of_le (by change _ ≤ a.val - x.val; simp; omega) (by change a.val - x.val < _; simp; omega)).trans ?_
    ring
/-- One turn of the draw of the challenge, and the state after m turns. -/
def turn (f : Wire.Stream) (s : (ℕ → ℤ) × ℕ) (i : ℕ) : (ℕ → ℤ) × ℕ :=
  let t := sInf {t | (f (s.2 + t)).val % 128 ≤ i ∨ t = 1023}; let k := min ((f (s.2 + t)).val % 128) i
  (Function.update (Function.update s.1 i (s.1 k)) k (1 - 2 * bit f (i - 96)), s.2 + t + 1)
def turns (f : Wire.Stream) (m : ℕ) : (ℕ → ℤ) × ℕ := (List.range' 96 m).foldl (turn f) (0, 4)
theorem turns_succ (f m) : turns f (m + 1) = turn f (turns f m) (96 + m) := by
  rw [turns, List.range'_concat, List.foldl_append, one_mul]; rfl
theorem turns_facts (f : Wire.Stream) : ∀ m ≤ 32, (∀ j, 96 + m ≤ j → (turns f m).1 j = 0) ∧
    (∀ j, (turns f m).1 j = 0 ∨ (turns f m).1 j = 1 ∨ (turns f m).1 j = -1) ∧ #{j ∈ range 128 | (turns f m).1 j ≠ 0} = m
  | 0, _ => ⟨fun _ _ => rfl, fun _ => .inl rfl, by simp [turns]⟩
  | m + 1, hm => by
    obtain ⟨off, vals, count⟩ := turns_facts f m (by omega)
    rw [turns_succ, turn]
    have le := min_le_right ((f ((turns f m).2 + sInf {t | (f ((turns f m).2 + t)).val % 128 ≤ 96 + m ∨ t = 1023})).val % 128) (96 + m)
    generalize min _ (96 + m) = k at le ⊢
    generalize (turns f m).1 = y at off vals count ⊢
    have sign : (1 - 2 * bit f (96 + m - 96) : ℤ) = 1 ∨ (1 - 2 * bit f (96 + m - 96) : ℤ) = -1 := by unfold bit; omega
    generalize (1 - 2 * bit f (96 + m - 96) : ℤ) = s at sign
    dsimp only
    refine ⟨fun j hj => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), off j (by omega)], fun j => ?_, ?_⟩
    · simp only [Function.update_apply]; split_ifs
      exacts [.inr sign, vals k, vals j]
    · have zero := off (96 + m) le_rfl
      rw [← count, ← card_insert_of_notMem (a := if y k = 0 then k else 96 + m) (by split_ifs <;> simp [*])]
      congr 1
      ext j
      simp only [mem_filter, mem_range, mem_insert, Function.update_apply]
      by_cases a : j = k <;> by_cases b : j = 96 + m <;> by_cases c : y k = 0 <;> simp_all <;> omega
theorem challenges : Challenges := fun f => by
  obtain ⟨-, vals, count⟩ := turns_facts f 32 le_rfl
  show ∃ c, poly 128 (turns f 32).1 = challenge c
  generalize (turns f 32).1 = y at vals count
  let e := (range 128).filter (y · ≠ 0) |>.orderEmbOfFin count
  have mem (i) : e i < 128 ∧ y (e i) ≠ 0 := by
    have := mem_filter.1 (orderEmbOfFin_mem _ count i); exact ⟨mem_range.1 this.1, this.2⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f := Fin.castLE (show 32 ≤ 128 by omega)) (g := fun i => ⟨e i, (mem i).1⟩)
    (Fin.castLE_injective _) fun i j h => e.injective (Fin.mk.inj h)
  refine ⟨(σ, fun i => y (e i) = -1), ?_⟩
  rw [poly, show 16384 / 128 = 128 by norm_num, ← sum_filter_of_ne (p := (y · ≠ 0)) (fun i _ h z => h (by rw [z, zero_smul])),
    ← map_orderEmbOfFin_univ _ count, sum_map, challenge]
  refine sum_congr rfl fun i _ => ?_
  simp only [hσ]
  congr 1
  rcases vals (e i) with z | z | z
  exacts [absurd z (mem i).2, z.trans (if_neg (by simp [z])).symm, z.trans (if_pos (by simp [z])).symm]
section Parts
variable {l s : List I64} {n k a b : ℕ} {u v : ℕ → ℤ}
theorem ints_slice (h : Ints l n u) (hb : b ≤ n) : Ints (List.slice a b l) (b - a) fun i => u (a + i) :=
  ⟨by simp [List.slice, h.1]; omega, fun i hi => by
    dsimp only
    rw [← h.2 _ (by omega), getElem!_pos _ i (by simp [List.slice, h.1]; omega), getElem!_pos l _ (by rw [h.1]; omega)]
    simp [List.slice]⟩
theorem ints_drop (h : Ints l n u) : Ints (l.drop a) (n - a) fun i => u (a + i) :=
  ⟨by simp [h.1], fun i hi => by
    dsimp only
    rw [← h.2 _ (by omega), getElem!_pos _ i (by simp [h.1]; omega), getElem!_pos l _ (by rw [h.1]; omega), List.getElem_drop]⟩
theorem ints_write (h : Ints l n u) (hs : Ints s k v) (room : a + k ≤ n) :
    Ints (l.setSlice! a s) n fun i => if a ≤ i ∧ i < a + k then v (i - a) else u i := by
  have := h.1; have := hs.1
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  dsimp only
  split_ifs with c
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), hs.2 _ (by omega)]
  · rw [← h.2 i hi]
    by_cases a ≤ i
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
theorem ints_congr (h : Ints l n u) (e : ∀ i < n, u i = v i) : Ints l n v := ⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩
end Parts
variable [X : Ext]
theorem add_signed_spec {sum x : Slice I64} {n k u v} (hu : Ints sum.val n u) (hv : Ints x.val k v) (le : k ≤ n) (mask : I64) {s : ℤ}
    (hs : s = 1 ∧ mask.val = 0 ∨ s = -1 ∧ mask.val = -1) (small : ∀ i < k, |u i + s * v i| < 2 ^ 63) :
    add_signed sum x mask ⦃ r => Ints r.val n fun i => if i < k then u i + s * v i else u i ⦄ := by
  unfold add_signed add_signed_loop
  refine index_loop _ (fun j (r : Slice I64) => Ints r.val n fun i => if i < j then u i + s * v i else u i) _ _ _ _ (by simp)
    (by simpa using hu) ?_ ?_
  · rintro i it it' r lt e ⟨len, h⟩
    replace lt : i.val < k := by simpa [hv.1] using lt
    simp only [add_signed_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (At.slice r (by omega)) fun a ha => spec_bind (At.slice x (by rw [hv.1]; exact lt)) fun b hb => ?_
    have ea : a.val = u i := by simpa [ha] using h i (by omega)
    have eb : b.val = v i := hb ▸ hv.2 i lt
    refine spec_bind (At.slice_set r (by omega) _) fun t ht => (spec_ok _).2 ⟨_, rfl, by simp [ht, len], fun j hj => ?_⟩
    rw [ht, At.get_set]
    split
    · rename_i c; rw [← c.1, signed_add a b mask hs (ea ▸ eb ▸ small i lt), ea, eb]; exact (if_pos (by omega)).symm
    · rename_i c; rw [h j hj]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [add_signed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hv.1] using h⟩
omit X in
theorem size_turn {k : ℕ} (hk : k ≤ 16384) (x : O) : Moulin.Engine.size (Z ^ k * x) ≤ Moulin.Engine.size x := Moulin.Engine.size_le_iff.2 fun i => by
  by_cases hi : i < 16384
  · rw [co_Z_pow_mul hk x hi]; split_ifs
    exacts [Moulin.Engine.natAbs_le_size .., (Int.natAbs_neg _).trans_le (Moulin.Engine.natAbs_le_size ..)]
  · rw [co_eq_zero _ (by omega)]; exact Nat.zero_le _
/-- The first k terms of the challenge. -/
def upTo (y : ℕ → ℤ) (k : ℕ) : O := ∑ j ∈ range k, y j • Z ^ (128 * j)
omit X in
theorem size_upTo {y : ℕ → ℤ} (hy : ∀ i < 128, |y i| ≤ 1) {x : O} {b : ℕ} (hx : Moulin.Engine.size x ≤ b) :
    ∀ k ≤ 128, Moulin.Engine.size (upTo y k * x) ≤ #{i ∈ range k | y i ≠ 0} * b
  | 0, _ => Moulin.Engine.size_le_iff.2 fun i => by simp [upTo, co_zero]
  | k + 1, hk => by
    have ih := size_upTo hy hx k (by omega)
    rw [upTo, sum_range_succ, add_mul, range_add_one, filter_insert]
    split_ifs with c
    · rw [card_insert_of_notMem (by simp), add_mul, one_mul, smul_mul_assoc]
      refine (Moulin.Engine.size_add_le ..).trans (add_le_add ih ?_)
      have := hy k (by omega)
      rw [Moulin.Engine.size_smul, show (y k).natAbs = 1 by rw [Int.abs_eq_natAbs] at this; omega, one_mul]
      exact (size_turn (by omega) x).trans hx
    · rw [not_not.1 c, zero_smul, zero_mul, add_zero]; exact ih
theorem turn_loop {ch : Challenge} {y : ℕ → ℤ} (hc : Ints ch.val 128 y) (hy : ∀ i < 128, |y i| ≤ 1) (few : #{i ∈ range 128 | y i ≠ 0} ≤ 32)
    {d} (hd : Stride d) (deg : Usize) (hdeg : deg.val = 16384 / d) {x : O} {b : ℕ} (hx : Moulin.Engine.size x ≤ b) (hb : b < 2 ^ 58)
    {src dst : Slice I64} (hs : Ints src.val deg.val fun i => co x (d * i)) (h0 : Ints dst.val deg.val 0) :
    Challenge.times_loop0_loop0 ⟨0#usize, ring.BASE⟩ ch deg src dst ⦃ r =>
      r.1 = ch ∧ Ints r.2.val deg.val fun i => co (upTo y 128 * x) (d * i) ⦄ := by
  have hB : ring.BASE.val = 128 := by simp [ring.BASE]
  have := usize_big
  obtain ⟨w, ew, dw⟩ : ∃ w, deg.val = 128 * w ∧ d * w = 128 := by
    rcases hd with rfl | rfl | rfl
    exacts [⟨128, hdeg, rfl⟩, ⟨8, hdeg, rfl⟩, ⟨1, hdeg, rfl⟩]
  have wle : 0 < w ∧ w ≤ 128 ∧ 0 < d := by rcases hd with rfl | rfl | rfl <;> omega
  have bound (k) (hk : k ≤ 128) (i) : |co (upTo y k * x) i| < 2 ^ 63 := by
    have := (Moulin.Engine.natAbs_le_size _ i).trans ((size_upTo hy hx k hk).trans (Nat.mul_le_mul_right b
      ((card_le_card (filter_subset_filter _ (range_mono hk))).trans few)))
    rw [Int.abs_eq_natAbs]; omega
  unfold Challenge.times_loop0_loop0
  refine index_loop _ (fun k (r : Challenge × Slice I64) => r.1 = ch ∧ Ints r.2.val deg.val fun i => co (upTo y k * x) (d * i))
    _ _ _ _ (by simp) ⟨rfl, h0.1, fun i hi => (h0.2 i hi).trans (by simp [upTo, co_zero])⟩ ?_ ?_
  · rintro k it it' ⟨_, t⟩ lt e ⟨rfl, ht⟩
    rw [hB] at lt
    dsimp only at ht
    simp only [Challenge.times_loop0_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨i, hi⟩
    have ei : i.val = w := by rw [hi, hB, ew]; omega
    have kw : k.val * w ≤ 127 * w := Nat.mul_le_mul_right _ (by omega)
    step as ⟨shift, hshift⟩
    rw [ei] at hshift
    refine spec_bind (At.arr _ (by simpa using lt)) fun c hc' => ?_
    have ec : c.val = y k := hc' ▸ hc.2 k lt
    have next (i) (hi : i < deg.val) : co (upTo y (k + 1) * x) (d * i) = co (upTo y k * x) (d * i) +
        y k * if shift.val ≤ i then co x (d * (i - shift)) else -co x (d * (deg - shift + i)) := by
      have ds : d * shift.val = 128 * k := by rw [hshift, mul_left_comm, dw, mul_comm]
      have dd : d * deg.val = 16384 := by rw [ew, mul_left_comm, dw]; rfl
      have di : d * i < 16384 := dd ▸ Nat.mul_lt_mul_of_pos_left hi wle.2.2
      rw [upTo, sum_range_succ, add_mul, co_add, smul_mul_assoc, co_smul, co_Z_pow_mul (by omega) x di, ← ds]
      congr 2
      refine if_congr (Nat.mul_le_mul_left_iff wle.2.2) (by rw [Nat.mul_sub]) ?_
      rw [mul_add, Nat.mul_sub, dd]; congr 2; omega
    split
    · rename_i nz
      have sg : y k = 1 ∨ y k = -1 := by
        have := abs_le.1 (hy k lt); have : c.val ≠ 0 := fun h => by
          have : c = 0#i64 := IScalar.eq_of_val_eq (by simpa using h)
          simp [this] at nz
        omega
      have len := ht.1; have slen := hs.1
      step as ⟨s, back, hs1, hs2, hback⟩
      step as ⟨i2, h2, _⟩
      step as ⟨s1, h11, h12⟩
      refine spec_bind (At.arr _ (by simpa using lt)) fun c2 hc2 => ?_
      step as ⟨m, hm, _⟩
      have e2 : c2.val = y k := hc2 ▸ hc.2 k lt
      have sm : y k = 1 ∧ m.val = 0 ∨ y k = -1 ∧ m.val = -1 := by rcases sg with g | g <;> simp [hm, e2, g] <;> rfl
      have b1 := bound (k + 1) (by omega)
      refine spec_bind (add_signed_spec (hs1 ▸ ints_drop ht) (h11 ▸ ints_slice hs (by omega)) (by omega) m sm fun i hi => ?_) fun s2 hs2 => ?_
      · have := b1 (d * (shift + i))
        rwa [next _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ← zero_add i, ← add_assoc, add_zero] at this
      have mid := hback s2 ▸ ints_write ht hs2 (a := shift) (by omega)
      have mlen := mid.1
      step as ⟨s3, back', hs3, _, hback'⟩
      step as ⟨i5, h5, _⟩
      step as ⟨s4, h41, _⟩
      refine spec_bind (At.arr _ (by simpa using lt)) fun c3 hc3 => ?_
      step as ⟨m', hm', _⟩
      have e3 : c3.val = y k := hc3 ▸ hc.2 k lt
      have sm' : -y k = 1 ∧ (~~~m').val = 0 ∨ -y k = -1 ∧ (~~~m').val = -1 := by
        have : (~~~m').val = -m'.val - 1 := by
          show (~~~m'.bv).toInt = -m'.bv.toInt - 1
          have := BitVec.toInt_lt (x := m'.bv); have := BitVec.le_toInt (x := m'.bv)
          rw [BitVec.toInt_not, ← Int.bmod_eq_of_le (n := -m'.bv.toInt - 1) (m := 2 ^ 64) (by omega) (by omega)]
          refine Int.bmod_eq_bmod_iff_bmod_sub_eq_zero.2 ?_
          rw [BitVec.toInt_eq_toNat_cond]; split <;> simp [Int.bmod] <;> omega
        rcases sg with g | g <;> simp [this, hm', e3, g] <;> rfl
      refine spec_bind (add_signed_spec (hs3 ▸ ints_slice mid (by omega)) (h41 ▸ ints_drop hs) (by omega) _ sm' fun i hi => ?_) fun s5 hs5 => ?_
      · have := b1 (d * i)
        rw [next _ (by omega), if_neg (by omega)] at this
        simpa [h5, show ¬ shift.val ≤ i by omega] using this
      refine (spec_ok _).2 ⟨_, rfl, rfl, ints_congr (hback' s5 ▸ ints_write mid hs5 (a := 0) (by omega)) fun i hi => ?_⟩
      rw [next i hi]
      by_cases c : shift.val ≤ i
      · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos c, Nat.add_sub_cancel' c, zero_add]
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg c, h5]; simp
    · rename_i z
      have : y k = 0 := by rw [← ec]; simpa using z
      exact (spec_ok _).2 ⟨_, rfl, rfl, ht.1, fun i hi => (ht.2 i hi).trans (by simp only [next i hi, this, zero_mul, add_zero])⟩
  · rintro it it' ⟨_, t⟩ e ⟨rfl, ht⟩
    simp only [Challenge.times_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hB ▸ ht⟩
theorem challenge_times {ch γ d n v b} (h : ChIs ch γ) (hd : Stride d) {l : Slice I64} (hl : Short l.val d n v b) (hb : b < 2 ^ 58)
    (deg : Usize) (hdeg : deg.val = 16384 / d) : Challenge.times ch l deg ⦃ r => Short r.val d n (fun k => γ * v k) (32 * b) ⦄ := by
  obtain ⟨y, hc, eγ, hy, few⟩ := h
  rw [eγ]
  have pos : 0 < deg.val := by rcases hd with rfl | rfl | rfl <;> omega
  have len : l.val.length = deg.val * n := hdeg ▸ hl.ints.1
  have top := l.property
  have fin : upTo y 128 = poly 128 y := by rw [upTo, poly, show 16384 / 128 = 128 by norm_num]
  unfold Challenge.times Challenge.times_loop0
  refine spec_bind (zeros_spec _) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  step as ⟨m, hm⟩
  have em : m.val = n := by rw [hm]; simp [len, Nat.mul_div_cancel_left _ pos]
  refine index_loop _ (fun e (r : Challenge × alloc.vec.Vec I64) => r.1 = ch ∧ Ints r.2.val (deg.val * n) fun i =>
    if i < deg.val * e then coefs d (fun k => poly 128 y * v k) i else 0) _ _ _ _ (by simp) ⟨rfl, ints_congr (u := 0) (by simpa [len] using hz) fun i _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro e it it' ⟨_, t⟩ lt he ⟨rfl, ht⟩
    rw [em] at lt
    dsimp only at ht
    have room : deg.val * (e.val + 1) ≤ deg.val * n := Nat.mul_le_mul_left _ lt
    have grow : deg.val * (e.val + 1) = deg.val * e.val + deg.val := mul_add_one ..
    have n_le : n ≤ deg.val * n := Nat.le_mul_of_pos_left _ pos
    have tlen := ht.1
    simp only [Challenge.times_loop0.body, he, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨e1, h1⟩
    step as ⟨c, hc'⟩
    rw [h1] at hc'
    step as ⟨src, hsrc, _⟩
    step as ⟨a', ha'⟩
    step as ⟨e2, h2⟩
    step as ⟨c', hc''⟩
    rw [h2] at hc''
    step as ⟨dst, back, hdst, _, hback⟩
    have at' (i) (hi : i < deg.val) (w : ℕ → O) : coefs d w (deg.val * e + i) = co (w e) (d * i) := by
      rw [coefs, ← hdeg, Nat.mul_add_div pos, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, add_zero]
    have s1 := hsrc ▸ ints_slice (hdeg ▸ hl.ints : Ints l.val (deg.val * n) _) (a := a) (b := c) (by omega)
    have s2 := hdst ▸ ints_slice ht (a := a') (b := c') (by omega)
    rw [show c.val - a.val = deg.val by omega] at s1
    rw [show c'.val - a'.val = deg.val by omega] at s2
    refine spec_bind (turn_loop hc hy few hd deg hdeg (hl.small e lt) hb (ints_congr s1 fun i hi => by rw [ha, at' i hi])
      (ints_congr s2 fun i hi => if_neg (by omega))) ?_
    rintro ⟨_, out⟩ ⟨rfl, ho⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    have := ints_write ht ho (a := a') (by omega)
    refine ints_congr (by simpa [hback, At.vec_setSlice] using this) fun i hi => ?_
    by_cases c1 : a'.val ≤ i ∧ i < a'.val + deg.val
    · rw [if_pos c1, if_pos (by omega), fin]
      have := at' (i - a') (by omega) fun k => poly 128 y * v k
      rwa [show deg.val * e + (i - a') = i by omega, eq_comm] at this
    · rw [if_neg c1]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨_, t⟩ e ⟨rfl, ht⟩
    simp only [Challenge.times_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hdeg ▸ ints_congr ht fun i hi => if_pos (em ▸ hi), fun k hk => ?_, fun k hk => ?_⟩
    · refine In.mul hd.dvd ((In_iff hd.dvd).2 fun i hi => ?_) (hl.inside k hk)
      rw [co_poly, if_neg]; rintro ⟨h, -⟩
      exact hi ((show d ∣ 128 by rcases hd with rfl | rfl | rfl <;> norm_num).trans h)
    · exact fin ▸ (size_upTo hy (hl.small k hk) 128 le_rfl).trans (Nat.mul_le_mul_right b few)
theorem times_residues_spec {ch γ d n v r m} (h : ChIs ch γ) (hd : Stride d) (hr : Holds r m d n v) (hn : n ≤ 64)
    (deg : Usize) (hdeg : deg.val = 16384 / d) : Challenge.times_residues ch r deg ⦃ r => Holds r m d n fun k => γ * v k ⦄ := by
  have few : 16384 / d * n < 2 ^ 26 := by rcases hd with rfl | rfl | rfl <;> omega
  have inγ : In d γ := by
    obtain ⟨y, -, eγ, -⟩ := h
    rw [eγ]
    refine (In_iff hd.dvd).2 fun i hi => ?_
    rw [co_poly, if_neg]; rintro ⟨h, -⟩
    exact hi ((show d ∣ 128 by rcases hd with rfl | rfl | rfl <;> norm_num).trans h)
  unfold Challenge.times_residues Challenge.times_residues_loop0
  refine spec_bind (residues_zero r.modulus r.len (hr.res.len ▸ few)) fun z hz => ?_
  rw [hr.res.modulus, hr.res.len] at hz
  rw [hr.res.modulus]
  refine spec_bind (first_spec m) fun a ha => spec_bind (end_spec m) fun b hb => ?_
  refine spec_mono (rows_loop (fun g z => ∀ i < 16384 / d * n, z i = coefs d (fun k => γ * v k) i % prime (first m + g)) _
    (residues_iff.1 hz) ha hb (fun g it it' s F hg e hs _ => ?_) fun it it' s e => ?_)
    fun s ⟨F, h1, h2⟩ => ⟨h1.residues h2, fun k hk => inγ.mul hd.dvd (hr.inside k hk)⟩
  · have le := end_le m
    have eg : first m + (g.val - first m) = g.val := by omega
    let w (k : ℕ) : O := onCo (Int.bmod · (prime g)) (v k)
    have cw (k i) : co (w k) i = Int.bmod (co (v k) i) (prime g) := co_onCo_of_zero (by simp) _ _
    have pos : 0 < prime g.val := by have := prime_pos g; exact_mod_cast this
    simp only [Challenge.times_residues_loop0.body, e, bind_tc_ok, secret_deref]
    rw [show (⟨m, r.len, r.rows⟩ : ring.residues.Residues) = r by rw [← hr.res.modulus]]
    refine spec_bind (centred_row_spec hr.res g 0#usize r.len hg (by simp [hr.res.len])) fun c hc => ?_
    have short : Short c.deref.val d n w (2 ^ 50) := ⟨by
      simpa [hr.res.len] using ints_congr hc fun i _ => by simp only [coefs, cw]; simp,
      fun k hk => (In_iff hd.dvd).2 fun i hi => by rw [cw, (In_iff hd.dvd).1 (hr.inside k hk) i hi, Int.zero_bmod], fun k _ => Moulin.Engine.size_le_iff.2 fun i => by
        have := Int.le_bmod (x := co (v k) i) pos; have := Int.bmod_lt (x := co (v k) i) pos; have := (@prime_range g).2
        rw [cw]; omega⟩
    refine spec_bind (challenge_times h hd short (by norm_num) deg hdeg) fun p hp => spec_bind (row_mut_spec hs g hg) ?_
    rintro ⟨row, back⟩ ⟨r1, r2⟩
    refine spec_bind (Pₘ := fun l => Words l.val (16384 / d * n) fun i => coefs d (fun k => γ * v k) i % prime g.val) ?_
      fun l hl => spec.ret ⟨_, _, rfl, r2 l _ hl, fun _ _ => by rw [eg]⟩
    unfold Challenge.times_residues_loop0_loop0
    refine map_loop _ _ r1 (by simpa using r1.1) (fun i it it' t hi e ht _ => ?_)
      fun it it' t e => by simp only [Challenge.times_residues_loop0_loop0.body, e, bind_tc_ok]; rfl
    simp only [Challenge.times_residues_loop0_loop0.body, e, bind_tc_ok, secret_deref]
    refine prime_at (by omega) fun q hq => spec_bind (At.vec p (by rw [hp.ints.1]; exact hi)) fun u hu => ?_
    refine spec_bind (prime_of hq u) fun x hx => spec_bind (At.slice_set t (by omega) _) fun t' ht' => spec.ret ⟨t', _, rfl, ht', ?_⟩
    rw [hx, hu, hp.ints.2 i hi]
    obtain ⟨q', e'⟩ : ∃ q' : O, w (i / (16384 / d)) = v (i / (16384 / d)) + (prime g.val : ℤ) • q' :=
      ⟨onCo (fun c => -Int.bdiv c (prime g)) (v _), ext_co fun j _ => by
        rw [cw, co_add, co_smul, co_onCo_of_zero (by simp [Int.bdiv]; omega), Int.bmod_eq_self_sub_mul_bdiv]; ring⟩
    rw [coefs, coefs, e', mul_add, mul_smul_comm, co_add, co_smul, Int.add_mul_emod_self_left]
  · simp only [Challenge.times_residues_loop0.body, e, bind_tc_ok]; rfl
omit X in
/-- A loop whose invariant carries a count that falls. -/
theorem count_loop {σ β : Type} (body : σ → Result (ControlFlow σ β)) (I : ℕ → σ → Prop) (post : β → Prop) {n s} (h0 : I n s)
    (hs : ∀ n s, I n s → body s ⦃ r => match r with | .cont s' => ∃ m < n, I m s' | .done y => post y ⦄) : loop body s ⦃ post ⦄ :=
  loop.spec_decr_nat (fun s => sInf {n | I n s}) (fun s => ∃ n, I n s) _ _ _ (fun s h =>
    spec_mono (hs _ s (Nat.sInf_mem h)) fun r hr => by
      cases r with
      | cont s' => obtain ⟨m, lt, h'⟩ := hr; exact ⟨⟨m, h'⟩, (Nat.sInf_le h').trans_lt lt⟩
      | done y => exact hr) ⟨n, h0⟩
theorem place_loop {f : Wire.Stream} {s a} (hs : Yields s (moulin_core.Xof.past f a)) (i : Usize) (hi : i.val < 128) :
    Challenge.new_loop0_loop0 s i ring.BASE ring.prime.TRIES ⦃ r => let t := sInf {t | (f (a + t)).val % 128 ≤ i.val ∨ t = 1023}
      r.2.val = (f (a + t)).val % 128 ∧ Yields r.1 (moulin_core.Xof.past f (a + t + 1)) ⦄ := by
  have hB : ring.BASE.val = 128 := by simp [ring.BASE]
  have top := Nat.sInf_mem (s := {t | (f (a + t)).val % 128 ≤ i.val ∨ t = 1023}) ⟨1023, .inr rfl⟩
  have most : sInf {t | (f (a + t)).val % 128 ≤ i.val ∨ t = 1023} ≤ 1023 := Nat.sInf_le (.inr rfl)
  have low (j) (hj : j < sInf {t | (f (a + t)).val % 128 ≤ i.val ∨ t = 1023}) : i.val < (f (a + j)).val % 128 :=
    not_le.1 fun h => Nat.notMem_of_lt_sInf hj (.inl h)
  replace top : _ ≤ i.val ∨ _ = 1023 := top
  generalize sInf {t | (f (a + t)).val % 128 ≤ i.val ∨ t = 1023} = t at top most low
  unfold Challenge.new_loop0_loop0
  refine count_loop _ (fun c (r : moulin_core.hash.Stream × Usize × Usize) => ∃ j, j + c = t + 1 ∧ Yields r.1 (moulin_core.Xof.past f (a + j)) ∧
    j + r.2.2.val = 1024 ∧ r.2.1.val = if j = 0 then 128 else (f (a + (j - 1))).val % 128) _ (n := t + 1) ⟨0, by simp, hs, by simp [tries_val], hB⟩ ?_
  rintro c ⟨s, k, room⟩ ⟨j, ej, hs, left, hk⟩
  dsimp only at hs hk left
  simp only [Challenge.new_loop0_loop0.body, Std.lift, bind_tc_ok]
  split
  · rename_i gt
    split
    swap
    · have : j - 1 = t := by scalar_tac
      rw [if_neg (by scalar_tac), this] at hk
      exact (spec_ok _).2 ⟨hk, (show a + j = a + t + 1 by scalar_tac) ▸ hs⟩
    have some : 0 < room.val := by scalar_tac
    have more : j ≤ t := by
      by_contra h'
      rw [if_neg (by omega), show j - 1 = t by omega] at hk
      exact absurd (hk ▸ top.resolve_right (by omega) : k.val ≤ i.val) (not_le.2 gt)
    refine spec_bind (bytes_yields 1#usize hs) ?_
    rintro ⟨y, s1⟩ ⟨hy, hs1⟩
    refine spec_bind (At.arr y (by decide)) fun b hb => ?_
    have eb : b.val = (f (a + j)).val := by
      have := congrArg (fun l : Bytes => (l.getD 0 0).val) hy
      obtain ⟨z, ez⟩ := List.length_eq_one_iff.1 y.property
      simpa [hb, ez, bytes, moulin_core.Xof.first, moulin_core.Xof.past] using this
    step as ⟨k1, h1⟩
    step as ⟨room', hr, _⟩
    refine ⟨c - 1, by omega, j + 1, by omega, ?_, by omega, by rw [h1, hB]; simp [eb]⟩
    convert hs1 using 1
    funext n; simp only [moulin_core.Xof.past]; congr 1; simp; omega
  · rename_i le
    have le : k.val ≤ i.val := not_lt.1 le
    have j0 : j ≠ 0 := fun h' => by rw [if_pos h'] at hk; omega
    rw [if_neg j0] at hk
    have : j - 1 = t := by
      by_contra h'
      exact absurd (low (j - 1) (by omega)) (by omega)
    exact (spec_ok _).2 ⟨this ▸ hk, (show a + j = a + t + 1 by omega) ▸ hs⟩
theorem challenge_new {H} (hH : Serves H) (t) : Challenge.new t ⦃ c => ChIs c (challengeOf ((coinOf t).stream H 0 0)) ⦄ := by
  have hB : ring.BASE.val = 128 := by simp [ring.BASE]
  unfold Challenge.new Challenge.new_loop0
  rw [toss_stream hH t (by decide) (by decide), bind_tc_ok]
  have hs := yields_opened 136#usize (by decide) ((coinOf t).stream H (0#usize).val (0#usize).val)
  generalize moulin_core.hash.opened _ _ = s at hs ⊢
  replace hs : Yields s ((coinOf t).stream H 0 0) := hs
  generalize (coinOf t).stream H 0 0 = f at hs ⊢
  refine spec_bind (bytes_yields 4#usize hs) ?_
  rintro ⟨y, s1⟩ ⟨hy, hs1⟩
  have signs (j) (hj : j < 32) : (core.num.U32.from_le_bytes y).val / 2 ^ j % 2 = bit f j := by
    have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt; have h3 := (f 3).isLt
    rw [u32_from_le, hy, bit]
    simp only [number, moulin_core.Xof.first, show (4#usize).val = 4 from rfl, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
    interval_cases j <;> simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reducePow] <;> omega
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun c => ChIs c (challengeOf f)) ?_ fun c h => spec.ret h
  refine index_loop _ (fun i (r : moulin_core.hash.Stream × Array I64 128#usize) => 96 ≤ i ∧
    Yields r.1 (moulin_core.Xof.past f (turns f (i - 96)).2) ∧ Ints r.2.val 128 (turns f (i - 96)).1) _ _ _ _ (by rw [hB]; decide)
    ⟨le_rfl, hs1, by simp, fun i hi => by rw [getElem!_pos _ i (by simpa using hi)]; simp [turns, -List.reduceReplicate]⟩ ?_ ?_
  · rintro i it it' ⟨s, ch⟩ lt e ⟨ge, hs, hc⟩
    rw [hB] at lt
    dsimp only at hs hc
    simp only [Challenge.new_loop0.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (place_loop hs i lt) ?_
    rintro ⟨s2, k₀⟩ ⟨hk₀, hs2⟩
    dsimp only at hk₀ hs2
    refine spec_bind (Pₘ := fun k : Usize => k.val = min k₀.val i.val) (by split <;> exact (spec_ok _).2 (by scalar_tac)) fun k hk => ?_
    have klt : k.val < 128 := by omega
    rw [hk₀] at hk
    refine spec_bind (At.arr ch klt) fun u hu => spec_bind (At.arr_set ch lt u) fun ch1 h1 => ?_
    step as ⟨i2, h2, _⟩
    step as ⟨i3, h3, _⟩
    have e4 : (i3 &&& 1#u32).val = bit f (i - 96) := by
      rw [UScalar.val_and, h3, h2, Nat.shiftRight_eq_div_pow, ← signs _ (by omega)]; exact Nat.and_one_is_mod _
    have small : bit f (i - 96) < 2 := Nat.mod_lt _ two_pos
    have e5 := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 (i3 &&& 1#u32) (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega))
    generalize UScalar.hcast .I64 (i3 &&& 1#u32) = i5 at e5 ⊢
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    refine spec_bind (At.arr_set ch1 klt i7) fun ch2 h2' => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [show i.val + 1 - 96 = i.val - 96 + 1 by omega, turns_succ, show 96 + (i.val - 96) = i.val by omega]; exact hs2
    · rw [show i.val + 1 - 96 = i.val - 96 + 1 by omega, turns_succ, show 96 + (i.val - 96) = i.val by omega, turn]
      refine ⟨by simp, fun j hj => ?_⟩
      dsimp only
      rw [h2', h1, At.get_set, At.get_set, ← hk]
      simp only [Function.update_apply, List.length_set, hc.1]
      split_ifs <;> first | omega | skip
      · rw [hu]; exact hc.2 k klt
      · exact hc.2 j hj
  · rintro it it' ⟨s, ch⟩ e ⟨-, -, hc⟩
    simp only [Challenge.new_loop0.body, e, bind_tc_ok]
    rw [hB] at hc
    obtain ⟨-, vals, count⟩ := turns_facts f 32 le_rfl
    exact (spec_ok _).2 ⟨_, rfl, _, hc, rfl, fun i _ => by rcases vals i with z | z | z <;> simp [z], count.le⟩
end Refine.MoulinUnaided.Engine
