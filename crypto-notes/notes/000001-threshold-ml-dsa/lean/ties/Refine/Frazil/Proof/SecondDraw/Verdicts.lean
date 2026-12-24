import Refine.Frazil.Proof.SecondDraw.Kernels
import Refine.SeedEngine.Proof.Digits
/-! # The masks of the verdict bits -/
noncomputable section
namespace Refine.Frazil.Second
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.SeedEngine.Batch (bitK lanesOf)
open Refine.Mldsa (read)
open Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.Frazil.Sources (lend lendZ)
variable [X : Ext] {σ : Source} {p : Profile}

omit X in
theorem bitK_xor_and (a b c : Bool) : bitK (a ^^ (b && c)) = bitK a + bitK b * bitK c := by
  cases a <;> cases b <;> cases c <;> simp [bitK, CharTwo.add_self_eq_zero]

theorem add_bits_spec (v : Array U128 8#usize) (bits : U128) (w : U8) : fixed.add_bits v bits w ⦃ r => ∀ c < 8, ∀ j,
    (r.val[c]!).val.testBit j = ((v.val[c]!).val.testBit j ^^ (bits.val.testBit j && w.val.testBit c)) ⦄ := by
  unfold fixed.add_bits fixed.add_bits_loop
  refine index_loop _ (fun k (r : Array U128 8#usize) => ∀ c < 8, ∀ j, (r.val[c]!).val.testBit j =
    ((v.val[c]!).val.testBit j ^^ (decide (c < k) && (bits.val.testBit j && w.val.testBit c)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' y hc nx h
    have hc : c.val < 8 := hc
    have yl : y.val.length = 8 := y.property
    simp only [fixed.add_bits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩
    step as ⟨u, hu⟩
    step as ⟨a, ha⟩
    have one : (i &&& 1#u8).val = (w.val.testBit c.val).toNat := by
      rw [UScalar.val_and, hi]
      show w.val >>> c.val &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
    have mask : ∀ j, (bits &&& core.num.U128.wrapping_sub 0#u128 (UScalar.cast .U128 (i &&& 1#u8))).val.testBit j =
        (bits.val.testBit j && w.val.testBit c.val) := fun j => by
      rw [UScalar.val_and, Nat.testBit_and, core.num.U128.wrapping_sub, UScalar.wrapping_sub_val_eq,
        show (UScalar.cast .U128 (i &&& 1#u8)).val = (i &&& 1#u8).val by scalar_tac, one, Large.size128'']
      cases w.val.testBit c.val
      · simp
      · show (_ && ((0 + (2 ^ 128 - 1)) % 2 ^ 128).testBit j) = _
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by norm_num), Nat.testBit_two_pow_sub_one]
        by_cases e : j < 128
        · simp [e]
        · rw [Nat.testBit_lt_two_pow (bits.hBounds.trans_le (Nat.pow_le_pow_right two_pos (by simpa [UScalarTy.numBits] using e)))]; simp
    refine ⟨_, rfl, fun d hd j => ?_⟩
    rw [ha, Array.set_val_eq, Sources.get_set _ _ _ _ (by omega)]
    split
    · subst d
      rw [UScalar.val_xor, Nat.testBit_xor, mask, hu, ← getElem!_pos y.val c.val (by omega), h _ hc]
      simp
    · rw [h d hd, show decide (d < c.val + 1) = decide (d < c.val) from decide_eq_decide.2 (by omega)]
  · rintro it it' y nx h
    simp only [fixed.add_bits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc j => by rw [h c hc, decide_eq_true (show c < (8#usize).val from hc), Bool.true_and]⟩

theorem add_bits_holds {m : ℕ} (hm : m ≤ 8) (v : Array U128 8#usize) (bits : U128) (w : U8) {x : ℕ → K} {y : K} (hv : HoldsBits m v x)
    (hw : IsE m w y) : fixed.add_bits v bits w ⦃ r => HoldsBits m r fun j => x j + bitK (bits.val.testBit j) * y ⦄ := by
  refine spec_mono (add_bits_spec v bits w) fun r h => ⟨fun c hc => ?_, fun j hj => ?_⟩
  · by_cases c8 : c < 8
    · refine Nat.zero_of_testBit_eq_false fun j => ?_
      rw [h c c8, hv.1 c hc, Nat.testBit_lt_two_pow (hw.1.trans_le (Nat.pow_le_pow_right two_pos hc))]; simp
    · rw [getElem!_neg r.val c (by rw [show r.val.length = 8 from r.property]; exact c8)]; rfl
  · beta_reduce
    rw [← hv.2 j hj, ← hw.2, inE, Refine.SeedEngine.Proof.digits_eq _ hw.1, planePoint, planePoint, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [h c (by have := Finset.mem_range.1 hc; omega), bitK_xor_and, bitK, bitK, bitK]; ring

/-- The sum over the first a sets. -/
def upToSet (σ : Source) (u : ℕ → ℕ) (y a j : ℕ) : K :=
  ∑ b ∈ Finset.range a, σ.verdictPiece y j b * Sources.phiE σ.keys (y % σ.keys.terms.slots.val) (u b)
def Both (σ : Source) (a y : ℕ) (v : Array (Array U128 8#usize) 2#usize) : Prop :=
  HoldsBits σ.deg v.val[0]! (upToSet σ σ.set y a) ∧ HoldsBits σ.deg v.val[1]! (upToSet σ σ.signed y a)

omit X in
theorem two_words (t : Tape) (i : ℕ) : number (read t i 16) = number (read t i 8) + number (read t (i + 8) 8) * 2 ^ 64 := by
  rw [show 16 = 8 + 8 from rfl, Refine.SeedEngine.Proof.read_add, Sources.number_join]
  simp [Mldsa.read, Nat.mul_comm]

theorem add_kits_spec (hk : Seeded σ.keys) {a n : ℕ} (ha : a < σ.keys.sets.val.length) (hn : n ≤ 512) (out : Slice (Array (Array U128 8#usize) 2#usize))
    (ho : out.val.length = n ∧ ∀ y < n, Both σ a y out.val[y]!) (o : Slice sources.OverE)
    (hw : o.val.length = σ.keys.terms.slots.val ∧ ∀ s (h : s < o.val.length), Sources.WeighsE σ.keys s o.val[s]) (U V : U32) (hU : U.val = σ.set a)
    (hV : V.val = σ.signed a) (words : Slice U64) (hx : words.val.length = 2 * n ∧ ∀ y < n, ∀ c < 2,
      nth words.val (2 * y + c) = number (read (σ.tape a) (16 * verdictsAt y + 8 * c) 8)) :
    fixed.add_kits out o (U, V) words ⦃ r => r.val.length = n ∧ ∀ y < n, Both σ (a + 1) y r.val[y]! ⦄ := by
  have big := usize_big
  have lU : U.val < 2 ^ σ.keys.terms.n.val := by rw [hU, Source.set, Proof.Gr.nats_at]; exact (Sources.sets_facts hk).2 a ha
  have lV : V.val < 2 ^ σ.keys.terms.n.val := hV ▸ Sources.signed_lt hk ha
  have m8 : σ.deg ≤ 8 := (Refine.SeedEngine.Proof.degree_of hk.valid).1.bounds.2.1
  have pos : 0 < o.val.length := by have := hk.valid.2.2.2.2.1; omega
  unfold fixed.add_kits fixed.add_kits_loop
  simp only [Std.uncurry_apply_pair]
  refine spec_mono (Refine.SeedEngine.Proof.Gr.each_loop _ (fun y v => Both σ (a + 1) y v) _ out (by simp) ?_ ?_) fun r ⟨l, h, _⟩ =>
    ⟨l.trans ho.1, fun y hy => h y (by simpa [ho.1] using hy)⟩
  · rintro y it it' x hy nx l e
    have hy : y.val < n := by simpa [ho.1] using hy
    obtain ⟨b0, b1⟩ := e ▸ ho.2 _ hy
    simp only [fixed.add_kits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, ei⟩
    step as ⟨w0, e0⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨w1, e1⟩
    step as ⟨i7, e7⟩
    have v0 : w0.val = number (read (σ.tape a) (16 * verdictsAt y.val) 8) := by
      rw [e0, ← nth_get, ei]; simpa using hx.2 _ hy 0 (by omega)
    have v1 : w1.val = number (read (σ.tape a) (16 * verdictsAt y.val + 8) 8) := by
      rw [e1, ← nth_get, e4, e3]; simpa using hx.2 _ hy 1 (by omega)
    have bits : (UScalar.cast .U128 w0 ||| i7).val = number (read (σ.tape a) (16 * verdictsAt y.val) 16) := by
      have b1 : w1.val < 2 ^ 64 := w1.hBounds
      rw [Scalar.or_high (k := 64) (v := w1.val) (by rw [widen]; exact w0.hBounds) (by
        rw [e7, widen, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega)]), widen, two_words, v0, v1]
    step as ⟨a0, back, ea, hback⟩
    have al : a0.val.length = 2 := a0.property
    have ea : a0 = x.val[y.val]! := by rw [ea, getElem!_pos]
    step as ⟨a1, back1, ea1, hback1⟩
    step as ⟨i9, e9⟩
    have s9 : i9.val = y.val % σ.keys.terms.slots.val := by rw [e9, ← hw.1]; rfl
    have l9 : i9.val < o.val.length := by rw [e9]; exact Nat.mod_lt _ pos
    step as ⟨oe, eoe⟩
    refine spec_bind ((eoe ▸ hw.2 _ l9) U lU) fun wa hwa => ?_
    refine spec_bind (add_bits_holds m8 a1 _ wa (by rw [ea1, ← getElem!_pos a0.val 0 (by omega), ea]; exact b0) hwa) fun a2 h2 => ?_
    have lx : y.val < x.val.length := by omega
    have : y.val < (back (back1 a2)).length := by simp [hback]; omega
    step as ⟨a4, back2, ea4, hback2⟩
    have ea4 : a4 = back1 a2 := by rw [ea4]; simp [hback]
    step as ⟨a5, back3, ea5, hback3⟩
    step as ⟨i12, e12⟩
    have s12 : i12.val = y.val % σ.keys.terms.slots.val := by rw [e12, ← hw.1]; rfl
    have l12 : i12.val < o.val.length := by rw [e12]; exact Nat.mod_lt _ pos
    step as ⟨oe1, eoe1⟩
    refine spec_bind ((eoe1 ▸ hw.2 _ l12) V lV) fun wb hwb => ?_
    have ea5 : a5 = a0.val[1]! := by rw [ea5, ea4, hback1, getElem!_pos a0.val 1 (by omega)]; simp
    refine spec_bind (add_bits_holds m8 a5 _ wb (by rw [ea5, ea]; exact b1) hwb) fun a6 h6 => (spec_ok _).2 ⟨back3 a6, ⟨?_, ?_⟩, ?_⟩
    · have : (back3 a6).val[0]! = a2 := by simp [hback3, ea4, hback1, al]
      rw [this]
      refine ⟨h2.1, fun j hj => (h2.2 j hj).trans ?_⟩
      simp only [upToSet]
      rw [Finset.sum_range_succ, bits, s9, hU]; rfl
    · have : (back3 a6).val[1]! = a6 := by simp [hback3, ea4, hback1, al]
      rw [this]
      refine ⟨h6.1, fun j hj => (h6.2 j hj).trans ?_⟩
      simp only [upToSet]
      rw [Finset.sum_range_succ, bits, s12, hV]; rfl
    · rw [hback2, hback]
      have e : (x.set y (back1 a2)).set y (back3 a6) = x.set y (back3 a6) := by rw [Slice.eq_iff]; simp
      rw [e]
  · rintro it it' y nx
    simp only [fixed.add_kits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

omit X in
theorem ahead_kits {t : Tape} {l : List U64} (f : ℕ → ℕ) (n k : ℕ) (h : Ahead t l (2 * k) ((List.range' k n).map fun y => (f y, 1))) :
    ∀ y, k ≤ y → y < k + n → ∀ c < 2, nth l (2 * y + c) = number (read t (16 * f y + 8 * c) 8) := by
  induction n generalizing k with
  | zero => intro y _ _; omega
  | succ n ih =>
    intro y h1 h2 c hc
    rw [List.range'_succ, List.map_cons] at h
    by_cases e : y = k
    · subst e; exact h.1.2 c (by simpa using hc)
    · exact ih (k + 1) h.2 y (by omega) (by omega) c hc

theorem verdict_masks_spec {aes} (R : Real X aes) (hp : Tabled p) (k) (rid : Digest) (count : Usize) (hk : Seeded k) (hs : Serves k.terms p)
    (hc : count.val ≤ 512) : fixed.verdict_masks p k rid count ⦃ r => r.val.val.length = count.val ∧
      ∀ y < count.val, Both (ofBatch aes k (bytes rid.val)) k.sets.val.length y r.val.val[y]! ⦄ := by
  have W := R.words
  have big := usize_big
  have z := hp.sizes
  set σ := ofBatch aes k (bytes rid.val)
  unfold fixed.verdict_masks
  refine spec_bind (fromElem_spec _ _ (cloneArray _ (cloneArray _ fun _ => rfl) _) count) fun v hv => ?_
  step as ⟨out, hout⟩
  step as ⟨i, hi⟩
  step as ⟨v1, hv1⟩
  step as ⟨words, hwords⟩
  refine spec_bind (name_spec rid) fun nm hnm => spec_bind ((Sources.hands W _ _ R.cipher k hk).1 nm) fun pc hpc => ?_
  rw [hnm] at hpc
  unfold fixed.verdict_masks_loop0 fixed.verdict_masks_loop1 fixed.verdict_masks_loop2
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec sources.OverE) => v.val.length = j ∧ ∀ s (h : s < v.val.length), Sources.WeighsE k s v.val[s])
    (fun v => v.val.length = k.terms.slots.val ∧ ∀ s (h : s < v.val.length), Sources.WeighsE k s v.val[s]) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · rintro s it it' v hs' e ⟨lv, pv⟩
    simp only [fixed.verdict_masks_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Sources.overE_spec hk s (hs.2.2 ▸ hs')) fun o ho => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, lv], fun t ht => ?_⟩
    simp only [hw, List.getElem_append]
    split
    · exact pv _ _
    · obtain rfl : t = s.val := by simp [hw] at ht; omega
      simpa using ho
  · rintro it it' v e ⟨lv, pv⟩
    simp only [fixed.verdict_masks_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs.2.2 ▸ lv, pv⟩
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec (Usize × Usize)) => runsOf v.val = (List.range j).map fun y => (verdictsAt y, 1))
    (fun v => runsOf v.val = (List.range count.val).map fun y => (verdictsAt y, 1)) _ _ _ (by simp) rfl ?_ ?_) fun runs hr => ?_
  · rintro y it it' v hy e h
    have : v.val.length = y.val := by simpa [runsOf] using congrArg List.length h
    simp only [fixed.verdict_masks_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Sources.verdicts_spec W y (by omega)) fun b hb => ?_
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, runsOf_push, h, hb, List.range_succ, List.map_append]; rfl⟩
  · rintro it it' v e h
    simp only [fixed.verdict_masks_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  have blocks : blocksIn (runsOf runs.val) = count.val := by simp [hr, blocksIn, Function.comp_def]
  have short : Short (runsOf runs.val) := ⟨fun r h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hr ▸ h)
    have := List.mem_range.1 hy
    simp only [verdictsAt, kitAt]; omega, by omega⟩
  refine spec_bind ((Sources.hands W _ _ R.cipher k hk).2 pc _ hpc).1 fun s es => ?_
  have start : ∀ y < count.val, Both σ 0 y out.val.val[y]! := by
    intro y hy
    have zero : ∀ u, HoldsBits σ.deg (Array.repeat 8#usize 0#u128) (upToSet σ u y 0) := fun u => by
      have e : ∀ c : ℕ, ((Array.repeat 8#usize 0#u128).val[c]!).val = 0 := fun c => by
        rw [Array.repeat_val, ← nth_eq]; exact nth_zeros rfl _ _
      exact ⟨fun c _ => e c, fun j _ => by simp only [planePoint, e]; simp [upToSet, bitK]⟩
    rw [hout, hv, getElem!_pos _ _ (by simpa using hy), List.getElem_replicate]
    exact ⟨zero _, zero _⟩
  refine index_loop _ (fun a (x : zeroize.Zeroizing (alloc.vec.Vec (Array (Array U128 8#usize) 2#usize)) × zeroize.Zeroizing (alloc.vec.Vec U64) ×
    seed_engine.pieces.Pieces) => (x.1.val.val.length = count.val ∧ ∀ y < count.val, Both σ a y x.1.val.val[y]!) ∧
      x.2.1.val.val.length = 2 * count.val ∧ Opens x.2.2 k σ.title) _ _ _ _ (by simp)
    ⟨⟨by simp [hout, hv], start⟩, by simp [hwords, hv1, hi], hpc⟩ ?_ ?_
  · rintro a it it' ⟨x, w, q⟩ ha nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have ha : a.val < k.sets.val.length := by simpa [es] using ha
    obtain ⟨hsets, -, hread⟩ := (Sources.hands W _ _ R.cipher k hk).2 q _ h3
    simp only [fixed.verdict_masks_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, readZ, lendZ, alloc.vec.Vec.deref_mut]
    refine spec_bind hsets fun s es => ?_
    have : a.val < s.val.length := es ▸ ha
    step as ⟨U, hU⟩
    have hU : U.val = σ.set a.val := by rw [Source.set, Proof.Gr.nats_at, show σ.keys = k from rfl, ← es, hU, getElem!_pos]
    refine spec_bind ((hread a ha).1 runs.deref w.val (by simpa using short) (by simp [blocks, h2])) fun ⟨q1, v⟩ ⟨hq, hv⟩ => ?_
    rw [deref_val] at hv
    have ahead : Ahead (σ.tape a.val) v.val 0 (runsOf runs.val) := ahead_of_words [] _ hv
    have lv : v.val.length = 2 * count.val := by
      have := congrArg List.length hv
      rw [nats_length, List.length_append, List.length_drop, nats_length, h2, blocks, Refine.SeedEngine.Proof.Pieces.wordsOf_runs,
        Refine.SeedEngine.Proof.Pieces.flat_size _ 2 (fun r => by simp [Mldsa.read]; omega), blocks] at this
      omega
    rw [hr, List.range_eq_range'] at ahead
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Sources.form_spec σ a U hk ha hU) fun V hV => ?_
    refine spec_bind (add_kits_spec (σ := σ) hk ha hc x.val.slice h1 o.deref (by rw [deref_val]; exact ho) U V hU hV _
      ⟨by simpa using lv, fun y hy c hc => by simpa using ahead_kits verdictsAt _ 0 ahead y (by omega) (by omega) c hc⟩) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, hr.1, hr.2, lv, hq⟩
  · rintro it it' ⟨x, w, q⟩ nx ⟨h1, -⟩
    simp only [fixed.verdict_masks_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [es] using h1⟩

theorem point_spec {m : ℕ} (hm : m ≤ 8) (v : Array U128 8#usize) (x) (j : Usize) (hj : j.val < 128) (h : HoldsBits m v x) :
    fixed.point v j ⦃ r => IsE m r (x j.val) ⦄ := by
  unfold fixed.point fixed.point_loop
  refine index_loop _ (fun k (r : U8) => ∀ c, r.val.testBit c = (decide (c < k) && (v.val[c]!).val.testBit j.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' y hc nx p
    have hc : c.val < 8 := hc
    have vl : v.val.length = 8 := v.property
    simp only [fixed.point_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨u, hu⟩
    step as ⟨i1, e1⟩
    step as ⟨i4, e4⟩
    have one : (UScalar.cast .U8 i1 &&& 1#u8).val = ((v.val[c.val]!).val.testBit j.val).toNat := by
      rw [Scalar.and_low (k := 1) rfl, UScalar.cast_val_eq, e1, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by norm_num [UScalarTy.numBits]),
        Nat.toNat_testBit, hu, getElem!_pos v.val c.val (by omega), Nat.pow_one]
    refine ⟨_, rfl, fun d => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, p, e4, one, show U8.size = 2 ^ 8 by simp [U8.size, U8.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_bool_toNat]
    by_cases e : d = c.val
    · subst e; simp [hc]
    · rw [show decide (d < c.val + 1) = decide (d < c.val) from decide_eq_decide.2 (by omega)]
      by_cases g : c.val ≤ d <;> simp [g]; omega
  · rintro it it' y nx p
    simp only [fixed.point_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have lt : y.val < 2 ^ m := Nat.lt_pow_two_of_testBit _ fun c hc => by rw [p, h.1 c hc]; simp
    refine (spec_ok _).2 ⟨_, rfl, lt, ?_⟩
    rw [← h.2 _ hj, inE, Refine.SeedEngine.Proof.digits_eq _ lt, planePoint]
    exact Finset.sum_congr rfl fun c hc => by rw [p, decide_eq_true (show c < (8#usize).val by have := Finset.mem_range.1 hc; simp; omega), Bool.true_and, bitK]

omit X in
theorem cell_of {w count c i k : ℕ} (hc : count ≤ 64 * w) (hi : i < count) :
    (k / count * w + k % count / 64 = c * w + i / 64 ∧ k % count % 64 = i % 64 ∧ 0 < count) ↔ k = c * count + i := by
  have pos : 0 < count := by omega
  have m := Nat.mod_lt k pos
  constructor
  · rintro ⟨h1, h2, -⟩
    have w0 : 0 < w := by omega
    have e : k / count = c := by
      have a := congrArg (· / w) h1
      simp only [Nat.mul_comm _ w, Nat.mul_add_div w0] at a
      rwa [Nat.div_eq_of_lt (a := k % count / 64) (by omega), Nat.div_eq_of_lt (a := i / 64) (by omega)] at a
    rw [e] at h1
    have := Nat.div_add_mod k count
    rw [e, Nat.mul_comm] at this
    omega
  · rintro rfl
    rw [Nat.mul_comm c count, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl, pos⟩

theorem planes_spec (hp : Tabled p) (j : Usize) (hj : j.val < 128) (masks : Slice (Array (Array U128 8#usize) 2#usize)) (slot count : Usize)
    (hc : count.val ≤ 512) (hs : slot.val < p.slots.val) (hm : ∀ i < count.val, p.slots.val * i + slot.val < masks.val.length) :
    fixed.planes p masks (slot, count) j ⦃ r => r.val.length = deg p * ((count.val + 63) / 64) ∧
      lanesOf (deg p) (deg p) count.val r.val = (List.range count.val).map fun i =>
        planePoint (deg p) (masks.val[p.slots.val * i + slot.val]!).val[0]! j.val ⦄ := by
  have big := usize_big
  have z := hp.sizes
  have d := hp.deg_le
  unfold fixed.planes fixed.planes_loop
  simp only [Std.uncurry_apply_pair]
  step as ⟨w, ew⟩
  have ew : w.val = (count.val + 63) / 64 := by rw [ew]; simp
  refine spec_bind (Proof.small_on hp) fun e he => ?_
  have em := he.2.1
  have b1 : e.m.val * w.val ≤ 8 * 8 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, en⟩
  step as ⟨out, hout⟩
  refine spec_bind (Proof.small_on hp) fun e' he' => ?_
  have em' := he'.2.1
  have b2 : e'.m.val * count.val ≤ 8 * 512 := Nat.mul_le_mul (by omega) hc
  step as ⟨n', en'⟩
  let f (c i : ℕ) : Bool := (((masks.val[p.slots.val * i + slot.val]!).val[0]!).val[c]!).val.testBit j.val
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = deg p * w.val ∧ ∀ c < deg p, ∀ i < count.val,
    (nth r.val (c * w.val + i / 64)).testBit (i % 64) = (decide (c * count.val + i < k) && f c i)) _ _ _ _ (by simp)
    ⟨by simp [hout, en, em], fun c _ i _ => by simp [hout, nth_zeros (show (0#u64).val = 0 from rfl)]⟩ ?_ ?_
  · rintro k it it' y hk nx ⟨l, h⟩
    have pos : 0 < count.val := Nat.pos_of_ne_zero fun c => by rw [en', c] at hk; simp at hk
    have cm : k.val / count.val < deg p := (Nat.div_lt_iff_lt_mul pos).2 (by rw [← em', ← en']; exact hk)
    have im := Nat.mod_lt k.val pos
    have inm := hm _ im
    have ml := masks.property
    simp only [fixed.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨c, ec⟩
    step as ⟨i, ei⟩
    rw [← ei] at inm im
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a, ea⟩
    step as ⟨a0⟩
    step as ⟨a1, ea1⟩
    step as ⟨a2, ea2⟩
    step as ⟨u, eu⟩
    step as ⟨i4, e4⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    have cw : c.val * w.val + w.val ≤ deg p * w.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have dw : deg p * w.val ≤ 8 * 8 := em ▸ b1
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨x, back, ex, hback⟩
    have one : (UScalar.cast .U64 i4 &&& 1#u64).val = (f c.val i.val).toNat := by
      have l1 : a1.val.length = 2 := a1.property
      have l2 : a2.val.length = 8 := a2.property
      rw [Scalar.and_low (k := 1) rfl, UScalar.cast_val_eq, e4, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by norm_num [UScalarTy.numBits]),
        Nat.toNat_testBit, eu, ← getElem!_pos a2.val c.val (by omega), ea2, ← getElem!_pos a1.val 0 (by omega), ea1,
        ← getElem!_pos masks.val i2.val (by omega), e2, e1, Nat.pow_one]
    refine ⟨_, rfl, by simp [hback, l], fun c' hc' i' hi' => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    have same := cell_of (w := w.val) (c := c') (k := k.val) (by omega) hi'
    rw [← ec, ← ei] at same
    have old := h c' hc' i' hi'
    split
    · rename_i g
      rw [UScalar.val_or, Nat.testBit_or, ex, ← nth_get, ← g, old, e8, one, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat, e7]
      by_cases q : k.val = c' * count.val + i'
      · obtain ⟨-, q2, -⟩ := same.2 q
        have : c.val = c' ∧ i.val = i' := by
          rw [ec, ei, q, Nat.mul_comm c', Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi']; simp
        rw [this.1, this.2]
        simp [← q, Nat.mod_lt i' (show 0 < 64 by omega)]
      · have : i.val % 64 ≠ i' % 64 := fun x => q (same.1 ⟨by omega, x, pos⟩)
        rw [show decide (c' * count.val + i' < k.val + 1) = decide (c' * count.val + i' < k.val) from decide_eq_decide.2 (by omega)]
        by_cases g : i.val % 64 ≤ i' % 64 <;> simp [g]; omega
    · rename_i g
      have q : k.val ≠ c' * count.val + i' := fun q => g (by have := (same.2 q).1; omega)
      rw [old, show decide (c' * count.val + i' < k.val + 1) = decide (c' * count.val + i' < k.val) from decide_eq_decide.2 (by omega)]
  · rintro it it' y nx ⟨l, h⟩
    simp only [fixed.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ew ▸ l, List.map_congr_left fun i hi => Finset.sum_congr rfl fun c hc => ?_⟩
    have hi := List.mem_range.1 hi
    have hc := Finset.mem_range.1 hc
    have lt : c * count.val + count.val ≤ deg p * count.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    rw [Refine.SeedEngine.Proof.bit_eq, ← ew, show (64 * (c * w.val) + i) / 64 = c * w.val + i / 64 by omega,
      show (64 * (c * w.val) + i) % 64 = i % 64 by omega, ← nth_eq, h c hc i hi, decide_eq_true (by rw [en', em']; omega), Bool.true_and]

omit X in
theorem verdictMasks_holds : VerdictMasks := by
  intro X aes R p hp
  have d := hp.deg_le
  refine ⟨fun k rid count hk hs hc => spec_mono (verdict_masks_spec R hp k rid count hk hs hc) fun r ⟨l, h⟩ => ⟨l, fun y hy => ?_⟩,
    fun j hj => ⟨fun v x => point_spec d.2.1 v x j hj, planes_spec hp j hj⟩⟩
  have := h y (l ▸ hy)
  rw [getElem!_pos r.val.val y hy, Both, show (ofBatch aes k (bytes rid.val)).deg = deg p from hs.deg] at this
  have g : (ofBatch aes k (bytes rid.val)).giving 0 = Finset.range k.sets.val.length := by simp [Source.giving, ofBatch]
  unfold Source.verdictWide Source.verdictSigned Source.form Source.signersForm
  rw [g]
  exact this

end Refine.Frazil.Second
