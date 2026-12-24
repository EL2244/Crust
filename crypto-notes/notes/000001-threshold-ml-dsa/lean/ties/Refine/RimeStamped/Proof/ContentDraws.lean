import Refine.RimeStamped.Proof.ContentFlat
import Rime.Mldsa87.Proof.HashBytes.OffsetRead
/-! # content.rs: digits and fresh offsets from bytes -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Function
open Common hiding fixed
variable {ρ : Row}

abbrev Digit := Array I16 256#usize
theorem base_facts : ∀ ρ ∈ served, Streamed.top ρ < 256 ∧ ∀ b ∈ ρ.bases, 0 < b ∧ b ≤ 9 ∧ b % 2 = 1 ∧ 256 / b * b = Streamed.top ρ := by
  decide +kernel
theorem base_at {l : List U8} (hb : nats l = ρ.bases) {a : ℕ} (ha : a < ρ.m) : (l[a]!).val = ρ.bases[a] := by
  have : a < l.length := by rw [← nats_length, hb]; exact ha
  rw [getElem!_pos l _ this]; simp only [← hb, nats, List.getElem_map]
variable (hρ : ρ ∈ served) (bases : Slice U8) (hb : nats bases.val = ρ.bases)
include hρ hb
theorem top_spec : content.top bases ⦃ r => r.val = Streamed.top ρ ⦄ := by
  obtain ⟨t, f⟩ := base_facts ρ hρ
  obtain ⟨-, -, -, -, -, -, m24, -⟩ := sizes ρ hρ
  have l : bases.val.length = ρ.m := by rw [← nats_length, hb]
  unfold content.top content.top_loop
  refine index_loop _ (fun j (x : U32) => x.val = if j = 0 then 256 else Streamed.top ρ) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e h
    have hi' : i.val < ρ.m := by simpa [l] using hi
    obtain ⟨b0, b9, -, bt⟩ := f _ (List.getElem_mem hi')
    rw [← base_at hb hi'] at b0 b9 bt
    unfold content.top_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index bases i (l ▸ hi')) fun u hu => ?_
    have c : (UScalar.cast .U32 u).val = u.val := by simp
    rw [← hu] at b0 b9 bt
    step as ⟨v, hv⟩
    refine spec_bind (slice_index bases i (l ▸ hi')) fun u' hu' => ?_
    obtain rfl : u' = u := hu'.trans hu.symm
    step as ⟨w, hw⟩
    have ew : w.val = Streamed.top ρ := by rw [hw, hv, c, ← bt]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by omega), ew]⟩
    · rename_i n
      have n : ¬ w.val < x.val := n
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by omega)]; split at h <;> omega⟩
  · intro it it' x e h
    unfold content.top_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.trans (if_neg (by rw [Slice.len_val]; show ¬ bases.val.length = 0; omega))⟩
theorem put_least_spec (out : alloc.vec.Vec Digit) (ho : out.val.length ≤ 2 ^ 20) :
    content.put_least bases out ⦃ r => ∃ z, r.val = out.val ++ z ∧ z.length = ρ.m ∧
      ∀ a : Fin ρ.m, ∀ p < 256, ((z[a.val]!).val[p]!).val = -((ρ.bases[a.val]'a.isLt / 2 : ℕ) : ℤ) ⦄ := by
  have := Sess.big
  obtain ⟨-, -, -, -, -, -, -, m48, -⟩ := sizes ρ hρ
  have l : bases.val.length = ρ.m := by rw [← nats_length, hb]
  unfold content.put_least content.put_least_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec Digit) => ∃ z : List Digit, r.val = out.val ++ z ∧ z.length = j ∧
      ∀ a : Fin ρ.m, a.val < j → ∀ p < 256, ((z[a.val]!).val[p]!).val = -((ρ.bases[a.val]'a.isLt / 2 : ℕ) : ℤ)) _ _ _ _ (by simp) ⟨[], by simp, rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨z, h1, h2, h3⟩
    have hi' : i.val < ρ.m := by simpa [l] using hi
    unfold content.put_least_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index bases i (l ▸ hi')) fun u hu => ?_
    step as ⟨v, hv⟩
    have c : (UScalar.hcast .I16 v).val = v.val := by
      have : v.val < 128 := by scalar_tac
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
    step as ⟨w, hw⟩
    have : r.val.length = out.val.length + i.val := by rw [h1, List.length_append, h2]
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, z ++ [_], by rw [hr', h1, List.append_assoc], by simp [h2], fun a ha p hp => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c' | c'
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h3 a c' p hp
    · obtain rfl : a = ⟨i.val, hi'⟩ := Fin.ext c'
      rw [List.getElem!_append_right _ _ _ (by omega), h2, Nat.sub_self, List.getElem!_cons_zero, Steer.repeat_get _ _ hp, hw, c, hv, hu,
        base_at hb hi']
  · rintro it it' r e ⟨z, h1, h2, h3⟩
    unfold content.put_least_loop.body
    simp only [e, bind_tc_ok]
    have : z.length = ρ.m := by simpa [l] using h2
    exact (spec_ok _).2 ⟨_, rfl, z, h1, this, fun a => h3 a (by simp [l])⟩
theorem add_kept_spec (b : Slice U8) (d : Slice Digit) (hd : d.val.length = ρ.m)
    (h0 : ∀ j < 256 * ρ.m, |(flatAt d.val j).val| ≤ 8) : content.add_kept bases b d ⦃ r => r.val.length = ρ.m ∧ ∀ j < 256 * ρ.m,
      (flatAt r.val j).val = (flatAt d.val j).val + ((((bytes b.val).filter (·.val < Streamed.top ρ)).getD j 0).val % ρ.bases.getD (j / 256) 0 : ℕ) ⦄ := by
  have := Sess.big
  obtain ⟨t, f⟩ := base_facts ρ hρ
  obtain ⟨-, -, -, -, -, -, -, m48, -⟩ := sizes ρ hρ
  have l : bases.val.length = ρ.m := by rw [← nats_length, hb]
  let K (x : ℕ) : Bytes := ((bytes b.val).take x).filter (·.val < Streamed.top ρ)
  unfold content.add_kept content.add_kept_loop
  refine spec_bind (top_spec hρ bases hb) fun top ht => ?_
  refine index_loop _ (fun x (s : Slice Digit × Usize) => s.1.val.length = ρ.m ∧ s.2.val = min (K x).length (256 * ρ.m) ∧
    ∀ j < 256 * ρ.m, (flatAt s.1.val j).val = (flatAt d.val j).val + (((K x).getD j 0).val % ρ.bases.getD (j / 256) 0 : ℕ)) _ _ _ _ (by simp)
    ⟨hd, by simp [K], fun j _ => by simp [K]⟩ ?_ ?_
  · rintro x it it' ⟨s, a⟩ hx e ⟨h1, h2, h3⟩
    have hx' : x.val < b.val.length := by simpa using hx
    dsimp only at h1 h2 h3
    unfold content.add_kept_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index b x hx') fun u hu => ?_
    have c : (UScalar.cast .U32 u).val = u.val := by simp
    have nx : K (x.val + 1) = K x.val ++ if u.val < Streamed.top ρ then [byte u] else [] := by
      simp only [K]
      rw [List.take_add_one, List.filter_append, bytes, List.getElem?_map, List.getElem?_eq_getElem hx', ← getElem!_pos b.val _ hx', ← hu]
      by_cases h : u.val < Streamed.top ρ <;> simp [h, byte_val]
    split
    · rename_i k
      have k : u.val < Streamed.top ρ := by rw [← ht, ← c]; exact k
      rw [if_pos k] at nx
      step as ⟨n, hn⟩
      have hn' : n.val = 256 * ρ.m := by simpa [l] using hn
      split
      · rename_i k2
        have k2 : a.val < 256 * ρ.m := hn' ▸ k2
        have ea : a.val = (K x.val).length := by omega
        refine spec_bind (slice_index b x hx') fun u' hu' => ?_
        obtain rfl : u' = u := hu'.trans hu.symm
        step as ⟨i, hi⟩
        have hi' : i.val < ρ.m := by omega
        refine spec_bind (slice_index bases i (l ▸ hi')) fun y hy => ?_
        obtain ⟨b0, b9, -⟩ := f _ (List.getElem_mem hi')
        have ey : y.val = ρ.bases[i.val] := hy ▸ base_at hb hi'
        step as ⟨z, hz⟩
        have z9 : z.val < 9 := by rw [hz]; exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
        have cz : (UScalar.hcast .I16 z).val = z.val := by
          rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
        step as ⟨i2, hi2⟩
        step as ⟨k3, hk3⟩
        refine spec_bind (slice_index s i2 (by omega)) fun r hr => spec_bind (array_index r k3 (by show _ < 256; omega)) fun w hw => ?_
        have ew : w.val = (flatAt d.val a).val := by
          rw [hw, hr, hi2, hk3]; refine (h3 a k2).trans ?_
          rw [List.getD_eq_default _ _ ea.ge]; simp
        have := abs_le.1 (h0 a k2)
        step as ⟨w', hw'⟩
        step as ⟨r1, back, hr1, hback⟩
        step as ⟨r2, hr2⟩
        step as ⟨a1, ha1⟩
        have es : (back r2).val = s.val.set i2.val ((s.val[i2.val]!).set k3 w') := by rw [hback, hr2, hr1, getElem!_pos s.val _ (by omega)]; simp
        refine ⟨_, rfl, by rw [es, List.length_set, h1], by rw [nx, List.length_append, ha1]; simp; omega, fun j hj => ?_⟩
        dsimp only
        rw [es, flatAt_set _ (by omega) hi2 hk3, nx]
        split_ifs with q
        · rw [q, hw', ew, cz, hz, ey, List.getD_append_right _ _ _ _ ea.ge, ea, Nat.sub_self, List.getD_cons_zero, byte_val, ← ea, ← hi,
            List.getD_eq_getElem _ _ hi']
        · rw [h3 j hj]
          rcases Nat.lt_or_ge j (K x.val).length with v | v
          · rw [List.getD_append _ _ _ _ v]
          · rw [List.getD_eq_default (K x.val) _ v, List.getD_eq_default (K x.val ++ _) _ (by simp; omega)]
      · rename_i k2
        have k2 : ¬ a.val < 256 * ρ.m := hn' ▸ k2
        refine (spec_ok _).2 ⟨_, rfl, h1, by rw [nx, List.length_append]; dsimp only; omega, fun j hj => ?_⟩
        rw [nx, List.getD_append _ _ _ _ (by omega)]; exact h3 j hj
    · rename_i k
      have k : ¬ u.val < Streamed.top ρ := by rw [← ht, ← c]; exact k
      rw [if_neg k, List.append_nil] at nx
      exact (spec_ok _).2 ⟨_, rfl, h1, nx ▸ h2, nx ▸ h3⟩
  · rintro it it' ⟨s, a⟩ e ⟨h1, -, h3⟩
    unfold content.add_kept_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    simpa only [K, List.take_of_length_le (show (bytes b.val).length ≤ (Slice.len b).val by simp)] using h3
omit hρ hb

/-! ## The fresh offset -/
theorem number_testBit : ∀ (x : Bytes) (i : ℕ), (Rust.number x).testBit i = (x.getD (i / 8) 0).val.testBit (i % 8)
  | [], i => by simp [Rust.number]
  | a :: x, i => by
    rw [number_cons, show a.val + 256 * Rust.number x = 2 ^ 8 * Rust.number x + a.val by ring, Nat.testBit_two_pow_mul_add _ a.isLt]
    split
    · rw [show i / 8 = 0 by omega, List.getD_cons_zero, Nat.mod_eq_of_lt ‹_›]
    · rw [number_testBit, show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ, show (i - 8) % 8 = i % 8 by omega]
/-- The words of the string of an offset, mod 2,048. -/
def wordsOf (b : Array U8 816#usize) : List ℕ := (Streamed.words (fixed 816 b.val)).map (· % 2048)
theorem wordsOf_length (b) : (wordsOf b).length = 403 := by simp [wordsOf, Streamed.words]
theorem word_spec (b : Array U8 816#usize) (a : Usize) (h : a.val < 403) : content.word b a ⦃ r => r.val = (wordsOf b)[a.val]! ⦄ := by
  have := Sess.big
  unfold content.word
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (array_index b i1 (by show _ < 816; omega)) fun u hu => ?_
  step as ⟨j, hj⟩
  step as ⟨j1, hj1⟩
  refine spec_bind (array_index b j1 (by show _ < 816; omega)) fun v hv => ?_
  have cu : (UScalar.cast .Usize u).val = u.val := by simp
  have cv : (UScalar.cast .Usize v).val = v.val := by simp
  have : u.val < 256 ∧ v.val < 256 := by scalar_tac
  step as ⟨w, hw⟩
  step as ⟨z, hz⟩
  step as ⟨r, hr⟩
  rw [hr, hz, hw, cu, cv, getElem!_pos _ _ (by rw [wordsOf_length]; exact h)]
  simp only [wordsOf, Streamed.words, List.getElem_map, List.getElem_range, Rime.le, Fin.sum_univ_two, B.slice]
  rw [dif_pos (by simp; omega), dif_pos (by simp; omega), fixed_get (n := 816) _ b.property, fixed_get (n := 816) _ b.property, hu, hv, hi1, hi, hj1, hj]
  simp only [Fin.val_zero, Fin.val_one, add_zero, pow_zero, mul_one, pow_one, show 10 + 2 * a.val + 1 = 11 + 2 * a.val by omega, mul_comm 256]
theorem scan_spec (b : Array U8 816#usize) (a last : Usize) (h : a.val ≤ 403) : content.scan b a last ⦃ r => a.val ≤ r.val ∧ r.val ≤ 403 ∧
    (wordsOf b).drop r.val = ((wordsOf b).drop a.val).dropWhile (last.val < ·) ⦄ := by
  have W : content.WORDS.val = 403 := by unfold content.WORDS; rfl
  have := Sess.big
  unfold content.scan content.scan_loop
  refine loop.spec_decr_nat (fun x : Usize => 403 - x.val) (fun x => a.val ≤ x.val ∧ x.val ≤ 403 ∧
    ((wordsOf b).drop x.val).dropWhile (last.val < ·) = ((wordsOf b).drop a.val).dropWhile (last.val < ·)) _ _ _ ?_ ⟨le_rfl, h, rfl⟩
  rintro x ⟨h1, h2, h3⟩
  unfold content.scan_loop.body
  split
  · rename_i c
    have c : x.val < 403 := W ▸ c
    refine spec_bind (word_spec b x c) fun w hw => ?_
    have d : (wordsOf b).drop x.val = w.val :: (wordsOf b).drop (x.val + 1) := by
      rw [hw, getElem!_pos _ _ (by rw [wordsOf_length]; exact c), List.drop_eq_getElem_cons]
    split
    · rename_i k
      have k : last.val < w.val := k
      step as ⟨y, hy⟩
      exact ⟨by omega, by omega, by rw [← h3, d, hy, List.dropWhile_cons_of_pos (by simpa using k)], by omega⟩
    · rename_i k
      have k : ¬ last.val < w.val := k
      exact (spec_ok _).2 ⟨h1, h2, by rw [← h3, d, List.dropWhile_cons_of_neg (by simpa using k)]⟩
  · rename_i c
    have c : ¬ x.val < 403 := W ▸ c
    exact (spec_ok _).2 ⟨h1, h2, by rw [← h3, List.drop_of_length_le (by rw [wordsOf_length]; omega)]; rfl⟩
/-- The polynomials hold the signs f. -/
def HoldsSigns (y : List Poly) (f : ℕ → SignType) : Prop := y.length = 7 ∧ ∀ p < 1792, coef y p = f p
theorem set_entry_spec (b : Array U8 816#usize) (e a : Usize) (y : Slice Poly) (he : e.val < 80) (ha : a.val ≤ 403) {f : ℕ → SignType}
    (hy : HoldsSigns y.val f) : content.set_entry b e a y ⦃ a' y' => a'.val ≤ 403 ∧
      let s := Streamed.place (Rime.le (B.take 10 (fixed 816 b.val))) ((wordsOf b).drop a.val, f) e.val
      s.1 = (wordsOf b).drop a'.val ∧ HoldsSigns y'.val s.2 ⦄ := by
  have W : content.WORDS.val = 403 := by unfold content.WORDS; rfl
  have := Sess.big
  have ly := hy.1
  unfold content.set_entry
  step as ⟨last, hl⟩
  refine spec_bind (scan_spec b a last ha) fun found ⟨f1, f2, f3⟩ => ?_
  rw [hl] at f3
  refine spec_bind (Pₘ := fun x : Usize => x.val = ((wordsOf b).drop found.val).headD (1712 + e.val) ∧ x.val ≤ 1712 + e.val) ?_ fun x ⟨hx, xl⟩ => ?_
  · split
    · rename_i c
      have c : found.val < 403 := W ▸ c
      refine spec_mono (word_spec b found c) fun w hw => ?_
      have d : (wordsOf b).drop found.val = w.val :: (wordsOf b).drop (found.val + 1) := by
        rw [hw, getElem!_pos _ _ (by rw [wordsOf_length]; exact c), List.drop_eq_getElem_cons]
      have := List.head?_dropWhile_not (fun z => decide (1712 + e.val < z)) ((wordsOf b).drop a.val)
      rw [← f3, d] at this
      exact ⟨by rw [d]; rfl, by simpa using this⟩
    · rename_i c
      have c : ¬ found.val < 403 := W ▸ c
      exact (spec_ok _).2 ⟨by rw [List.drop_of_length_le (by rw [wordsOf_length]; omega), hl]; rfl, hl.le⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨k, hk⟩
  refine spec_bind (slice_index y i (by omega)) fun r hr => spec_bind (array_index r k (by show _ < 256; omega)) fun u hu => ?_
  have eu : u.val = f x.val := by rw [← hy.2 _ (by omega), hu, hr, hi, hk]; rfl
  step as ⟨i3, hi3⟩
  step as ⟨k3, hk3⟩
  step as ⟨r1, back, hr1, hback⟩
  step as ⟨r2, hr2⟩
  have es : (back r2).val = y.val.set i3.val ((y.val[i3.val]!).set k3 u) := by rw [hback, hr2, hr1, getElem!_pos y.val _ (by omega)]; simp
  step as ⟨j, hj⟩
  refine spec_bind (array_index b j (by show _ < 816; omega)) fun v hv => ?_
  step as ⟨j7, hj7⟩
  step as ⟨w, hw, _⟩
  have bit : (w &&& 1#u8).val = if (Rime.le (B.take 10 (fixed 816 b.val))).testBit e.val then 1 else 0 := by
    rw [le_number, take_fixed (n := 816) _ b.property (by norm_num), number_testBit, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ (by simp; omega), ← getElem!_pos (bytes b.val) _ (by simp; omega), bytes_get, byte_val, ← hj, ← hv,
      UScalar.val_and, hw, hj7, Nat.testBit]
    show _ &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (v.val >>> (e.val % 8)) with z | z <;> simp [z]
  have c : (UScalar.hcast .I32 (w &&& 1#u8)).val = (w &&& 1#u8).val := by
    rw [UScalar.hcast_val_eq]; exact wrap32 (by rw [bit]; split <;> norm_num)
  have b01 : (w &&& 1#u8).val ≤ 1 := by rw [bit]; split <;> norm_num
  step as ⟨z, hz⟩
  step as ⟨z1, hz1⟩
  step as ⟨i4, hi4⟩
  step as ⟨k4, hk4⟩
  have l1 : (back r2).val.length = 7 := by rw [es, List.length_set, ly]
  step as ⟨r3, back1, hr3, hback1⟩
  step as ⟨_, back2, _, hback2⟩
  have fin : HoldsSigns (back1 (back2 z1)).val
      (Streamed.place (Rime.le (B.take 10 (fixed 816 b.val))) ((wordsOf b).drop a.val, f) e.val).2 := by
    have e2 : (back1 (back2 z1)).val = (back r2).val.set i4.val (((back r2).val[i4.val]!).set k4 z1) := by
      rw [hback1, hback2, hr3, getElem!_pos (back r2).val _ (by omega)]; simp
    refine ⟨by rw [e2, List.length_set, l1], fun p hp => ?_⟩
    simp only [Streamed.place, ← f3, ← hx]
    rw [e2, coef_flat, flatAt_set _ (by omega) hi4 hk4, update_apply]
    split_ifs with q s
    · rw [hz1, hz, c, bit, if_pos s]; rfl
    · rw [hz1, hz, c, bit, if_neg s]; rfl
    all_goals
      rw [es, flatAt_set _ (by omega) hi3 hk3, hl, update_apply]
      split_ifs
      exacts [eu, hy.2 p hp]
  split
  · rename_i c
    have c : found.val < 403 := W ▸ c
    step as ⟨n, hn⟩
    exact ⟨by omega, by simp only [Streamed.place, ← f3, hn, List.tail_drop], fin⟩
  · rename_i c
    have c : ¬ found.val < 403 := W ▸ c
    refine (spec_ok _).2 ⟨W.le, ?_, fin⟩
    simp only [Streamed.place, ← f3, W]
    rw [List.drop_of_length_le (by rw [wordsOf_length]; omega), List.drop_of_length_le (by rw [wordsOf_length])]; rfl
theorem fresh_loop_spec (b : Array U8 816#usize) (y : alloc.vec.Vec Poly) (hy : HoldsSigns y.val fun _ => 0) :
    content.fresh_loop ⟨0#usize, 80#usize⟩ b y 0#usize
      ⦃ r => r.val.length = 7 ∧ In (-1) 2 r.val ∧ vz 7 r.val = (Streamed.offsetOf (fixed 816 b.val)).vec ⦄ := by
  unfold content.fresh_loop
  refine index_loop _ (fun e (s : alloc.vec.Vec Poly × Usize) => s.2.val ≤ 403 ∧
    let t := (List.range e).foldl (Streamed.place (Rime.le (B.take 10 (fixed 816 b.val)))) (wordsOf b, fun _ => 0)
    t.1 = (wordsOf b).drop s.2.val ∧ HoldsSigns s.1.val t.2) _ _ _ _ (by decide) ⟨by simp, rfl, hy⟩ ?_ ?_
  · rintro e it it' ⟨s, a⟩ he n ⟨h1, h2, h3⟩
    unfold content.fresh_loop.body
    simp only [n, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (set_entry_spec b e a s.slice he h1 h3) ?_
    rintro ⟨a', s'⟩ ⟨g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, g1, ?_⟩
    dsimp only at h2 ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rwa [← h2] at g2
  · rintro it it' ⟨s, a⟩ n ⟨-, -, h3⟩
    unfold content.fresh_loop.body
    simp only [n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h3.1, in_iff.2 fun i hi => ?_, funext fun p => ?_⟩
    · rw [h3.2 i (by rw [h3.1] at hi; omega)]
      generalize (List.foldl _ _ _ : List ℕ × (ℕ → SignType)).2 i = t
      cases t <;> decide
    · rw [Streamed.offsetOf, dif_pos (Streamed.spread_weight _)]
      rw [Offsets.vec, vz, h3.2 p p.isLt]
      simp only [Streamed.spread, wordsOf, show (80#usize).val = 80 from rfl]
end Rime.Mldsa87.StampedTie
