-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.WordList
import Refine.Flat203.Proof.Math.RegBytes
import Refine.FlatRegistered.Statement.Suite
import Refine.Flat.Proof.Scalars
import Refine.Flat.Proof.Loops
import Rust.Std.SpecBits
import Rust.FlatVerifyRegistered.Funs.RegisteredHeader
import Rust.FlatVerifyRegistered.Funs.RegisteredStatement
/-! # Labels, the message and the known words of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite)
open Aggregate.Registered (Sys countOf digestWords)
open Aggregate.Reader (wordsOf)
open Aggregate.Iop.MessageClaim (sw)

/-- The parsed header holds what the words cb give. -/
structure HeaderIs (h : registered.header.Header) (cb : List Word) : Prop where
  keys : h.keys.val = countOf cb ∧ 1 ≤ countOf cb ∧ countOf cb ≤ 2 ^ 14
  n : h.n.val = ((listOf []).seen cb).n
  named : wds h.name.val ++ wds h.root.val = (cb.drop 1).take (8 + suite.hw)
  label : ∀ i : Usize, i.val < countOf cb → h.label i ⦃ x => x.val = Aggregate.Registered.labelOf cb (8 + suite.hw) h.n.val i.val ∧ x.val < 2 ^ h.n.val ⦄

/-- The bits of an index are at most 14, and they hold each index of a list that is not too long. -/
theorem index_bits (v : Aggregate.Registered.Claim) : 6 ≤ v.n ∧ v.n ≤ 14 ∧ (v.keys.length ≤ 2 ^ 14 → v.keys.length ≤ 2 ^ v.n) := by
  unfold Aggregate.Registered.Claim.n
  simp only [List.find?_cons, List.find?_nil]
  repeat' split
  all_goals simp_all
theorem bits_congr {v v' : Aggregate.Registered.Claim} (h : v.keys.length = v'.keys.length) : v.n = v'.n := by
  unfold Aggregate.Registered.Claim.n
  rw [h]
theorem seen_length (v : Aggregate.Registered.Claim) (cb : List Word) : (v.seen cb).keys.length = countOf cb := List.length_replicate
theorem HEAD_spec : registered.header.HEAD ⦃ r => r.val = 9 + suite.hw ⦄ := by
  unfold registered.header.HEAD registered.header.NAME_WORDS transcript.whole.DIGEST
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha]
  rfl
theorem labels_hw_le : suite.hw ≤ 8 := Fact.out

theorem label_in_spec (w : Slice U64) (n i : Usize) (hn : n.val ≤ 14) (hi : i.val < 2 ^ 14)
    (h : 9 + suite.hw + n.val * i.val / 64 < w.length) : registered.header.label_in w n i ⦃ x =>
      x.val = Nat.ofDigits (2 ^ 64) (((wds w.val).drop (1 + (8 + suite.hw))).map Fin.val) / 2 ^ (n.val * i.val) % 2 ^ n.val ⦄ := by
  have m : n.val * i.val ≤ 14 * 2 ^ 14 := Nat.mul_le_mul hn hi.le
  have big := Rust.usize_big
  have hw := labels_hw_le
  have g (k : ℕ) : (((wds w.val).drop (1 + (8 + suite.hw))).map Fin.val).getD k 0 = (w.val.getD (9 + suite.hw + k) 0#u64).val := by
    simp only [wds, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
      show 1 + (8 + suite.hw) + k = 9 + suite.hw + k by omega]
    cases w.val[9 + suite.hw + k]? <;> rfl
  rw [Flat203.field_two _ (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt) _ _ (by omega), g, g]
  unfold registered.header.label_in
  step as ⟨a, ha⟩
  step as ⟨q, hq⟩
  step with HEAD_spec as ⟨c, hc⟩
  step as ⟨word, hword⟩
  step as ⟨a', ha'⟩
  step as ⟨bit, hbit⟩
  step as ⟨i4, h4⟩
  have ew : word.val = 9 + suite.hw + n.val * i.val / 64 := by rw [hword, hc, hq, ha]
  refine WP.spec_bind (Pₘ := fun x : U64 => x = w.val.getD (word.val + 1) 0#u64) ?_ fun next hnext => ?_
  · split
    · step as ⟨i6, h6⟩
      step as ⟨x, hx⟩
      rw [hx, List.getD_eq_getElem _ _ (by scalar_tac)]
      simp [h6]
    · exact (WP.spec_ok _).2 (List.getD_eq_default _ _ (by scalar_tac)).symm
  step as ⟨low, hlow⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i9, h9, _⟩
  step as ⟨i11, h11, _⟩
  have p : 2 ^ n.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) hn
  have p1 : 1 ≤ 2 ^ n.val := Nat.one_le_two_pow
  step as ⟨i13, h13, _⟩
  have e13 : i13.val = 2 ^ n.val := by
    rw [h13, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U16.size, U16.numBits]; omega)]
  step as ⟨i14, h14⟩
  have nl : next.val < 2 ^ 64 := next.hBounds
  have e9 : i9.val = next.val * 2 ^ 64 := by
    rw [h9, cast128_val, size128, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by show next.val * 2 ^ 64 < 2 ^ 128; omega)
  rw [UScalar.val_and, h14, e13, Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq, h11,
    Rust.Scalar.or_high (k := 64) (by rw [cast128_val]; exact low.hBounds) e9, cast128_val, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by show n.val ≤ 16; omega)), hbit, ha', hnext, hlow, ← Nat.add_assoc, ← ew,
    List.getD_eq_getElem w.val (n := word.val) _ (by scalar_tac)]

theorem labels_in_spec (w : Slice U64) (n c : Usize) (hn : 1 ≤ n.val ∧ n.val ≤ 14) (hc : c.val ≤ 2 ^ 14)
    (h : 9 + suite.hw + (n.val * c.val + 63) / 64 ≤ w.length) : registered.header.labels_in w n c ⦃ v =>
      v.length = c.val ∧ ∀ i < c.val, v.val[i]!.val =
        Nat.ofDigits (2 ^ 64) (((wds w.val).drop (1 + (8 + suite.hw))).map Fin.val) / 2 ^ (n.val * i) % 2 ^ n.val ⦄ := by
  have big := Rust.usize_big
  unfold registered.header.labels_in registered.header.labels_in_loop
  refine Rust.range_loop _ c.val (fun k (v : alloc.vec.Vec U16) => v.length = k ∧ ∀ i < k, v.val[i]!.val =
    Nat.ofDigits (2 ^ 64) (((wds w.val).drop (1 + (8 + suite.hw))).map Fin.val) / 2 ^ (n.val * i) % 2 ^ n.val)
    _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨l, hv⟩
    simp only [registered.header.labels_in_loop.body, e, bind_tc_ok]
    have m : n.val * (i.val + 1) ≤ n.val * c.val := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at m
    step with label_in_spec w n i hn.2 (by omega) (by omega) as ⟨x, hx⟩
    have l' : v.val.length = i.val := l
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l'], fun j hj => ?_⟩
    rw [hv']
    by_cases f : j = i.val
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp [f, l', hx]
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val j (by omega)]
      exact hv j (by omega)
  · intro it v e hv
    simp only [registered.header.labels_in_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hv⟩

theorem require_apart_spec {h cb} (hh : HeaderIs h cb) (ix : Slice Usize) (s : Finset ℕ) (hs : s ⊆ range (countOf cb))
    (hi : ix.val.map (·.val) = s.sort (· ≤ ·)) : h.require_apart ix ⦃ r => match r with
      | .Ok _ => Set.InjOn (Aggregate.Registered.labelOf cb (8 + suite.hw) h.n.val) s
      | .Err e => e = .Address ∧ ¬ Set.InjOn (Aggregate.Registered.labelOf cb (8 + suite.hw) h.n.val) s ⦄ := by
  set f := Aggregate.Registered.labelOf cb (8 + suite.hw) h.n.val
  have hn : h.n.val ≤ 14 := hh.n ▸ (index_bits _).2.1
  have mem (j : ℕ) (hj : j < ix.val.length) : ix.val[j].val ∈ s := by
    rw [← Finset.mem_sort (· ≤ ·), ← hi]; exact List.mem_map_of_mem (List.getElem_mem hj)
  have nd : (ix.val.map (·.val)).Nodup := hi ▸ s.sort_nodup _
  have key : Set.InjOn f s ↔ ∀ j (hj : j < ix.val.length) i (hi' : i < j), f ix.val[i].val ≠ f ix.val[j].val := by
    refine ⟨fun H j hj i hi' e => ?_, fun H a ha b hb e => ?_⟩
    · have := H (mem i (by omega)) (mem j hj) e
      have := (List.nodup_iff_injective_getElem.1 nd) (a₁ := ⟨i, by simp; omega⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using this)
      simp at this; omega
    · rw [Finset.mem_coe, ← Finset.mem_sort (· ≤ ·), ← hi] at ha hb
      obtain ⟨i, h1, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, h2, rfl⟩ := List.getElem_of_mem hb
      simp only [List.getElem_map, List.length_map] at e h1 h2 ⊢
      rcases lt_trichotomy i j with c | rfl | c
      · exact absurd e (H j h2 i c)
      · rfl
      · exact absurd e.symm (H i h1 j c)
  unfold registered.header.Header.require_apart registered.header.Header.apart registered.header.Header.apart_loop
  refine WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ Set.InjOn f s) ?_ fun b hb => ?_
  · step with shl_one h.n (by omega) as ⟨N, hN⟩
    step with alloc.vec.from_elem_spec core.clone.CloneBool false N rfl as ⟨t, ht, ht'⟩
    refine Rust.span_loop Rust.stepsSize _ (fun k (v : alloc.vec.Vec Bool) => v.val.length = 2 ^ h.n.val ∧
      (∀ j (hj : j < ix.val.length), j < k → ∀ i (hi' : i < j), f ix.val[i].val ≠ f ix.val[j].val) ∧
      ∀ x, v.val[x]? = some true ↔ ∃ i, ∃ hi' : i < ix.val.length, i < k ∧ f ix.val[i].val = x) _ _ _ _
      ⟨by simp [ht, hN], by simp, by simp [ht, List.getElem?_replicate]⟩ ?_ ?_
    · rintro j it it' v - hj e ⟨l, h1, h2⟩
      have hj : j.val < ix.val.length := by simpa using hj
      simp only [registered.header.Header.apart_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step with hh.label x (by rw [hx]; exact mem_range.1 (hs (mem _ hj))) as ⟨y, hy, hy'⟩
      rw [if_neg (by scalar_tac)]
      step as ⟨b, hb⟩
      have hb' : v.val[y.val]? = some b := by rw [hb]; exact List.getElem?_eq_getElem _
      rw [hx] at hy
      cases b
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨z, back, _, hback⟩
        refine .inl ⟨_, rfl, by simp [hback, l], fun k hk c i hi' => ?_, fun u => ?_⟩
        · by_cases d : k = j.val
          · subst d
            intro q
            have := (h2 y.val).2 ⟨i, by omega, hi', q.trans hy.symm⟩
            simp [hb'] at this
          · exact h1 k hk (by omega) i hi'
        · rw [hback, alloc.vec.Vec.set_val_eq, List.getElem?_set]
          split_ifs with c d
          · exact iff_of_true rfl ⟨_, hj, by omega, c ▸ hy.symm⟩
          · omega
          · rw [h2]
            refine ⟨fun ⟨i, a, b, d⟩ => ⟨i, a, by omega, d⟩, fun ⟨i, a, b, d⟩ => ⟨i, a, ?_, d⟩⟩
            by_contra g
            obtain rfl : i = j.val := by omega
            exact c (hy.trans d)
      · obtain ⟨i, a, c, d⟩ := (h2 _).1 hb'
        exact (WP.spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun H => key.1 H _ hj i c (d.trans hy)⟩)
    · rintro it it' v e ⟨-, h1, -⟩
      simp only [registered.header.Header.apart_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, iff_of_true rfl (key.2 fun j hj => h1 j hj (by simpa using hj))⟩
  · cases b
    · exact (WP.spec_ok _).2 ⟨rfl, fun H => by simpa using hb.2 H⟩
    · exact (WP.spec_ok _).2 (hb.1 rfl)

theorem xor_set (l : List U8) (k : ℕ) (hk : k < l.length) (c : U8) (p : ℕ) :
    ((l.set k (l[k] ^^^ c)).getD p 0#u8).val = (l.getD p 0#u8).val ^^^ if p = k then c.val else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with a b d
  · subst a; simp [hk]
  · omega
  · omega
  · simp

theorem public_words_spec (message : Slice U8) : registered.statement.public_words message ⦃ r => match r with
    | none => 207 < message.length
    | some w => message.length ≤ 207 ∧ ∀ i < 27, w.val[i]!.bv = sw (bytes message.val) i ⦄ := by
  unfold registered.statement.public_words registered.statement.MAX_MESSAGE_BYTES registered.statement.SHORT_MESSAGE_BYTES
    registered.statement.PUBLIC_WORDS
  dsimp only
  split
  · exact (WP.spec_ok _).2 (by scalar_tac)
  have hm : message.val.length ≤ 207 := by scalar_tac
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨s1, hs1⟩
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨b2, hb2⟩
  have ml : message.len.val = message.val.length := by simp
  have b0 (p : ℕ) : (back s1).val.getD p 0#u8 = message.val.getD p 0#u8 := by
    by_cases d : p < 208
    · rw [List.getD_eq_getElem _ _ (by simpa using d), ← getElem!_pos (back s1).val p (by simpa using d), h3, hs1]
      by_cases c : p < message.val.length
      · rw [List.getD_eq_getElem _ _ c, ← getElem!_pos message.val p c]
        simp_lists
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [Array.repeat_val]
        simp_lists
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
  refine WP.spec_bind (Pₘ := fun x : Usize × U64 => x.1.val = (if message.val.length ≤ 71 then 71 else 207) ∧
    x.2.bv = if 71 < message.val.length then BitVec.allOnes 64 else 0) ?_ ?_
  · split
    · exact (WP.spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, by rw [if_pos (by scalar_tac)]; rfl⟩
    · exact (WP.spec_ok _).2 ⟨by rw [if_pos (by scalar_tac)]; rfl, by rw [if_neg (by scalar_tac)]; rfl⟩
  rintro ⟨last, flag⟩ ⟨hl, hf⟩
  dsimp only at hl hf ⊢
  have ll : last.val < 208 ∧ message.val.length ≤ last.val := by rw [hl]; split <;> omega
  step as ⟨a', ha'⟩
  step as ⟨b3, hb3⟩
  step as ⟨k, hk⟩
  step as ⟨s2, back', g1, g2, g3⟩
  step with statement_words_spec b3.to_slice (by simp) as ⟨v, hv⟩
  have lv : v.val.length = 26 := by
    have := congrArg List.length hv
    rw [wds_length, Math.Check.length_wordsOf, bytes_length] at this
    simpa using this
  have fin : ∀ i < 27, (back' v.deref).val[i]!.bv = sw (bytes message.val) i := fun i hi => by
    rw [g3, Rust.deref_val]
    by_cases c : i < 26
    · have e := Flat203.padded_words (bytes message.val) (bytes b3.val) (by rwa [bytes_length]) (fun p => ?_) c
      · rw [Array.val_to_slice] at hv
        rw [← hv, wds, List.getD_eq_getElem _ _ (by simpa [lv] using c), List.getElem_map] at e
        rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.sub_zero, getElem!_pos v.val i (by omega)]
        exact congrArg BitVec.ofFin e
      · rw [Math.Check.getD_bytes, Math.Check.getD_bytes, bytes_length, ← hl, hb3, Array.set_val_eq, ha', xor_set, hb2,
          Array.set_val_eq, ha, xor_set, b0, ml]
        rfl
    · obtain rfl : i = 26 := by omega
      rw [Codes.sw_top, bytes_length, ← hf, List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
      simp [Array.repeat_val]
  have ls : s2.length = v.deref.length := by rw [g2, hk]; simp [lv]
  step as ⟨s5, h5⟩
  exact ⟨hm, h5 ▸ fin⟩

theorem all_below_spec (ix : Slice Usize) (k : Usize) (h : ∀ x ∈ ix.val, x.val < k.val) :
    registered.statement.all_below ix k ⦃ b => b = true ⦄ := by
  unfold registered.statement.all_below registered.statement.all_below_loop
  refine Rust.span_scan Rust.stepsSize _ (fun _ => True) _ _ _ trivial ?_ ?_
  · intro j it it' _ hj e _
    simp only [registered.statement.all_below_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have := h x (hx ▸ List.getElem_mem _)
    rw [if_neg (by scalar_tac)]
    exact (WP.spec_ok _).2 (by simp)
  · intro it it' e _
    simp only [registered.statement.all_below_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩

variable {pin h cb} {v : Aggregate.Registered.Claim} (bitmap : Slice U8) (ix : Slice Usize) (w : Array U64 27#usize) (ct : Slice U8)
theorem reg_words_spec (o : List U8) (hh : HeaderIs h cb) (hk : v.keys.length = countOf cb)
    (hl : Laid (countOf cb) (bytes o)) (hs : v.signers = signersOf (countOf cb) (bytes o))
    (hb : bitmap.val = o.take (8 * mapWords (countOf cb))) (hi : ix.length = #v.signers)
    (hw : ∀ i < 27, w.val[i]!.bv = sw v.message i) (hc : 8 ∣ ct.length ∧ ct.length ≤ 2 ^ 17)
    (hct : v.ct = wordsOf (bytes ct.val)) :
    registered.statement.Statement.words ⟨pin, h.keys, h.name, h.root, bitmap, ix, w, ct⟩ ⦃ r =>
      wds r.val = v.known ((cb.drop 1).take (8 + suite.hw)) ⦄ := by
  obtain ⟨k1, -, k3⟩ := hh.keys
  have big := Rust.usize_big
  have lb : bitmap.val.length = 8 * mapWords (countOf cb) := by
    have := hl.2.1
    rw [bytes_length] at this
    rw [hb, List.length_take]; omega
  have mw : mapWords (countOf cb) ≤ 256 := by unfold mapWords; omega
  have c2 : ct.val.length ≤ 2 ^ 17 := hc.2
  have lr : h.root.val.length ≤ 8 := by simp
  have num (x : Usize) : wd (UScalar.cast .U64 x) = .ofNat _ x.val := Fin.ext (by rw [wd_val, UScalar.cast_val_eq]; rfl)
  have ext := Rust.extend_spec' core.clone.CloneU64 fun _ => rfl
  unfold registered.statement.Statement.words
  simp only [lift, bind_tc_ok]
  step as ⟨o0, e0⟩
  have l0 : o0.val.length = 1 := by simp [e0]
  step with put_words_spec o0 bitmap ⟨_, lb⟩ (by simp only [Slice.length, alloc.vec.Vec.length]; omega) as ⟨o1, e1⟩
  have l1 : o1.val.length ≤ 257 := by
    have := congrArg List.length e1
    rw [List.length_append, wds_length, wds_length, Math.Check.length_wordsOf, bytes_length] at this
    omega
  step as ⟨o2, e2⟩
  have l2 : o2.val.length ≤ 258 := by simp [e2]; omega
  step with ext as ⟨o3, e3⟩
  have l3 : o3.val.length ≤ 266 := by simp [e3]; omega
  step with ext as ⟨o4, e4⟩
  have l4 : o4.val.length ≤ 274 := by rw [e4, List.length_append]; rw [Array.val_to_slice]; omega
  step with ext as ⟨o5, e5⟩
  have l5 : o5.val.length ≤ 301 := by simp [e5]; omega
  refine WP.spec_mono (put_words_spec o5 ct hc.1 (by simp only [Slice.length, alloc.vec.Vec.length]; omega)) fun r hr => ?_
  have pw : wds w.val = (List.range 27).map fun i => (sw v.message i).toFin := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < 27 := by simpa using h2
    simp only [wds, List.getElem_map, List.getElem_range, wd, ← hw i hi]
    rw [getElem!_pos]
  have bm : bytes bitmap.val = (bytes o).take (8 * mapWords (countOf cb)) := by rw [hb]; exact List.map_take
  rw [hr, e5, e4, e3, e2, Aggregate.Registered.Claim.known, ← hh.named, hct, hk, hs, ← Flat203.map_words hl, ← bm, ← pw, ← hs, ← hi, ← k1]
  simp only [wds, List.map_append] at e1 ⊢
  simp [e1, e0, num]

end Refine.FlatRegistered.Code
