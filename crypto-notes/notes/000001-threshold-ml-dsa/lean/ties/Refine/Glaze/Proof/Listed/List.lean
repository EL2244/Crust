import Refine.Glaze.Statement.Parts.Listed
import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.Start.Fits
/-! # The list and its seed -/
noncomputable section
namespace Refine.Glaze.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes)

theorem slice_read {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) : s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, e⟩
  rw [e, getElem!_pos]
theorem rises (l : List ℕ) : l.Pairwise (· < ·) ↔ ∀ i < l.length, i ≠ 0 → l[i - 1]! < l[i]! := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  refine ⟨fun h i hi h0 => ?_, fun h i hi => ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [getElem!_pos l j.succ hi, getElem!_pos l _ (by omega)]
    exact h j hi
  · have := h (i + 1) hi (by omega)
    rwa [getElem!_pos l (i + 1) hi, getElem!_pos l _ (by omega)] at this
theorem each {l : List ℕ} {P : ℕ → Prop} : (∀ n ∈ l, P n) ↔ ∀ i < l.length, P l[i]! := by
  rw [List.forall_mem_iff_getElem]
  exact forall₂_congr fun i hi => by rw [getElem!_pos l i hi]
theorem one {l : List ℕ} {n : ℕ} : n ∈ l ↔ ∃ i < l.length, n = l[i]! := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [getElem!_pos l i hi, e]⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, getElem!_pos l i hi]⟩⟩
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = (l[i]!).val := by
  rw [getElem!_pos _ i (by simpa using h), getElem!_pos l i h]; simp [nats]
theorem step_up {ty} (s : Slice (UScalar ty)) (i : Usize) (hi : i.val < s.val.length) : (if i = 0#usize then ok true else do
      let i1 ← i - 1#usize
      let i2 ← Slice.index_usize s i1
      let i3 ← Slice.index_usize s i
      ok (decide (i2 < i3)) : Result Bool) ⦃ b => b = true ↔ (i.val ≠ 0 → (nats s.val)[i.val - 1]! < (nats s.val)[i.val]!) ⦄ := by
  split <;> rename_i c
  · simp [c]
  · have c : i.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
    step as ⟨j, ej⟩
    step with slice_read s j (by omega) as ⟨a, ea⟩
    step with slice_read s i hi as ⟨b, eb⟩
    rw [nats_get _ _ hi, nats_get _ _ (by omega), ← eb, show i.val - 1 = j.val by omega, ← ea]
    simp [c, UScalar.lt_equiv]
theorem ones_spec (x : U32) : list.ones x ⦃ n => n.val = #{i ∈ range 32 | x.val.testBit i} ∧ n.val ≤ 32 ⦄ := by
  unfold list.ones list.ones_loop
  refine span_loop steps32 _ (fun k (n : U32) => n.val = #{i ∈ range k | x.val.testBit i} ∧ n.val ≤ k) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' n - hi e ⟨h1, h2⟩
    have hi : i.val < 32 := hi
    simp only [list.ones_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, ey⟩
    have b : (y &&& 1#u32).val = if x.val.testBit i.val then 1 else 0 := by
      rw [UScalar.val_and, ey, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
        Nat.shiftRight_eq_div_pow]
      simp only [decide_eq_true_eq]; split <;> omega
    have : (y &&& 1#u32).val ≤ 1 := by rw [b]; split <;> omega
    step as ⟨m, em⟩
    refine .inl ⟨_, rfl, ?_, by omega⟩
    rw [em, b, h1, range_add_one, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  · rintro it it' n e h
    simp only [list.ones_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

def Kin (c r : params.Row) : Prop := r.format = c.format ∧ r.widths = c.widths ∧ r.t = c.t ∧ r.n = c.n
def At (n : ℕ) (r : params.Row) : Prop := IsListed r ∧ r.number.val = n
theorem rows_loop (c : params.Row) (rows : Slice U8) (b : Bool) : let R := nats rows.val
    list.List.new_loop0 ⟨0#usize, rows.len⟩ c rows b false 0#u64 ⦃ x => x.1 = c ∧
      (x.2.1 = true ↔ b = true ∧ R.Pairwise (· < ·) ∧ ∀ n ∈ R, ∃ r, IsListed r ∧ r.number.val = n ∧ Kin c r) ∧
      (x.2.2.1 = true ↔ ∃ r, IsListed r ∧ r.number.val ∈ R ∧ r.dev0.val ≠ 0) ∧
      ∀ m, x.2.2.2.val.testBit m ↔ ∃ r, IsListed r ∧ r.number.val ∈ R ∧ r.signers.val = m ⦄ := by
  intro R
  unfold list.List.new_loop0
  refine index_loop _ (fun u (s : Bool × Bool × U64) =>
    (s.1 = true ↔ b = true ∧ (∀ i < u, i ≠ 0 → R[i - 1]! < R[i]!) ∧ ∀ i < u, ∃ r, At R[i]! r ∧ Kin c r) ∧
    (s.2.1 = true ↔ ∃ i < u, ∃ r, At R[i]! r ∧ r.dev0.val ≠ 0) ∧
    ∀ m, s.2.2.val.testBit m ↔ ∃ i < u, ∃ r, At R[i]! r ∧ r.signers.val = m) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, z, s⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < rows.val.length := by simpa using hi
    simp only [list.List.new_loop0.body, e, bind_tc_ok, lift]
    step with step_up rows i hi as ⟨up, eu⟩
    step with slice_read rows i hi as ⟨n, en⟩
    have en : R[i.val]! = n.val := by rw [en]; exact nats_get _ _ hi
    step with Wide.row_spec n as ⟨o1, e1⟩
    have is (r) : At R[i.val]! r ↔ o1 = some r := by rw [At, e1, en, UScalar.eq_equiv]
    simp only [Nat.forall_lt_succ_right, Nat.exists_lt_succ_right, is]
    dsimp only at h1 h2 h3
    cases o1 with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simp, by simpa using h2, by simpa using h3⟩
    | some r =>
      have ef : params.Format.Insts.CoreCmpPartialEqFormat.eq r.format c.format = ok (decide (r.format = c.format)) := by
        cases r.format <;> cases c.format <;>
          simp [params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, params.Format.read_discriminant]
      have ew : core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 r.widths c.widths = ok (decide (r.widths = c.widths)) := by
        obtain ⟨x, y, ea⟩ := List.length_eq_two.1 (show r.widths.val.length = 2 by simp)
        obtain ⟨x', y', eb⟩ := List.length_eq_two.1 (show c.widths.val.length = 2 by simp)
        have : r.widths = c.widths ↔ x = x' ∧ y = y' := ⟨fun h => by rw [h, eb] at ea; simpa [eq_comm] using ea,
          fun h => Aeneas.Std.Array.ext _ _ (by rw [ea, eb, h.1, h.2])⟩
        simp only [core.array.equality.PartialEqArray.eq, ea, eb, this, IScalar.eq_equiv]
        by_cases a : x.val = x'.val <;> by_cases a' : y.val = y'.val <;> simp [a, a', pure]
      simp only [ef, ew, bind_tc_ok, params.Row.centred]
      refine spec_bind (Pₘ := fun k : Bool => k = true ↔ Kin c r) (by unfold Kin; split_ifs <;> simp_all) fun k ek => ?_
      have := (Wide.listed_good ((e1 r).1 rfl).1).1.1.1
      simp only [lineOf] at this
      step as ⟨p, ep⟩
      have ep : p.val = 2 ^ r.signers.val := by
        rw [ep, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
        simpa [U64.size, U64.numBits] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show r.signers.val < 64 by omega)
      refine ⟨_, rfl, ?_, ?_, fun m => ?_⟩
      · simp only [Bool.and_eq_true, h1, eu, ek, Option.some.injEq, exists_eq_left']
        exact ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, e⟩ => ⟨a, b, d, c, e⟩, fun ⟨a, b, d, c, e⟩ => ⟨⟨⟨a, b, c⟩, d⟩, e⟩⟩
      · simp only [Bool.or_eq_true, h2, Option.some.injEq, exists_eq_left', bne_iff_ne, ne_eq, IScalar.eq_equiv]; rfl
      · simp only [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h3, ep, Nat.testBit_two_pow, decide_eq_true_eq, Option.some.injEq,
          exists_eq_left']
  · rintro it it' ⟨o, z, s⟩ e ⟨h1, h2, h3⟩
    simp only [list.List.new_loop0.body, e, bind_tc_ok]
    have len : (Slice.len rows).val = R.length := by simp [R]
    rw [len] at h1 h2 h3
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa only [rises, each, At, and_assoc] using h1, h2.trans ?_, fun m => (h3 m).trans ?_⟩ <;>
      exact ⟨fun ⟨i, hi, r, ⟨a, b⟩, c⟩ => ⟨r, a, one.2 ⟨i, hi, b⟩, c⟩, fun ⟨r, a, b, c⟩ => let ⟨i, hi, b⟩ := one.1 b; ⟨i, hi, r, ⟨a, b⟩, c⟩⟩
theorem sets_loop (c : params.Row) (sets : Slice U32) (b : Bool) (sizes : U64) : let S := nats sets.val
    list.List.new_loop1 ⟨0#usize, sets.len⟩ c sets b sizes ⦃ x => x = true ↔ b = true ∧ S.Pairwise (· < ·) ∧
      ∀ s ∈ S, c.n.val < 32 ∧ s < 2 ^ c.n.val ∧ sizes.val.testBit #{i ∈ range 32 | s.testBit i} ⦄ := by
  intro S
  unfold list.List.new_loop1
  refine index_loop _ (fun u (x : Bool) => x = true ↔ b = true ∧ (∀ i < u, i ≠ 0 → S[i - 1]! < S[i]!) ∧
    ∀ i < u, c.n.val < 32 ∧ S[i]! < 2 ^ c.n.val ∧ sizes.val.testBit #{j ∈ range 32 | (S[i]!).testBit j}) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < sets.val.length := by simpa using hi
    simp only [list.List.new_loop1.body, e, bind_tc_ok, lift]
    step with step_up sets i hi as ⟨up, eu⟩
    refine spec_bind (Pₘ := fun k : Bool => k = true ↔ c.n.val < 32 ∧ S[i.val]! < 2 ^ c.n.val ∧
      sizes.val.testBit #{j ∈ range 32 | (S[i.val]!).testBit j}) ?_ fun k ek => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · split <;> rename_i c1
      swap
      · exact (spec_ok _).2 ⟨nofun, fun x => absurd x.1 c1⟩
      have c1 : c.n.val < 32 := c1
      step with slice_read sets i hi as ⟨x, ex⟩
      rw [nats_get _ _ hi, ← ex]
      step as ⟨m, em⟩
      have em : m.val = c.n.val := by rw [em]; exact Nat.mod_eq_of_lt c1
      step as ⟨y, ey⟩
      have test : y = 0#u32 ↔ x.val < 2 ^ c.n.val := by
        rw [UScalar.eq_equiv, ey, em, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_zero_iff_lt (by positivity)
      split <;> rename_i c2
      swap
      · exact (spec_ok _).2 ⟨nofun, fun x => absurd (test.2 x.2.1) c2⟩
      step with slice_read sets i hi as ⟨x', ex'⟩
      obtain rfl : x = x' := ex.trans ex'.symm
      step with ones_spec x as ⟨n, en, n32⟩
      step as ⟨w, ew⟩
      rw [← en, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and, ew, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod,
        Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]
      exact ⟨fun x => ⟨c1, test.1 c2, x⟩, fun x => x.2.2⟩
    · simp only [Bool.and_eq_true, h, eu, ek, Nat.forall_lt_succ_right]
      exact ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, e⟩ => ⟨a, ⟨b, d⟩, c, e⟩, fun ⟨a, ⟨b, d⟩, c, e⟩ => ⟨⟨⟨a, b, c⟩, d⟩, e⟩⟩
  · intro it it' o e h
    simp only [list.List.new_loop1.body, e, bind_tc_ok]
    have len : (Slice.len sets).val = S.length := by simp [S]
    exact (spec_ok _).2 ⟨_, rfl, by rw [rises, each, ← len]; exact h⟩
theorem lists : Lists := by
  intro c rows sets
  unfold list.List.new
  step with rows_loop c rows _ as ⟨c', o, z, s, e0, e1, e2, e3⟩
  subst e0
  step with sets_loop c' sets o s as ⟨o2, e4⟩
  have test : o2 = true ∧ z = true ↔ CheckList c' (nats rows.val) (nats sets.val) := by
    have : rows.len < 256#usize ↔ (nats rows.val).length < 256 := by simp [UScalar.lt_equiv]
    simp only [e4, e1, e2, e3, decide_eq_true_eq, this, CheckList, Kin]; tauto
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 sets fun _ _ => rfl)
  simp only [to_vec_eq, ev, bind_tc_ok, ← test]
  subst hv
  cases o2 <;> cases z <;> simp
  rfl

theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
theorem one_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem seeds : Seeds := by
  intro hw l fresh out h1 h2
  have big := hw.max
  have h1 : l.rows.val.length < 2 ^ 8 := h1
  have h2 : l.sets.val.length < 2 ^ 32 := h2
  unfold list.List.seed list.List.expand
  simp only [lift, bind_tc_ok, to_vec_eq]
  refine spec_bind (extend_spec _ l.rows.deref (by simp [alloc.slice.Slice.into_vec]; omega)) fun r er => ?_
  generalize eu : (⟨(core.num.U32.to_le_bytes (UScalar.cast .U32 l.sets.len)).to_slice⟩ : Vec U8) = u
  have hu : text u = le 4 l.sets.length := by
    rw [← eu, text, vec_mk_val, to_slice_val, u32_to_le, UScalar.cast_val_eq, ← le_mod 4 l.sets.length]; rfl
  have inner : list.List.expand_loop ⟨0#usize, l.sets.len⟩ l.sets u ⦃ v => text v = text u ++ (nats l.sets.val).flatMap (le 4) ∧
      v.val.length ≤ 4 + 4 * 2 ^ 32 ⦄ := by
    unfold list.List.expand_loop
    have lu : u.val.length = 4 := by simpa [text] using congrArg List.length hu
    refine index_loop _ (fun k (v : Vec U8) => text v = text u ++ ((nats l.sets.val).take k).flatMap (le 4) ∧ v.val.length = 4 + 4 * k)
      _ _ _ _ (by simp) (by simpa using lu) ?_ ?_
    · rintro i it it' v hi e ⟨a, b⟩
      have hi : i.val < l.sets.val.length := by simpa using hi
      simp only [list.List.expand_loop.body, e, lift, bind_tc_ok]
      step as ⟨x, ex⟩
      step with extend_spec v (core.num.U32.to_le_bytes x).to_slice (by simp; omega) as ⟨v', ev⟩
      refine ⟨_, rfl, ?_, by rw [ev]; simp; omega⟩
      rw [text, ev, bytes_append, to_slice_val, u32_to_le, ← text, a, List.take_succ_eq_append_getElem (by simpa using hi),
        List.flatMap_append, List.append_assoc, ex]
      simp [nats]
    · rintro it it' v e ⟨a, b⟩
      simp only [list.List.expand_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using a, by simp at b; omega⟩
  step with inner as ⟨v, ev, lv⟩
  have lr : r.val.length = l.rows.val.length + 1 := by rw [er]; simp [alloc.slice.Slice.into_vec]
  refine spec_bind (draw_new_spec (named "glaze/deal-list" (by simp)) _ (by simp; omega)) fun d hd => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with fill_spec d out.to_slice hd as ⟨d', y, ly, ey, _⟩
  rw [Array.from_slice_val _ _ (by simpa using ly), ey, digest, ← hu, ← ev]
  have := one_byte l.rows.len
  rw [vec_len_val] at this
  simp [parts, er, text, alloc.slice.Slice.into_vec, ← this]

end Refine.Glaze.Listed
