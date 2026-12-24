import Refine.RimeStamped.Proof.GroupAbs
import Refine.RimeStamped.Proof.Entries
import Refine.Rime87.Proof.Params
/-! # params.rs: the rows of the stamped form, and the lengths that a row fixes -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

export MaskedForm.Tie (identity_len signature_len kem_len hcast32 hcast64 ucast form_ne row_clone lastAt lines' ints_get find_spec lines_get
  lastAt_some)
theorem masked_facts : ∀ ρ ∈ served, ρ.K ≤ 244 ∧ 4 ≤ ρ.K ∧ ρ.hidden < 2 ^ 16 ∧ 1 ≤ ρ.L ∧ ρ.L ≤ 12 ∧ ρ.V < 2 ^ 28 ∧ ρ.nb ≤ 9 := by
  decide +kernel
theorem masked_bounds : ∀ ρ ∈ served, 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 := by decide +kernel
theorem pair_number_parties [rime.Ext] {a b : U16} {i j : Fin ρ.n} (ha : IsParty a i) (hb : IsParty b j) (hn : ρ.n ≤ 16) :
    frame.pair_number a b ⦃ r => r.val = 256 * pairNumber (G := G φ κ) i j ⦄ := by
  unfold IsParty at ha hb
  have := i.isLt; have := j.isLt
  refine spec_mono (pair_number_spec a b (by omega) (by omega)) fun r e => ?_
  rw [e, ha, hb]; rfl

section
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem IsRow.sizes : 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 := masked_bounds ρ hr.mem
theorem IsRow.seeded : params.Suite.seeded row.suite = ok false := by rw [hr.suite]; rfl
theorem IsRow.stock : params.Suite.stock row.suite = ok (decide (ρ.dist = .uniform)) := by
  rw [hr.suite, decide_eq_false ((by decide +kernel : ∀ ρ ∈ served, ρ.dist ≠ .uniform) ρ hr.mem)]; rfl
theorem IsRow.has_bases : row.bases.val ≠ [] := fun e => by
  have := (StampedTie.sizes ρ hr.mem).2.2.2.2.2.2.1
  rw [Row.m, ← hr.bases, e] at this; cases this
theorem seeded_row : params.Suite.seeded row.suite ⦃ r => r = false ⦄ := by rw [hr.seeded]; simp
theorem form_row : params.Row.form row ⦃ r => r = .Stamped ⦄ := by rw [hr.form]; simp
theorem bits_row : params.Row.bits row ⦃ r => r.val = 10 ⦄ := by
  unfold params.Row.bits; simp [hr.form, form_eq]
theorem part_len_row : params.Row.part_len row ⦃ r => r.val = 2560 ⦄ := by
  unfold params.Row.part_len
  have := hr.level.k
  step with bits_row hr as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  scalar_tac
theorem image_len_row : params.Row.image_len row ⦃ r => r.val = 5888 ⦄ := by
  unfold params.Row.image_len
  have := hr.level.k
  step as ⟨e, he⟩
  scalar_tac
theorem response_len_row : params.Row.response_len row ⦃ r => r.val = 5152 ⦄ := by
  unfold params.Row.response_len
  have := hr.level.l'
  step as ⟨e, he⟩
  scalar_tac
theorem coin_len_row : params.Row.coin_len row ⦃ r => r.val = 64 ⦄ := by
  unfold params.Row.coin_len; simp [hr.seeded]
theorem ids_len_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : params.Row.ids_len row j ⦃ r => r.val = idsLen i ⦄ := by
  unfold params.Row.ids_len
  have h1 := hr.n; have h2 := hr.sizes; have h3 : i.val < ρ.n := i.isLt; have h4 : j.val = i.val + 1 := h
  simp only [hr.seeded, hr.form, form_eq, bind_tc_ok, lift, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, idsLen, above_length]
  show 64 * (core.convert.num.FromUsizeU16.from b).val = 64 * (ρ.n - 1 - i.val + 1)
  scalar_tac
theorem keys_row : params.Row.keys row ⦃ r => r.val = ρ.n ⦄ := by
  unfold params.Row.keys
  simp [hr.seeded, hr.form, form_eq, hr.n]
theorem held_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : sets.held row.t row.n j ⦃ r => ArePieces r.val (held i) ⦄ :=
  held_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ρ.t; omega) (by have := hr.sizes; show ρ.n ≤ 16; omega) h
theorem pieces_row : sets.pieces row.t row.n ⦃ r => ArePieces r.val (pieceSets (G φ κ)) ⦄ :=
  pieces_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ρ.t; omega) (by have := hr.sizes; show ρ.n ≤ 16; omega)
theorem secret_len_row (i : Party (G φ κ)) : params.Row.secret_len row ⦃ r => r.val = 32 * secretLength i ⦄ := by
  unfold params.Row.secret_len
  have h2 := hr.sizes
  have h6 := held_le_six (G := G φ κ) h2.2.2 ⟨0, by show 0 < ρ.n; omega⟩
  step with keys_row hr as ⟨a, ha⟩
  step with held_row hr (φ := φ) (κ := κ) (j := 1#u16) (i := ⟨0, by show 0 < ρ.n; omega⟩) rfl as ⟨v, hv⟩
  have hl := hv.length
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha, vec_len_val, hl, secretLength, held_length, held_length]
  show 32 * (ρ.n + _) = 32 * (1 + (ρ.n - 1) + _)
  congr 2; omega
theorem z_row (m : Usize) (hm : m.val = 0) : params.Row.z row m ⦃ r => r.val = ρ.Z ⦄ := by
  unfold params.Row.z
  obtain ⟨x, hx, hv, -⟩ := hr.places
  obtain ⟨-, -, -, -, h1, h2, -⟩ := masked_facts ρ hr.mem
  have hd := hr.d
  step as ⟨a, ha⟩
  have : a.val * row.d.val ≤ 64 * 12 * 12 := by rw [ha, hd]; nlinarith
  step as ⟨b, hb⟩
  have hl : m.val < row.places.val.length := by simp [hx, hm]
  step as ⟨p, hp⟩
  have e : p = x := by simp [hp, hx, hm]
  have : b.val * p.v.val ≤ 64 * 12 * 12 * 2 ^ 28 := by rw [e, hv, hb]; exact Nat.mul_le_mul this h2.le
  step as ⟨c, hc⟩
  rw [hc, hb, ha, hd, e, hv, Row.Z]; ring
theorem at_row (s i : U16) : params.Row.at row s i ⦃ r => r.val = 0 ⦄ := by
  unfold params.Row.at
  obtain ⟨x, hx, -⟩ := hr.places
  step as ⟨a, ha⟩
  have : (alloc.vec.Vec.len row.places).val = 1 := by simp [hx]
  step as ⟨b, hb⟩
  rw [hb, this, Nat.mod_one]
theorem weight_row {i s c : U16} {j : Party (G φ κ)} {S C : Finset (Fin ρ.n)} (hi : IsParty i j) (hs : IsSet s S) (hc : IsSet c C)
    (hj : j ∈ S) : params.Row.weight row i s c ⦃ r => r.val = (G φ κ).weight j S C ⦄ := by
  unfold params.Row.weight
  have h2 := hr.sizes
  obtain ⟨-, -, -, -, h1, -⟩ := masked_facts ρ hr.mem
  have hd := hr.d
  have hh : IsSet (s &&& ~~~c) (S \ C) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [UScalar.val_and, Nat.testBit_and, hs, Bool.eq_iff_iff, Bool.and_eq_true, testBit_setNo, testBit_setNo]
    have e : (~~~c).val = 2 ^ 16 - (setNo C + 1) := by
      rw [← hc]; show (~~~ c.bv).toNat = _; rw [BitVec.toNat_not]; show 2 ^ 16 - 1 - c.val = _; omega
    rw [e, Nat.testBit_two_pow_sub_succ (by rw [← hc]; exact u16_lt c), Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, testBit_setNo]
    exact ⟨fun ⟨⟨h, m⟩, _, n⟩ => ⟨h, mem_sdiff.2 ⟨m, fun x => n ⟨h, x⟩⟩⟩,
      fun ⟨h, m⟩ => ⟨⟨h, (mem_sdiff.1 m).1⟩, by omega, fun ⟨_, x⟩ => (mem_sdiff.1 m).2 x⟩⟩
  simp only [lift, bind_tc_ok]
  step with has_model hh hi as ⟨b, hb⟩
  show _ ⦃ (r : I32) => r.val = ((if j ∉ C then ρ.L / #(S \ C) else 0 : ℕ) : ℤ) ⦄
  by_cases hC : j ∈ C
  · simp [hb, hC]
  · have hm : j ∈ S \ C := mem_sdiff.2 ⟨hj, hC⟩
    simp only [hb, hm, decide_true, if_true, hr.form, form_eq, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
    step with size_model (by omega) hh as ⟨z, hz⟩
    have p : 0 < #(S \ C) := card_pos.2 ⟨j, hm⟩
    have e1 : (UScalar.hcast .I32 row.d).val = ρ.L := by rw [← hd]; exact hcast32 _ (by omega)
    have e2 : (UScalar.hcast .I32 z).val = #(S \ C) := by rw [← hz]; exact hcast32 _ (by scalar_tac)
    step as ⟨w, hw⟩
    rw [hw, e1, e2, if_pos hC, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_div]
end

/-! ## Row::find -/
/-- The twelve columns of a row. -/
def columns (ρ : Row) : List ℤ := [ρ.t, ρ.n, (match ρ.dist with | .gauss a _ => a | .uniform => 0 : ℕ),
  (match ρ.dist with | .gauss _ b => b | .uniform => 0 : ℕ), ρ.K, ρ.V, ρ.hidden, ρ.lnMZ, ρ.nom, ρ.lam, ρ.off, ρ.nb]
theorem basic_row (hρ : ρ ∈ served) (x : Slice I64) (hx : (ints x.val).take 12 = columns ρ) : params.basic .Stamped87 x ⦃ r =>
    r.bases.val = [] ∧ ∀ (f : I64) (w : Array U64 4#usize) (b : alloc.vec.Vec U8), f.val = ρ.filt →
      nats w.val = [ρ.vx1, ρ.vx2, ρ.vc1, ρ.vc2] → nats b.val = ρ.bases → IsRow { r with filter := f, wide := w, bases := b } ρ ⦄ := by
  have hl : 12 ≤ x.val.length := by have := congrArg List.length hx; simp [columns] at this; omega
  have g (k : Usize) (hk : k.val < 12) : x.index_usize k ⦃ y => y.val = (columns ρ)[k.val]! ⦄ :=
    spec_mono (slice_index x k (by omega)) fun y hy => by
      rw [hy, ← ints_get, ← hx, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  obtain ⟨b1, b2, b3⟩ := masked_bounds ρ hρ
  obtain ⟨f1, -, f2, -, -, f3, f4⟩ := masked_facts ρ hρ
  have e : params.Suite.set .Stamped87 = ok 87#u8 := rfl
  unfold params.basic
  simp only [e, bind_tc_ok, if_neg (show ¬ 87#u8 = 65#u8 by decide), lift]
  refine spec_bind (g 0#usize (by decide)) fun t ht => spec_bind (g 1#usize (by decide)) fun n hn =>
    spec_bind (g 5#usize (by decide)) fun v hv => spec_bind (g 7#usize (by decide)) fun m hm =>
    spec_bind (g 8#usize (by decide)) fun o ho => spec_bind (g 11#usize (by decide)) fun b hb =>
    spec_bind (g 2#usize (by decide)) fun p hp => spec_bind (g 3#usize (by decide)) fun p' hp' =>
    spec_bind (g 4#usize (by decide)) fun k hk => spec_bind (g 6#usize (by decide)) fun h hh =>
    spec_bind (g 9#usize (by decide)) fun l hl => spec_bind (g 10#usize (by decide)) fun f hf => ?_
  have et := ucast (ty := .U16) t (k := ρ.t) ht (by omega) (by simp)
  have en := ucast (ty := .U16) n (k := ρ.n) hn (by omega) (by simp)
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨c, hc⟩
  have ec : (UScalar.cast .U64 c).val = min ρ.t (ρ.n - ρ.t + 1) := by scalar_tac
  have el : params.lcm (UScalar.cast .U64 c) ⦃ d => d.val = ρ.L ⦄ := by
    generalize UScalar.cast .U64 c = w at ec
    have : w = 1#u64 ∨ w = 2#u64 ∨ w = 3#u64 ∨ w = 4#u64 := by
      rcases (by omega : w.val = 1 ∨ w.val = 2 ∨ w.val = 3 ∨ w.val = 4) with h | h | h | h
      exacts [.inl (UScalar.eq_of_val_eq h), .inr (.inl (UScalar.eq_of_val_eq h)), .inr (.inr (.inl (UScalar.eq_of_val_eq h))),
        .inr (.inr (.inr (UScalar.eq_of_val_eq h)))]
    rw [Row.L, ← ec]
    rcases this with rfl | rfl | rfl | rfl <;> exact (spec_ok _).2 rfl
  refine spec_bind el fun d hd => (spec_ok _).2 ?_
  refine ⟨rfl, fun _ _ _ ef ew eb => ⟨hρ, rfl, rfl, by unfold params.ML_DSA_87; constructor <;> rfl, et, en, ?_, ucast k hk (by omega) (by simp),
    ucast h hh (by omega) (by simp), hl, hf, ef, hd, ⟨_, rfl, ucast v hv (by simp) (by simp),
      ucast m hm (by simp) (by simp), ucast o ho (by simp) (by simp), ucast b hb (by omega) (by simp)⟩, rfl, eb, rfl, ew⟩⟩
  have e1 := ucast (ty := .U64) p hp (by simp) (by simp)
  have e2 := ucast (ty := .U64) p' hp' (by simp) (by simp)
  show [(IScalar.hcast .U64 p).val, (IScalar.hcast .U64 p').val] = _
  rw [e1, e2]; cases ρ.dist <;> rfl
/-- The line x holds the row, with c bases that repeat eight times. -/
def Lined (x : List ℤ) (ρ : Row) : Prop := x.take 12 = columns ρ ∧ x[12]! = ρ.filt ∧ (x.drop 13).take 4 = [(ρ.vx1 : ℤ), ρ.vx2, ρ.vc1, ρ.vc2] ∧
  ∃ c ≤ 6, 1 ≤ c ∧ (∀ j < c, 0 < x[17 + j]! ∧ x[17 + j]! < 256) ∧ (c < 6 → x[17 + c]! = 0) ∧
    ρ.bases = (List.range (8 * c)).map fun j => (x[17 + j % c]!).toNat
instance (x ρ) : Decidable (Lined x ρ) := by unfold Lined; infer_instance
theorem stamped_lines : ∀ ρ ∈ served, ∃ a < params.STAMPED_87.val.length, lastAt (lines' params.STAMPED_87.val) ρ.t ρ.n = some a ∧
    Lined ((lines' params.STAMPED_87.val)[a]!) ρ := by
  unfold params.STAMPED_87; decide +kernel
theorem with_columns_row (hρ : ρ ∈ served) (x : Array I64 23#usize) (h : Lined (ints x.val) ρ) :
    params.with_columns .Stamped87 x ⦃ r => IsRow r ρ ⦄ := by
  obtain ⟨h1, h2, h3, c, c6, c1, h4, h5, h6⟩ := h
  have := Sess.big
  have g (k : Usize) (hk : k.val < 23) : x.index_usize k ⦃ y => y.val = (ints x.val)[k.val]! ⦄ :=
    spec_mono (array_index x k hk) fun y hy => by rw [hy, ints_get]
  have w (j : ℕ) (hj : j < 4) : (ints x.val)[13 + j]! = [(ρ.vx1 : ℤ), ρ.vx2, ρ.vc1, ρ.vc2][j]! := by
    rw [← h3, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  unfold params.with_columns
  simp only [lift, bind_tc_ok]
  refine spec_bind (basic_row hρ _ (by rw [to_slice_val, h1])) fun r ⟨r1, r2⟩ => spec_bind (g 12#usize (by decide)) fun f hf =>
    spec_bind (g 13#usize (by decide)) fun a ha => spec_bind (g 14#usize (by decide)) fun b hb =>
    spec_bind (g 15#usize (by decide)) fun d hd => spec_bind (g 16#usize (by decide)) fun e he => ?_
  have count : params.with_columns_loop0 x 0#usize ⦃ n => n.val = c ⦄ := by
    unfold params.with_columns_loop0
    refine loop.spec_decr_nat (fun n : Usize => c - n.val) (fun n => n.val ≤ c) _ _ _ (fun n hn => ?_) (by simp)
    unfold params.with_columns_loop0.body
    split
    · rename_i lt
      have lt : n.val < 6 := by scalar_tac
      step as ⟨i, hi⟩
      refine spec_bind (g i (by omega)) fun y hy => ?_
      rw [hi] at hy
      split
      · rename_i ne
        have : n.val ≠ c := fun e => by rw [e, h5 (by omega)] at hy; simp [IScalar.eq_equiv, hy] at ne
        step as ⟨m, hm⟩
        omega
      · rename_i ne
        have : y.val = 0 := by simpa [IScalar.eq_equiv] using ne
        refine (spec_ok _).2 ?_
        by_contra q
        have := (h4 n.val (by simp at q; omega)).1
        omega
    · exact (spec_ok _).2 (by simp; scalar_tac)
  refine spec_bind count fun n hn => ?_
  step as ⟨m, hm⟩
  have fill : params.with_columns_loop1 { start := 0#usize, «end» := m } x r.bases n ⦃ v => nats v.val = ρ.bases ⦄ := by
    unfold params.with_columns_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val = (List.range k).map fun j => ((ints x.val)[17 + j % c]!).toNat)
      _ _ _ _ (by simp) (by simp [r1, nats]) ?_ ?_
    · intro i it it' v hi e hv
      unfold params.with_columns_loop1.body
      simp only [e, bind_tc_ok, lift]
      have lv : v.val.length = i.val := by simpa [nats] using congrArg List.length hv
      step as ⟨p, hp⟩
      have lp : p.val < c := by rw [hp, hn]; exact Nat.mod_lt _ c1
      step as ⟨q, hq⟩
      refine spec_bind (g q (by omega)) fun y hy => ?_
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_⟩
      obtain ⟨y0, y1⟩ := h4 p.val lp
      rw [← hq, ← hy] at y0 y1
      rw [hv', List.range_succ, List.map_append, ← hv, List.map_singleton, ← hn, ← hp, ← hq, ← hy]
      simp only [nats, List.map_append, List.map_singleton, IScalar.hcast_val_eq]
      congr 2
      rw [Int.emod_eq_of_lt (by omega) (by simpa [UScalarTy.numBits] using y1)]
    · intro it it' v e hv
      unfold params.with_columns_loop1.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hv, h6, hm, hn]⟩
  refine spec_bind fill fun v hv => (spec_ok _).2 (r2 _ _ _ (hf.trans h2) ?_ hv)
  show [(IScalar.hcast .U64 a).val, (IScalar.hcast .U64 b).val, (IScalar.hcast .U64 d).val, (IScalar.hcast .U64 e).val] = _
  rw [ucast a (ha.trans (w 0 (by decide))) (by simp) (by simp), ucast b (hb.trans (w 1 (by decide))) (by simp) (by simp),
    ucast d (hd.trans (w 2 (by decide))) (by simp) (by simp), ucast e (he.trans (w 3 (by decide))) (by simp) (by simp)]
theorem find_row (hρ : ρ ∈ served) (t n : U16) (ht : t.val = ρ.t) (hn : n.val = ρ.n) :
    params.Row.find .Stamped87 t n ⦃ r => ∃ row, r = some row ∧ IsRow row ρ ⦄ := by
  obtain ⟨a, ha, h1, h2⟩ := stamped_lines ρ hρ
  unfold params.Row.find
  simp only [lift, bind_tc_ok]
  refine spec_bind (find_spec (W := 23#usize) (by decide) _ t n) fun o ho => ?_
  rw [ht, hn, to_slice_val, h1] at ho
  obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
  simp only [branch_some, bind_tc_ok]
  exact spec_bind (array_index _ w (by simpa using ha)) fun x hx => spec_bind (with_columns_row hρ x (by rw [hx, ← lines_get _ ha]; exact h2))
    fun r h => (spec_ok _).2 ⟨r, rfl, h⟩
theorem stamped_known : ∀ a < params.STAMPED_87.val.length,
    ∃ ρ ∈ served, ((lines' params.STAMPED_87.val)[a]!)[0]! = ρ.t ∧ ((lines' params.STAMPED_87.val)[a]!)[1]! = ρ.n := by
  unfold params.STAMPED_87; decide +kernel
/-- A size at which the suite has a line is the size of a row of the model. -/
theorem find_sizes (t n : U16) : (∃ ρ ∈ served, t.val = ρ.t ∧ n.val = ρ.n) ∨ params.Row.find .Stamped87 t n ⦃ r => r = none ⦄ := by
  cases ho : lastAt (lines' params.STAMPED_87.val) t.val n.val with
  | some w =>
    obtain ⟨h1, h2, h3⟩ := lastAt_some ho
    obtain ⟨ρ, hρ, a1, a2⟩ := stamped_known w (by simpa [lines'] using h1)
    exact .inl ⟨ρ, hρ, by omega, by omega⟩
  | none =>
    refine .inr ?_
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    refine spec_bind (find_spec (W := 23#usize) (by decide) _ t n) fun o h => ?_
    rw [to_slice_val, ho, Option.map_eq_none_iff] at h
    simp [h]
end Rime.Mldsa87.StampedTie
