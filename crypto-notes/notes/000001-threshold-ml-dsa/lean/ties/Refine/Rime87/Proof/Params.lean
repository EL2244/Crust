import Refine.Rime87.Proof.GroupAbs
import Refine.Rime87.Proof.Entries
/-! # params.rs: the rows of the masked form, and the lengths that a row fixes -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

@[simp] theorem identity_len : params.IDENTITY.val = 2592 := by unfold params.IDENTITY; rfl
@[simp] theorem signature_len : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
@[simp] theorem kem_len : params.KEM.val = 1568 := by unfold params.KEM; rfl
theorem masked_rows (h : ρ ∈ served) : ρ ∈ allowed := served_rows h
theorem masked_facts : ∀ ρ ∈ served, ρ.K ≤ 244 ∧ 3 ≤ ρ.K ∧ ρ.hidden < 2 ^ 16 ∧ 1 ≤ ρ.L ∧ ρ.L ≤ 12 ∧ ρ.V < 2 ^ 28 ∧ ρ.nb ≤ 9 := fun ρ h =>
  have a := allowed_sizes ρ (served_rows h)
  ⟨by omega, by omega, anyK (by decide +kernel : ∀ ρ ∈ rows, ρ.hidden < 2 ^ 16 ∧ 1 ≤ ρ.L ∧ ρ.L ≤ 12 ∧ ρ.V < 2 ^ 28 ∧ ρ.nb ≤ 9)
    (fun _ _ x => x) ρ (served_rows h)⟩
theorem masked_bounds : ∀ ρ ∈ served, 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 := fun ρ h =>
  (allowed_sizes ρ (served_rows h)).1
theorem hcast32 {ty : UScalarTy} (y : UScalar ty) (h : y.val < 2 ^ 31) : (UScalar.hcast .I32 y).val = y.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem hcast64 {ty : UScalarTy} (y : UScalar ty) (h : y.val < 2 ^ 63) : (UScalar.hcast .I64 y).val = y.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem ucast {ty : UScalarTy} (y : I64) {k : ℕ} (h : y.val = k) (hk : k < 2 ^ 16 ∨ ty = .U64 ∨ k < 2 ^ 32 ∧ (ty = .U32 ∨ ty = .Usize))
    (ht : ty ≠ .U8) : (IScalar.hcast ty y).val = k := by
  have : y.val < 2 ^ 63 := by scalar_tac
  have b : k < 2 ^ ty.numBits := by
    have := System.Platform.numBits_eq
    cases ty <;> simp only [UScalarTy.numBits] <;> rcases hk with hk | hk | ⟨hk, hk' | hk'⟩ <;> first | omega | contradiction | skip
    all_goals (rcases this with e | e <;> rw [e] <;> omega)
  rw [IScalar.hcast_val_eq, h, Int.emod_eq_of_lt (by omega) (by exact_mod_cast b)]; rfl
open Classical in
theorem form_ne (a b : params.Form) :
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm a b = ok (!decide (a = b)) :=
  ne_of_eq _ (form_eq a b)

section
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem IsRow.sizes : 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 := masked_bounds ρ hr.mem
theorem IsRow.seeded : params.Suite.seeded row.suite = ok false := by rw [hr.suite, suiteName]; split_ifs <;> rfl
theorem IsRow.shaped : params.Suite.shaped row.suite = ok false := by rw [hr.suite, suiteName]; split_ifs <;> rfl
theorem IsRow.stock : params.Suite.stock row.suite = ok (decide (ρ.dist = .uniform)) := by
  rw [hr.suite, suiteName]; split_ifs with a b
  · simp [flags_uniform hr.mem a, params.Suite.stock]
  all_goals simp [*, params.Suite.stock]
omit hr in
theorem row_clone : params.Row.Insts.CoreCloneClone.clone row = ok row := by
  obtain ⟨a, ea, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 row.piece fun _ _ => rfl)
  obtain ⟨b, eb, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 row.estimate fun _ _ => rfl)
  obtain ⟨c, ec, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 row.wide fun _ _ => rfl)
  obtain ⟨m, em, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize row.modes fun _ _ => rfl)
  obtain ⟨sh, esh, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 row.shape fun _ _ => rfl)
  have e : alloc.vec.CloneVec.clone params.Place.Insts.CoreCloneClone row.places = ok row.places := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := params.Place.Insts.CoreCloneClone.clone)
      (s := row.places.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  unfold params.Row.Insts.CoreCloneClone.clone
  simp only [ea, eb, ec, em, esh, e, vec_clone, params.Suite.Insts.CoreCloneClone.clone, params.Level.Insts.CoreCloneClone.clone, lift, bind_tc_ok]
theorem seeded_row : params.Suite.seeded row.suite ⦃ r => r = false ⦄ := by rw [hr.seeded]; simp
theorem form_row : params.Row.form row ⦃ r => r = formName ⦄ := by rw [hr.form]; simp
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
  simp only [hr.seeded, hr.form, form_eq, bind_tc_ok, lift, formName_open, decide_false, Bool.false_eq_true, if_false]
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
    have clear : formName = .Clear ↔ False := by unfold formName; split <;> simp
    simp only [hb, hm, decide_true, if_true, hr.form, form_eq, bind_tc_ok, formName_open, clear, decide_false, Bool.false_eq_true, if_false]
    step with size_model (by omega) hh as ⟨z, hz⟩
    have p : 0 < #(S \ C) := card_pos.2 ⟨j, hm⟩
    have e1 : (UScalar.hcast .I32 row.d).val = ρ.L := by rw [← hd]; exact hcast32 _ (by omega)
    have e2 : (UScalar.hcast .I32 z).val = #(S \ C) := by rw [← hz]; exact hcast32 _ (by scalar_tac)
    step as ⟨w, hw⟩
    rw [hw, e1, e2, if_pos hC, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_div]
end

/-! ## Row::find -/
/-- The last line of the table T for t of n. -/
def lastAt (T : List (List ℤ)) (t n : ℕ) : Option ℕ :=
  (List.range' 0 T.length).foldl (fun f a => if (T[a]!)[0]! = (t : ℤ) ∧ (T[a]!)[1]! = (n : ℤ) then some a else f) none
def lines' {W : Usize} (x : List (Array I64 W)) : List (List ℤ) := x.map fun a => ints a.val
theorem ints_get (l : List I64) (j : ℕ) : (ints l)[j]! = (l[j]!).val := by
  simp only [ints, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
theorem find_spec {W : Usize} (hW : 2 ≤ W.val) (table : Slice (Array I64 W)) (t n : U16) :
    params.find table t n ⦃ r => r.map (·.val) = lastAt (lines' table.val) t.val n.val ⦄ := by
  unfold params.find params.find_loop
  refine spec_mono (fold_loop _ (fun (o : Option Usize) => o.map (·.val))
    (fun f a => if ((lines' table.val)[a]!)[0]! = (t.val : ℤ) ∧ ((lines' table.val)[a]!)[1]! = (n.val : ℤ) then some a else f)
    (fun _ _ => True) _ _ none (by simp) trivial ?_ ?_) fun r h => by simpa [lastAt, lines'] using h.1
  · intro i it it' x _ hi e _
    have hi : i.val < table.val.length := by simpa using hi
    have g (k : ℕ) : ((lines' table.val)[i.val]!)[k]! = ((table.val[i.val]!).val[k]!).val := by
      rw [lines', getElem!_pos (table.val.map _) i.val (by simpa using hi), List.getElem_map, ints_get, getElem!_pos table.val i.val hi]
    unfold params.find_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index table i hi) fun a ha => spec_bind (array_index a 0#usize (by simp; omega)) fun u hu => ?_
    have c1 : (UScalar.hcast .I64 t).val = t.val := hcast64 t (by scalar_tac)
    have c2 : (UScalar.hcast .I64 n).val = n.val := hcast64 n (by scalar_tac)
    rw [g, g, ← ha]
    split
    · rename_i k
      have k : u.val = t.val := by rw [k, c1]
      refine spec_bind (slice_index table i hi) fun a' ha' => spec_bind (array_index a' 1#usize (by simp; omega)) fun w hw => ?_
      split
      · rename_i k'
        have k' : w.val = n.val := by rw [k', c2]
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos ⟨hu ▸ k, ha ▸ ha' ▸ hw ▸ k'⟩]; rfl, trivial⟩
      · rename_i k'
        refine (spec_ok _).2 ⟨_, rfl, (if_neg fun h => k' (IScalar.eq_of_val_eq ?_)).symm, trivial⟩
        rw [c2, hw, ha', ← ha]; exact h.2
    · rename_i k
      refine (spec_ok _).2 ⟨_, rfl, (if_neg fun h => k (IScalar.eq_of_val_eq ?_)).symm, trivial⟩
      rw [c1, hu]; exact h.1
  · intro it it' x e
    unfold params.find_loop.body
    simp [e]
/-- The twelve columns of a row. -/
def columns (ρ : Row) : List ℤ := [ρ.t, ρ.n, (match ρ.dist with | .gauss a _ => a | .uniform => 0 : ℕ),
  (match ρ.dist with | .gauss _ b => b | .uniform => 0 : ℕ), ρ.K, ρ.V, ρ.hidden, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off, ρ.nb]
theorem basic_row (hρ : ρ ∈ served) (s : params.Suite) (hs : s = suiteName ρ) (x : Slice I64) (K : ℕ) (hK : K < 2 ^ 16)
    (hx : (ints x.val).take 12 = columns { ρ with K := K }) : params.basic s x ⦃ r => r.wanted = false ∧ r.attempts.val = K ∧
      ∀ a : Usize, a.val = ρ.K → IsRow { r with attempts := a, wanted := decide (Form.mode = .wanted) } ρ ⦄ := by
  have hl : 12 ≤ x.val.length := by have := congrArg List.length hx; simp [columns] at this; omega
  have g (k : Usize) (hk : k.val < 12) : x.index_usize k ⦃ y => y.val = (columns { ρ with K := K })[k.val]! ⦄ :=
    spec_mono (slice_index x k (by omega)) fun y hy => by
      rw [hy, ← ints_get, ← hx, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  obtain ⟨b1, b2, b3⟩ := masked_bounds ρ hρ
  obtain ⟨f1, -, f2, -, -, f3, f4⟩ := masked_facts ρ hρ
  have e : params.Suite.set s = ok 87#u8 := by rw [hs, suiteName]; split_ifs <;> rfl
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
  refine ⟨rfl, ucast k hk (by omega) (by simp), fun _ ea => ⟨hρ, hs, rfl, by unfold params.ML_DSA_87; constructor <;> rfl, et, en, ?_, ea,
    ucast h hh (by omega) (by simp), hl, hf, by unfold params.ML_DSA_87; rfl, hd, ⟨_, rfl, ucast v hv (by simp) (by simp),
      ucast m hm (by simp) (by simp), ucast o ho (by simp) (by simp), ucast b hb (by omega) (by simp)⟩, rfl, rfl, rfl⟩⟩
  have e1 := ucast (ty := .U64) p hp (by simp) (by simp)
  have e2 := ucast (ty := .U64) p' hp' (by simp) (by simp)
  show [(IScalar.hcast .U64 p).val, (IScalar.hcast .U64 p').val] = _
  rw [e1, e2]; cases ρ.dist <;> rfl
theorem stock_lines : ∀ ρ ∈ stockRows, ∃ a < params.STOCK_87.val.length, lastAt (lines' params.STOCK_87.val) ρ.t ρ.n = some a ∧
    ((lines' params.STOCK_87.val)[a]!).take 12 = columns ρ := by
  unfold params.STOCK_87; decide +kernel
theorem gauss_lines : ∀ ρ ∈ gaussRows, ∃ a < params.MASKED_87.val.length, lastAt (lines' params.MASKED_87.val) ρ.t ρ.n = some a ∧
    ((lines' params.MASKED_87.val)[a]!).take 12 = columns ρ := by
  unfold params.MASKED_87; decide +kernel
theorem stock_dist : ∀ ρ ∈ stockRows, ρ.dist = .uniform := by decide +kernel
theorem gauss_dist : ∀ ρ ∈ gaussRows, ρ.dist ≠ .uniform := by decide +kernel
theorem flag_lines : ∀ ρ ∈ flagRows, ∃ a < params.STOCK_87.val.length, lastAt (lines' params.STOCK_87.val) ρ.t ρ.n = some a ∧
    ∃ K < 2 ^ 8, ((lines' params.STOCK_87.val)[a]!).take 12 = columns { ρ with K := K } ∧ ((lines' params.STOCK_87.val)[a]!)[12]! = ρ.K := by
  unfold params.STOCK_87; decide +kernel
theorem masked_split (ρ : Row) (h : ρ ∈ masked) : if ρ.dist = .uniform then ρ ∈ stockRows else ρ ∈ gaussRows := by
  rcases List.mem_append.1 h with h | h
  exacts [by rw [if_pos (stock_dist ρ h)]; exact h, by rw [if_neg (gauss_dist ρ h)]; exact h]
theorem lines_get {W : Usize} (x : List (Array I64 W)) {a : ℕ} (h : a < x.length) : (lines' x)[a]! = ints (x[a]!).val := by
  rw [lines', getElem!_pos (x.map _) a (by simpa using h), List.getElem_map, getElem!_pos x a h]
/-- The row that Row::find gives holds the model's row once the option is set. -/
def Found (r : params.Row) (ρ : Row) : Prop := r.wanted = false ∧ IsRow { r with wanted := decide (Form.mode = .wanted) } ρ
theorem flags_first_row (hρ : ρ ∈ served) (e : Form.mode = .flags) (x : Array I64 13#usize) (K : ℕ) (hK : K < 2 ^ 8)
    (h1 : (ints x.val).take 12 = columns { ρ with K := K }) (h2 : (ints x.val)[12]! = ρ.K) :
    params.flags_first .Flags87 x ⦃ r => Found r ρ ⦄ := by
  unfold params.flags_first
  simp only [lift, bind_tc_ok]
  refine spec_bind (basic_row hρ _ (by rw [suiteName, if_pos e]) _ K (by omega) (by rw [to_slice_val, h1])) fun r h =>
    spec_bind (array_index x 12#usize (by simp)) fun y hy => (spec_ok _).2 ⟨h.1, h.2.2 _ ?_⟩
  exact ucast y (by rw [hy, ← h2, ints_get]; rfl) (by have := (masked_facts ρ hρ).1; omega) (by simp)
theorem find_row (hl : ρ ∈ listed) (s : params.Suite) (hs : s = suiteName ρ) (t n : U16)
    (ht : t.val = ρ.t) (hn : n.val = ρ.n) : params.Row.find s t n ⦃ r => ∃ row, r = some row ∧ Found row ρ ⦄ := by
  have hρ := listed_served hl
  have K := (masked_facts ρ hρ).1
  obtain ⟨e, hm⟩ | ⟨e, hm, -⟩ := listed_cases hl
  · obtain ⟨a, ha, h1, K, hK, h2, h3⟩ := flag_lines ρ hm
    obtain rfl : s = .Flags87 := by rw [hs, suiteName, if_pos e]
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    refine spec_bind (find_spec (W := 13#usize) (by decide) _ t n) fun o ho => ?_
    rw [ht, hn, to_slice_val, h1] at ho
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    simp only [branch_some, bind_tc_ok]
    exact spec_bind (array_index _ w (by simpa using ha)) fun x hx => spec_bind (flags_first_row hρ e x K hK
      (by rw [hx, ← lines_get _ ha, h2]) (by rw [hx, ← lines_get _ ha, h3])) fun r h => (spec_ok _).2 ⟨r, rfl, h⟩
  have hm := masked_split ρ hm
  by_cases hd : ρ.dist = .uniform
  · rw [if_pos hd] at hm
    obtain ⟨a, ha, h1, h2⟩ := stock_lines ρ hm
    obtain rfl : s = .Masked87 := by rw [hs, suiteName, if_neg e, if_pos hd]
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    rw [if_pos (by have := (by decide +kernel : ∀ ρ ∈ stockRows, ρ.n ≤ 5) ρ hm; scalar_tac)]
    refine spec_bind (find_spec (W := 13#usize) (by decide) _ t n) fun o ho => ?_
    rw [ht, hn, to_slice_val, h1] at ho
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (array_index _ w (by simpa using ha)) fun x hx => spec_bind (basic_row hρ _ hs _ ρ.K (by omega) ?_) fun r h =>
      (spec_ok _).2 ⟨r, rfl, h.1, h.2.2 _ h.2.1⟩
    rw [to_slice_val, hx, ← lines_get _ ha, h2]
  · rw [if_neg hd] at hm
    obtain ⟨a, ha, h1, h2⟩ := gauss_lines ρ hm
    obtain rfl : s = .Gaussian87 := by rw [hs, suiteName, if_neg e, if_neg hd]
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    refine spec_bind (find_spec (W := 12#usize) (by decide) _ t n) fun o ho => ?_
    rw [ht, hn, to_slice_val, h1] at ho
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (array_index _ w (by simpa using ha)) fun x hx => spec_bind (basic_row hρ _ hs _ ρ.K (by omega) ?_) fun r h =>
      (spec_ok _).2 ⟨r, rfl, h.1, h.2.2 _ h.2.1⟩
    rw [to_slice_val, hx, ← lines_get _ ha, h2]
theorem IsRow.lower {row : params.Row} (h : IsRow row ρ) {K : ℕ} (m : { ρ with K := K } ∈ served) (a : Usize) (ha : a.val = K) :
    IsRow { row with attempts := a } { ρ with K := K } :=
  { h with mem := m, attempts := ha }
/-- The row that Row::find gives holds a served row once its attempts are set. -/
theorem find_served (hρ : ρ ∈ served) (t n : U16) (ht : t.val = ρ.t) (hn : n.val = ρ.n) : params.Row.find (suiteName ρ) t n ⦃ r =>
    ∃ row, r = some row ∧ ρ.t < ρ.K ∧ ρ.K ≤ row.attempts.val ∧ (¬ Form.fewer → row.attempts.val = ρ.K) ∧
      ∀ a : Usize, a.val = ρ.K → IsRow { row with attempts := a, wanted := decide (Form.mode = .wanted) } ρ ⦄ := by
  obtain ⟨ρ₀, m₀, K, lo, hi, rfl, own⟩ := served_from hρ
  refine spec_mono (find_row m₀ _ rfl t n ht hn) fun _ ⟨row, e, _, hr⟩ => ?_
  have ea : row.attempts.val = ρ₀.K := hr.attempts
  exact ⟨row, e, lo, ea ▸ hi, fun f => ea.trans (own f).symm, fun a ha => hr.lower hρ a ha⟩
theorem lastAt_some {T : List (List ℤ)} {t n a : ℕ} (h : lastAt T t n = some a) : a < T.length ∧ (T[a]!)[0]! = t ∧ (T[a]!)[1]! = n := by
  suffices ∀ (l : List ℕ) (f : Option ℕ), (∀ b ∈ l, b < T.length) → (∀ b ∈ f, b < T.length ∧ (T[b]!)[0]! = (t : ℤ) ∧ (T[b]!)[1]! = (n : ℤ)) →
      ∀ b ∈ l.foldl (fun f a => if (T[a]!)[0]! = (t : ℤ) ∧ (T[a]!)[1]! = (n : ℤ) then some a else f) f,
        b < T.length ∧ (T[b]!)[0]! = (t : ℤ) ∧ (T[b]!)[1]! = (n : ℤ) from this _ none (by simp) (by simp) a h
  intro l
  induction l with
  | nil => exact fun f _ h => h
  | cons c l ih =>
    refine fun f h1 h2 => ih _ (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) fun b hb => ?_
    dsimp only at hb
    split at hb
    · obtain rfl := Option.some.inj hb; exact ⟨h1 _ List.mem_cons_self, ‹_›⟩
    · exact h2 b hb
theorem stock_known : ∀ a < params.STOCK_87.val.length, ((lines' params.STOCK_87.val)[a]!)[1]! ≤ 5 →
    ∃ ρ ∈ stockRows, ((lines' params.STOCK_87.val)[a]!).take 12 = columns ρ := by
  unfold params.STOCK_87; decide +kernel
theorem gauss_known : ∀ a < params.MASKED_87.val.length, ∃ ρ ∈ gaussRows, ((lines' params.MASKED_87.val)[a]!).take 12 = columns ρ := by
  unfold params.MASKED_87; decide +kernel
theorem columns_sizes {x : List ℤ} (h : x.take 12 = columns ρ) : x[0]! = ρ.t ∧ x[1]! = ρ.n := by
  match x, h with
  | a :: b :: _, h => simp only [columns, List.take_succ_cons, List.cons.injEq] at h; exact ⟨h.1, h.2.1⟩
theorem flag_known : ∀ a < params.STOCK_87.val.length, ((lines' params.STOCK_87.val)[a]!)[1]! ≤ 5 →
    ∃ ρ ∈ flagRows, ((lines' params.STOCK_87.val)[a]!)[0]! = ρ.t ∧ ((lines' params.STOCK_87.val)[a]!)[1]! = ρ.n := by
  unfold params.STOCK_87; decide +kernel
/-- A size at which a suite of the mode has a line is the size of a row of the model. -/
theorem find_sizes (s : params.Suite) (t n : U16) (hs : if Form.mode = .flags then s = .Flags87 ∧ n.val ≤ 5 else s = .Masked87 ∨ s = .Gaussian87)
    (ht : Form.mode = .wanted → 3 ≤ t.val) :
    (∃ ρ ∈ listed, s = suiteName ρ ∧ t.val = ρ.t ∧ n.val = ρ.n) ∨ params.Row.find s t n ⦃ r => r = none ⦄ := by
  split at hs
  · rename_i e
    obtain ⟨rfl, hn⟩ := hs
    cases ho : lastAt (lines' params.STOCK_87.val) t.val n.val with
    | some w =>
      obtain ⟨h1, h2, h3⟩ := lastAt_some ho
      obtain ⟨ρ, hρ, a1, a2⟩ := flag_known w (by simpa [lines'] using h1) (by rw [h3]; omega)
      exact .inl ⟨ρ, by unfold listed; rw [e]; exact hρ, by rw [suiteName, if_pos e], by omega, by omega⟩
    | none =>
      refine .inr ?_
      unfold params.Row.find
      simp only [lift, bind_tc_ok]
      refine spec_bind (find_spec (W := 13#usize) (by decide) _ t n) fun o h => ?_
      rw [to_slice_val, ho, Option.map_eq_none_iff] at h
      simp [h]
  rename_i e
  rcases hs with rfl | rfl
  · by_cases hn : n.val ≤ 5
    swap
    · refine .inr ?_
      unfold params.Row.find
      simp only [lift, bind_tc_ok]
      rw [if_neg (by scalar_tac)]; simp
    cases ho : lastAt (lines' params.STOCK_87.val) t.val n.val with
    | some w =>
      obtain ⟨h1, h2, h3⟩ := lastAt_some ho
      obtain ⟨ρ, hρ, a⟩ := stock_known w (by simpa [lines'] using h1) (by rw [h3]; omega)
      have := columns_sizes a
      exact .inl ⟨ρ, listed_of (List.mem_append_left _ hρ) e fun x => by have := ht x; omega,
        by rw [suiteName, if_neg e, if_pos (stock_dist ρ hρ)], by omega, by omega⟩
    | none =>
      refine .inr ?_
      unfold params.Row.find
      simp only [lift, bind_tc_ok]
      rw [if_pos (by scalar_tac)]
      refine spec_bind (find_spec (W := 13#usize) (by decide) _ t n) fun o h => ?_
      rw [to_slice_val, ho, Option.map_eq_none_iff] at h
      simp [h]
  · cases ho : lastAt (lines' params.MASKED_87.val) t.val n.val with
    | some w =>
      obtain ⟨h1, h2, h3⟩ := lastAt_some ho
      obtain ⟨ρ, hρ, a⟩ := gauss_known w (by simpa [lines'] using h1)
      have := columns_sizes a
      exact .inl ⟨ρ, listed_of (List.mem_append_right _ hρ) e fun x => by have := ht x; omega,
        by rw [suiteName, if_neg e, if_neg (gauss_dist ρ hρ)], by omega, by omega⟩
    | none =>
      refine .inr ?_
      unfold params.Row.find
      simp only [lift, bind_tc_ok]
      refine spec_bind (find_spec (W := 12#usize) (by decide) _ t n) fun o h => ?_
      rw [to_slice_val, ho, Option.map_eq_none_iff] at h
      simp [h]
end Rime.Mldsa87.MaskedForm.Tie
