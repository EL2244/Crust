import Refine.RimeSeeded.Proof.Entries
import Refine.RimeSeeded.Proof.Links
import Refine.Rime.Proof.Params
/-! # params.rs: the rows with keys from seeds, and the lengths that a row fixes -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n}

theorem row_facts : ∀ ρ ∈ Estimates.rows, ρ.V < 2 ^ 28 ∧ ρ.nb ≤ 12 ∧ ρ.n.choose (ρ.t - 1) ≤ 210 ∧ (ρ.n - 1).choose (ρ.t - 1) ≤ 84 := by
  decide +kernel
theorem pieces_le (h : ρ ∈ Estimates.rows) : (pieceSets (G φ κ)).length ≤ 210 := pieceSets_length (G := G φ κ) ▸ (row_facts ρ h).2.2.1
theorem held_le (h : ρ ∈ Estimates.rows) (i : Party (G φ κ)) : (held i).length ≤ 84 := held_length i ▸ (row_facts ρ h).2.2.2
theorem dealt_le (h : ρ ∈ Estimates.rows) (i : Party (G φ κ)) : (dealtBy i).length ≤ 84 := (dealtBy_le i).trans (held_le h i)
theorem width_le (h : ρ ∈ Estimates.rows) : (G φ κ).width ≤ 256 := by
  have := sizes ρ h; have := pieces_le (φ := φ) (κ := κ) h
  show ρ.n + (pieceSets (G φ κ)).length ≤ 256
  omega
theorem secretLength_le (i : Party (G φ κ)) : secretLength i ≤ (G φ κ).width := (Tie.held_le i).trans (Nat.le_add_left ..)

section
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem IsRow.sizes : 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 10 := by have := Seeded.sizes ρ hr.mem; omega
theorem IsRow.stock : params.Suite.stock row.suite = ok (decide (ρ.dist = .uniform)) := by
  rw [hr.suite, suiteName]; split_ifs <;> simp [*, params.Suite.stock]
theorem seeded_row : params.Suite.seeded row.suite ⦃ r => r = true ⦄ := by rw [hr.seeded]; simp
theorem form_row : params.Row.form row ⦃ r => r = .Flags ⦄ := by rw [hr.form]; simp
theorem dealt_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : sets.dealt row.t row.n j ⦃ r => ArePieces r.val (dealtBy i) ⦄ :=
  dealt_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ρ.t; omega) hr.sizes.2.1 (by have := hr.sizes; show ρ.n ≤ 16; omega) h
theorem bits_row : params.Row.bits row ⦃ r => r.val = 10 ⦄ := by
  unfold params.Row.bits; simp [hr.form, form_eq]
theorem part_len_row : params.Row.part_len row ⦃ r => r.val = 1920 ⦄ := by
  unfold params.Row.part_len
  have := hr.level.k
  step with bits_row hr as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  scalar_tac
theorem image_len_row : params.Row.image_len row ⦃ r => r.val = 4416 ⦄ := by
  unfold params.Row.image_len
  have := hr.level.k
  step as ⟨e, he⟩
  scalar_tac
theorem response_len_row : params.Row.response_len row ⦃ r => r.val = 3680 ⦄ := by
  unfold params.Row.response_len
  have := hr.level.l'
  step as ⟨e, he⟩
  scalar_tac
theorem coin_len_row : params.Row.coin_len row ⦃ r => r.val = 96 ⦄ := by
  unfold params.Row.coin_len; simp [hr.seeded]
theorem ids_len_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : params.Row.ids_len row j ⦃ r => r.val = idsLen i ⦄ := by
  unfold params.Row.ids_len
  simp only [hr.seeded, bind_tc_ok, if_true]
  have := dealt_le hr.mem i
  step with dealt_row hr h as ⟨v, hv⟩
  have hl := hv.length
  step as ⟨c, hc⟩
  rw [hc, idsLen, vec_len_val, hl]
theorem keys_row : params.Row.keys row ⦃ r => r.val = 0 ⦄ := by
  unfold params.Row.keys
  simp [hr.seeded]
theorem held_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : sets.held row.t row.n j ⦃ r => ArePieces r.val (held i) ⦄ :=
  held_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ρ.t; omega) (by have := hr.sizes; show ρ.n ≤ 16; omega) h
theorem pieces_row : sets.pieces row.t row.n ⦃ r => ArePieces r.val (pieceSets (G φ κ)) ⦄ :=
  pieces_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ρ.t; omega) (by have := hr.sizes; show ρ.n ≤ 16; omega)
theorem secret_len_row (i : Party (G φ κ)) : params.Row.secret_len row ⦃ r => r.val = 32 * secretLength i ⦄ := by
  unfold params.Row.secret_len
  have h2 := hr.sizes
  have h6 := held_le (φ := φ) (κ := κ) hr.mem ⟨0, by show 0 < ρ.n; omega⟩
  step with keys_row hr as ⟨a, ha⟩
  step with held_row hr (φ := φ) (κ := κ) (j := 1#u16) (i := ⟨0, by show 0 < ρ.n; omega⟩) rfl as ⟨v, hv⟩
  have hl := hv.length
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha, vec_len_val, hl, secretLength, held_length, held_length]
  simp
theorem z_row (m : Usize) (hm : m.val = 0) : params.Row.z row m ⦃ r => r.val = ρ.Z ⦄ := by
  unfold params.Row.z
  obtain ⟨x, hx, hv, -⟩ := hr.places
  obtain ⟨-, -, -, -, -, -, -, h1⟩ := Seeded.sizes ρ hr.mem
  have h2 := (row_facts ρ hr.mem).1
  have hd := hr.d
  step as ⟨a, ha⟩
  have : a.val * row.d.val ≤ 64 * 60 * 60 := by rw [ha, hd]; nlinarith
  step as ⟨b, hb⟩
  have hl : m.val < row.places.val.length := by simp [hx, hm]
  step as ⟨p, hp⟩
  have e : p = x := by simp [hp, hx, hm]
  have : b.val * p.v.val ≤ 64 * 60 * 60 * 2 ^ 28 := by rw [e, hv, hb]; exact Nat.mul_le_mul this h2.le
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
  obtain ⟨-, -, -, -, -, -, -, h1⟩ := Seeded.sizes ρ hr.mem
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
def estimates (ρ : Estimates.Row) : List ℤ := [(ρ.u1 : ℤ), ρ.u2, ρ.outside, ρ.inside, (ρ.own.elim 0 (·.1) : ℕ), (ρ.own.elim 0 (·.2.1) : ℕ),
  (ρ.own.elim 0 (·.2.2) : ℕ)]
theorem basic_row (hρ : ρ ∈ Estimates.rows) (s : params.Suite) (hs : s = suiteName ρ) (x : Slice I64) (K : ℕ) (hK : K < 2 ^ 16)
    (hx : (ints x.val).take 12 = columns { ρ.toRow with K := K }) : params.basic s x ⦃ r => r.attempts.val = K ∧
      ints r.estimate.val = [0, 0, 0, 0, 0, 0, 0] ∧
      ∀ (a : Usize) e, a.val = ρ.K → ints e.val = estimates ρ → IsRow { r with attempts := a, estimate := e } ρ ⦄ := by
  have hl : 12 ≤ x.val.length := by have := congrArg List.length hx; simp [columns] at this; omega
  have g (k : Usize) (hk : k.val < 12) : x.index_usize k ⦃ y => y.val = (columns { ρ.toRow with K := K })[k.val]! ⦄ :=
    spec_mono (slice_index x k (by omega)) fun y hy => by
      rw [hy, ← ints_get, ← hx, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  obtain ⟨b1, b2, b3, -, f1, f2, -⟩ := sizes ρ hρ
  obtain ⟨f3, f4, -⟩ := row_facts ρ hρ
  have e : params.Suite.set s = ok 65#u8 := by rw [hs, suiteName]; split_ifs <;> rfl
  unfold params.basic
  simp only [e, bind_tc_ok, if_true, lift]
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
    have : w = 1#u64 ∨ w = 2#u64 ∨ w = 3#u64 ∨ w = 4#u64 ∨ w = 5#u64 := by
      rcases (by omega : w.val = 1 ∨ w.val = 2 ∨ w.val = 3 ∨ w.val = 4 ∨ w.val = 5) with h | h | h | h | h <;>
        simp [UScalar.eq_equiv, h]
    rw [Row.L, ← ec]
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact (spec_ok _).2 rfl
  refine spec_bind el fun d hd => (spec_ok _).2 ?_
  refine ⟨ucast k hk (by omega) (by simp), rfl, fun _ _ ea ee => ⟨hρ, hs, rfl, rfl, by unfold params.ML_DSA_65; constructor <;> rfl, et, en, ?_, ea,
    ucast h hh (by omega) (by simp), hl, hf, by unfold params.ML_DSA_65; rfl, hd, ⟨_, rfl, ucast v hv (by simp) (by simp),
      ucast m hm (by simp) (by simp), ucast o ho (by simp) (by simp), ucast b hb (by omega) (by simp)⟩, ee, rfl⟩⟩
  have e1 := ucast (ty := .U64) p hp (by simp) (by simp)
  have e2 := ucast (ty := .U64) p' hp' (by simp) (by simp)
  show [(IScalar.hcast .U64 p).val, (IScalar.hcast .U64 p').val] = _
  rw [e1, e2]; cases ρ.dist <;> rfl
theorem rows_split : ∀ ρ ∈ Estimates.rows, if ρ.dist = .uniform then ρ ∈ Estimates.stockRows else ρ ∈ Estimates.estimateRows := by
  intro ρ h
  rcases List.mem_append.1 h with h | h
  · rw [if_neg ((by decide +kernel : ∀ ρ ∈ Estimates.estimateRows, ρ.dist ≠ .uniform) ρ h)]; exact h
  · rw [if_pos ((by decide +kernel : ∀ ρ ∈ Estimates.stockRows, ρ.dist = .uniform) ρ h)]; exact h
theorem stock_lines : ∀ ρ ∈ Estimates.stockRows, ∃ a < params.STOCK_65.val.length, lastAt (lines' params.STOCK_65.val) ρ.t ρ.n = some a ∧
    estimates ρ = [0, 0, 0, 0, 0, 0, 0] ∧ ∃ K < 2 ^ 8, ((lines' params.STOCK_65.val)[a]!).take 12 = columns { ρ.toRow with K := K } ∧
      ((lines' params.STOCK_65.val)[a]!)[12]! = ρ.K := by
  unfold params.STOCK_65; decide +kernel
theorem estimate_lines : ∀ ρ ∈ Estimates.estimateRows, ∃ a < params.ESTIMATES_65.val.length,
    lastAt (lines' params.ESTIMATES_65.val) ρ.t ρ.n = some a ∧ ((lines' params.ESTIMATES_65.val)[a]!).take 12 = columns ρ.toRow ∧
      ((lines' params.ESTIMATES_65.val)[a]!).drop 12 = estimates ρ := by
  unfold params.ESTIMATES_65; decide +kernel
theorem find_row (hρ : ρ ∈ Estimates.rows) (s : params.Suite) (hs : s = suiteName ρ) (t n : U16)
    (ht : t.val = ρ.t) (hn : n.val = ρ.n) : params.Row.find s t n ⦃ r => ∃ row, r = some row ∧ IsRow row ρ ⦄ := by
  obtain ⟨-, lt, -, -, K, -⟩ := sizes ρ hρ
  have hm := rows_split ρ hρ
  by_cases hd : ρ.dist = .uniform
  · rw [if_pos hd] at hm
    obtain ⟨a, ha, h1, h0, K', hK, h2, h3⟩ := stock_lines ρ hm
    obtain rfl : s = .Seeded65 := by rw [hs, suiteName, if_pos hd]
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    rw [if_pos (by scalar_tac)]
    refine spec_bind (find_spec (W := 13#usize) (by decide) _ t n) fun o ho => ?_
    rw [ht, hn, to_slice_val, h1] at ho
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (array_index _ w (by simpa using ha)) fun x hx => ?_
    rw [lines_get _ ha, ← hx] at h2 h3
    unfold params.flags_first
    simp only [lift, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (basic_row hρ _ hs _ K' (by omega) (by rw [to_slice_val, h2])) fun r h =>
      spec_bind (array_index x 12#usize (by simp)) fun y hy => (spec_ok _).2 ⟨_, rfl, h.2.2 _ r.estimate ?_ (h0 ▸ h.2.1)⟩
    exact ucast y (by rw [hy, ← h3, ints_get]; rfl) (by omega) (by simp)
  · rw [if_neg hd] at hm
    obtain ⟨a, ha, h1, h2, h3⟩ := estimate_lines ρ hm
    obtain rfl : s = .Estimates65 := by rw [hs, suiteName, if_neg hd]
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    refine spec_bind (find_spec (W := 19#usize) (by decide) _ t n) fun o ho => ?_
    rw [ht, hn, to_slice_val, h1] at ho
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (array_index _ w (by simpa using ha)) fun x hx => ?_
    rw [lines_get _ ha, ← hx] at h2 h3
    unfold params.with_estimates
    simp only [lift, bind_tc_ok, LawfulMonad.bind_assoc, Array.to_slice_mut, uncurry_apply_pair]
    refine spec_bind (basic_row hρ _ hs _ ρ.K (by omega) (by rw [to_slice_val, h2])) fun r h => ?_
    step as ⟨s2, e1, e2⟩
    step as ⟨s3, e3⟩
    refine ⟨_, rfl, h.2.2 r.attempts _ h.1 ?_⟩
    rw [e3, Array.from_slice_val _ _ (by simpa using e2), e1, ← h3, to_slice_val, ints, ints, List.map_drop]
theorem stock_known : ∀ a < params.STOCK_65.val.length, ((lines' params.STOCK_65.val)[a]!)[1]! ≤ 5 →
    ((lines' params.STOCK_65.val)[a]!)[0]! < ((lines' params.STOCK_65.val)[a]!)[1]! → ∃ ρ ∈ Estimates.rows, ρ.dist = .uniform ∧
      ((lines' params.STOCK_65.val)[a]!)[0]! = ρ.t ∧ ((lines' params.STOCK_65.val)[a]!)[1]! = ρ.n := by
  unfold params.STOCK_65; decide +kernel
theorem estimate_known : ∀ a < params.ESTIMATES_65.val.length, ∃ ρ ∈ Estimates.rows, ρ.dist ≠ .uniform ∧
    ((lines' params.ESTIMATES_65.val)[a]!)[0]! = ρ.t ∧ ((lines' params.ESTIMATES_65.val)[a]!)[1]! = ρ.n := by
  unfold params.ESTIMATES_65; decide +kernel
/-- A size at which one of the two suites has a line is the size of a row of the model. -/
theorem find_sizes (s : params.Suite) (t n : U16) (hs : s = .Estimates65 ∨ s = .Seeded65 ∧ n.val ≤ 5) :
    (∃ ρ ∈ Estimates.rows, s = suiteName ρ ∧ t.val = ρ.t ∧ n.val = ρ.n) ∨ params.Row.find s t n ⦃ r => r = none ⦄ := by
  rcases hs with rfl | ⟨rfl, hn⟩
  · cases ho : lastAt (lines' params.ESTIMATES_65.val) t.val n.val with
    | some w =>
      obtain ⟨h1, h2, h3⟩ := lastAt_some ho
      obtain ⟨ρ, hρ, a0, a1, a2⟩ := estimate_known w (by simpa [lines'] using h1)
      exact .inl ⟨ρ, hρ, by rw [suiteName, if_neg a0], by omega, by omega⟩
    | none =>
      refine .inr ?_
      unfold params.Row.find
      simp only [lift, bind_tc_ok]
      refine spec_bind (find_spec (W := 19#usize) (by decide) _ t n) fun o h => ?_
      rw [to_slice_val, ho, Option.map_eq_none_iff] at h
      simp [h]
  by_cases lt : t.val < n.val
  swap
  · refine .inr ?_
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    rw [if_neg (by scalar_tac)]; simp
  cases ho : lastAt (lines' params.STOCK_65.val) t.val n.val with
  | some w =>
    obtain ⟨h1, h2, h3⟩ := lastAt_some ho
    obtain ⟨ρ, hρ, a0, a1, a2⟩ := stock_known w (by simpa [lines'] using h1) (by rw [h3]; omega) (by rw [h2, h3]; omega)
    exact .inl ⟨ρ, hρ, by rw [suiteName, if_pos a0], by omega, by omega⟩
  | none =>
    refine .inr ?_
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    rw [if_pos (by scalar_tac)]
    refine spec_bind (find_spec (W := 13#usize) (by decide) _ t n) fun o h => ?_
    rw [to_slice_val, ho, Option.map_eq_none_iff] at h
    simp [h]
end Rime.Tie.Seeded
