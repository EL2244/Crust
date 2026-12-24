import Refine.RimeOpen.Proof.Entries
import Refine.Rime.Proof.Params
/-! # params.rs: the rows of the open form, and the lengths that a row fixes -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Rime.Encoding
open Rime.Tie (IsSet IsParty ArePieces hcast32 form_eq has_model place_model size_model held_model pieces_model held_le_six
  held_length rank identity_len row_clone)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

theorem line_facts : ∀ ℓ ∈ lines, 2 ≤ ℓ.t ∧ ℓ.t ≤ ℓ.n ∧ ℓ.n ≤ 5 ∧ 5 ≤ ℓ.K ∧ ℓ.K ≤ 244 ∧ ℓ.hidden < 2 ^ 16 ∧
    1 ≤ ℓ.places.length ∧ ℓ.places.length ≤ 4 ∧ ∀ P ∈ ℓ.places, P.V < 2 ^ 28 ∧ P.nb ≤ 9 := by decide +kernel

theorem leading_zeros_val (x : U32) : (core.num.U32.leading_zeros x).val = 32 - x.val.size := by
  have : BitVec.leadingZeros x.bv = 32 - x.val.size := by
    unfold BitVec.leadingZeros
    split_ifs with c
    · rw [show x.val = 0 from congrArg BitVec.toNat c]; rfl
    · have c' : x.val ≠ 0 := fun h => c (BitVec.eq_of_toNat_eq h)
      have h1 := Nat.lt_size.2 (Nat.pow_log_le_self 2 c')
      have h2 := Nat.size_le.2 (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.val)
      show 32 - Nat.log 2 x.val - 1 = _
      omega
  rw [core.num.U32.leading_zeros, this]
  exact u32_mk_val _ (by have := Nat.size_le.2 x.hBounds; omega)

section
variable {row : params.Row} (hr : IsLine row ℓ)
include hr
theorem IsLine.sizes : 2 ≤ ℓ.t ∧ ℓ.t ≤ ℓ.n ∧ ℓ.n ≤ 5 := by
  obtain ⟨a, b, c, -⟩ := line_facts ℓ hr.mem; exact ⟨a, b, c⟩
theorem IsLine.places_length : row.places.val.length = ℓ.places.length := hr.places.length_eq
theorem IsLine.seeded : params.Suite.seeded row.suite = ok false := by rw [hr.suite]; rfl
theorem IsLine.stock : params.Suite.stock row.suite = ok false := by rw [hr.suite]; rfl
theorem seeded_row : params.Suite.seeded row.suite ⦃ r => r = false ⦄ := by rw [hr.seeded]; simp
theorem form_row : params.Row.form row ⦃ r => r = .Open ⦄ := by rw [hr.form]; simp
theorem bits_row : params.Row.bits row ⦃ r => r.val = bits ℓ.t ⦄ := by
  unfold params.Row.bits
  have := hr.sizes; have ht := hr.t
  simp only [hr.form, form_eq, decide_true, bind_tc_ok, if_true, lift]
  have hf : (core.convert.num.FromU32U16.from row.t).val = row.t.val := by simp
  step as ⟨i1, hi1⟩
  have e : i1.val = 1023 * ℓ.t := by rw [hi1, hf, ht]
  have hs : i1.val.size ≤ 32 := Nat.size_le.2 i1.hBounds
  have hz : (core.num.U32.leading_zeros i1).val ≤ core.num.U32.BITS.val := by
    rw [leading_zeros_val]; simp [core.num.U32.BITS]
  step with UScalar.sub_spec as ⟨r, hr'⟩
  rw [hr', leading_zeros_val, bits, ← e]; simp [core.num.U32.BITS]; omega
theorem part_len_row : params.Row.part_len row ⦃ r => r.val = 192 * bits ℓ.t ⦄ := by
  unfold params.Row.part_len
  have := hr.level.k; have := hr.sizes
  have hb : bits ℓ.t ≤ 13 := by
    unfold bits; obtain ⟨a, b, c⟩ := hr.sizes
    have : ℓ.t ≤ 5 := by omega
    interval_cases ℓ.t <;> decide
  step with bits_row hr as ⟨b, hb'⟩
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
theorem coin_len_row : params.Row.coin_len row ⦃ r => r.val = 64 ⦄ := by
  unfold params.Row.coin_len; simp [hr.seeded]
theorem ids_len_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : params.Row.ids_len row j ⦃ r => r.val = idsLen i ⦄ := by
  unfold params.Row.ids_len
  simp only [hr.seeded, hr.form, form_eq, bind_tc_ok, lift, idsLen, decide_true, if_true, Bool.false_eq_true, if_false]
  have hm : (64#usize).val + params.IDENTITY.val ≤ Usize.max := by rw [identity_len]; scalar_tac
  step as ⟨r, hr'⟩
  rw [hr', identity_len]
theorem keys_row : params.Row.keys row ⦃ r => r.val = 1 ⦄ := by
  unfold params.Row.keys
  simp [hr.seeded, hr.form, form_eq]
theorem held_row {j : U16} {i : Party (G φ κ)} (h : IsParty j i) : sets.held row.t row.n j ⦃ r => ArePieces r.val (held i) ⦄ :=
  held_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ℓ.t; omega) (by have := hr.sizes; show ℓ.n ≤ 16; omega) h
theorem pieces_row : sets.pieces row.t row.n ⦃ r => ArePieces r.val (pieceSets (G φ κ)) ⦄ :=
  pieces_model (G φ κ) hr.t hr.n (by have := hr.sizes; show 1 ≤ ℓ.t; omega) (by have := hr.sizes; show ℓ.n ≤ 16; omega)
theorem secret_len_row (i : Party (G φ κ)) : params.Row.secret_len row ⦃ r => r.val = 32 * secretLength i ⦄ := by
  unfold params.Row.secret_len
  have h2 := hr.sizes
  have h6 := held_le_six (G := G φ κ) h2.2.2 ⟨0, by show 0 < ℓ.n; omega⟩
  step with keys_row hr as ⟨a, ha⟩
  step with held_row hr (φ := φ) (κ := κ) (j := 1#u16) (i := ⟨0, by show 0 < ℓ.n; omega⟩) rfl as ⟨v, hv⟩
  have hl := hv.length
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha, vec_len_val, hl, secretLength, held_length, held_length]
  simp
theorem z_row (m : Usize) (hm : m.val < ℓ.places.length) : params.Row.z row m ⦃ r => r.val = (ℓ.place m.val).Z ⦄ := by
  unfold params.Row.z
  obtain ⟨-, -, -, -, -, -, -, -, hP⟩ := line_facts ℓ hr.mem
  have hd := hr.d
  have hl : m.val < row.places.val.length := by rw [hr.places_length]; exact hm
  step as ⟨a, ha⟩
  have : a.val * row.d.val ≤ 64 := by rw [ha, hd]
  step as ⟨b, hb⟩
  step as ⟨p, hp⟩
  have hx : HoldsPlace p (ℓ.places[m.val]) := by
    have := List.forall₂_iff_get.1 hr.places
    rw [hp]; simpa using this.2 m.val hl hm
  have hv : p.v.val < 2 ^ 28 := by rw [hx.1]; exact (hP _ (List.getElem_mem hm)).1
  have : b.val * p.v.val ≤ 64 * 2 ^ 28 := by simp [hb, ha, hd] <;> omega
  step as ⟨c, hc⟩
  rw [hc, hb, ha, hd, hx.1, Line.place, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some, Place.Z]
theorem at_row {s i : U16} {S : Finset (Fin ℓ.n)} {j : Fin ℓ.n} (hs : IsSet s S) (hi : IsParty i j) :
    params.Row.at row s i ⦃ r => r.val = rank S j % ℓ.places.length ⦄ := by
  unfold params.Row.at
  step with place_model hs hi as ⟨a, ha⟩
  have hl : (alloc.vec.Vec.len row.places).val = ℓ.places.length := by simp [hr.places_length]
  have : 0 < ℓ.places.length := (line_facts ℓ hr.mem).2.2.2.2.2.2.1
  step as ⟨b, hb⟩
  rw [hb, ha, hl]
theorem weight_row {i s c : U16} {j : Party (G φ κ)} {S C : Finset (Fin ℓ.n)} (hi : IsParty i j) (hs : IsSet s S) (hc : IsSet c C)
    (hj : j ∈ S) : params.Row.weight row i s c ⦃ r => r.val = (G φ κ).weight j S C ⦄ := by
  unfold params.Row.weight
  have h2 := hr.sizes
  have hh : IsSet (s &&& ~~~c) (S \ C) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [UScalar.val_and, Nat.testBit_and, hs, Bool.eq_iff_iff, Bool.and_eq_true, testBit_setNo, testBit_setNo]
    have e : (~~~c).val = 2 ^ 16 - (setNo C + 1) := by
      rw [← hc]; show (~~~ c.bv).toNat = _; rw [BitVec.toNat_not]; show 2 ^ 16 - 1 - c.val = _; omega
    rw [e, Nat.testBit_two_pow_sub_succ (by rw [← hc]; exact u16_lt c), Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, testBit_setNo]
    exact ⟨fun ⟨⟨h, m⟩, _, n⟩ => ⟨h, mem_sdiff.2 ⟨m, fun x => n ⟨h, x⟩⟩⟩,
      fun ⟨h, m⟩ => ⟨⟨h, (mem_sdiff.1 m).1⟩, by omega, fun ⟨_, x⟩ => (mem_sdiff.1 m).2 x⟩⟩
  have key : j ∈ S \ C → (rank (S \ C) j = 0 ↔ (S \ C).min = ((j : Fin ℓ.n) : WithTop (Fin ℓ.n))) := fun hm => by
    rw [rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h
      exact le_antisymm (Finset.min_le hm) (Finset.le_min fun x hx => WithTop.coe_le_coe.2 (not_lt.1 (h hx)))
    · intro h x hx hlt
      have := Finset.min_le hx
      rw [h] at this
      exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hlt)
  refine spec_mono (P₀ := fun (r : I32) => r.val = if j ∈ S \ C ∧ rank (S \ C) j = 0 then 1 else 0) ?_ fun r hr' => ?_
  · simp only [lift, bind_tc_ok]
    step with has_model hh hi as ⟨b, hb⟩
    by_cases hm : j ∈ S \ C
    · simp only [hb, hm, decide_true, if_true, hr.form, form_eq, bind_tc_ok]
      step with place_model hh hi as ⟨p, hp⟩
      by_cases z : p.val = 0
      · have : p = 0#usize := by scalar_tac
        rw [if_pos (hp ▸ z)]; simp [this]; rfl
      · have : p ≠ 0#usize := fun e => z (by rw [e]; rfl)
        rw [if_neg (fun e => z (hp ▸ e))]; simp [this]; rfl
    · simp only [hb, hm, decide_false, Bool.false_eq_true, if_false, spec_ok, false_and]; rfl
  · rw [hr']
    dsimp only [G, Open.setting]
    by_cases hm : j ∈ S \ C
    · by_cases e : rank (S \ C) j = 0
      · have h' : (S \ C).min = some j := (key hm).1 e
        rw [if_pos ⟨hm, e⟩, if_pos h']; rfl
      · have h' : ¬ (S \ C).min = some j := fun h => e ((key hm).2 h)
        rw [if_neg (fun h => e h.2), if_neg h']; rfl
    · have h' : ¬ (S \ C).min = some j := fun h => hm (Finset.mem_of_min h)
      rw [if_neg (fun h => hm h.1), if_neg h']; rfl
end

/-! ## Row::find for the open form -/
open Rime.Tie (lastAt lines' ints_get find_spec lines_get lastAt_some ucast hcast64)
/-- The place m of a line of OPEN_65, if its first column is not zero. -/
def placeAt (x : List ℤ) (m : ℕ) : Option Place :=
  if x[8 + 6 * m]! = 0 then none else some ⟨(x[8 + 6 * m]!).toNat, (x[9 + 6 * m]!).toNat, (x[10 + 6 * m]!).toNat,
    (x[11 + 6 * m]!).toNat, (x[12 + 6 * m]!).toNat, 2 ^ 48 * (x[13 + 6 * m]!).toNat⟩
def placesOf (x : List ℤ) : List Place := (List.range 4).filterMap (placeAt x)
def placeCols (P : Place) : List ℕ := [P.V, P.lnMZ, P.nom, P.nb, P.Qb, P.Phi]
theorem placeCols_inj : ∀ {l l' : List Place}, l.map placeCols = l'.map placeCols → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ⟨a, b, c, d, e, f⟩ :: l, ⟨a', b', c', d', e', f'⟩ :: l', h => by
    simp only [List.map_cons, List.cons.injEq, placeCols, and_true] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩ := h
    rw [placeCols_inj h]
/-- The first eight columns of a line. -/
def openColumns (ℓ : Line) : List ℤ := [ℓ.t, ℓ.n, (match ℓ.dist with | .gauss a _ => a | .uniform => 0 : ℕ),
  (match ℓ.dist with | .gauss _ b => b | .uniform => 0 : ℕ), ℓ.K, ℓ.hidden, ℓ.tilt, ℓ.off]
theorem open_lines : ∀ ℓ ∈ lines, ∃ a < params.OPEN_65.val.length, lastAt (lines' params.OPEN_65.val) ℓ.t ℓ.n = some a ∧
    ((lines' params.OPEN_65.val)[a]!).take 8 = openColumns ℓ ∧
    (placesOf ((lines' params.OPEN_65.val)[a]!)).map placeCols = ℓ.places.map placeCols ∧
    (∀ k : ℕ, k < 32 → (0 ≤ ((lines' params.OPEN_65.val)[a]!)[k]! ∧ ((lines' params.OPEN_65.val)[a]!)[k]! < 2 ^ 40) ∨ k = 7) ∧
    ((lines' params.OPEN_65.val)[a]!).length = 32 := by
  unfold params.OPEN_65 lines; decide +kernel

/-- What basic gives of a line of OPEN_65: all fields but the places and d, which open sets. -/
structure Based (r : params.Row) (ℓ : Line) : Prop where
  (suite : r.suite = .Open65) (bound : r.bound = false) (wanted : r.wanted = false) (level : Is65 r.level)
  (t : r.t.val = ℓ.t) (n : r.n.val = ℓ.n) (piece : nats r.piece.val = match ℓ.dist with | .gauss a b => [a, b] | .uniform => [0, 0])
  (attempts : r.attempts.val = ℓ.K) (hidden : r.hidden.val = ℓ.hidden) (tilt : r.tilt.val = ℓ.tilt) (off : r.off.val = ℓ.off)
  (filter : r.filter.val = 2048) (estimate : ints r.estimate.val = [0, 0, 0, 0, 0, 0, 0]) (bases : r.bases.val = [])
theorem line_dist : ∀ ℓ ∈ lines, (match ℓ.dist with | .gauss a _ => a | .uniform => 0 : ℕ) < 2 ^ 20 ∧
    (match ℓ.dist with | .gauss _ b => b | .uniform => 0 : ℕ) < 2 ^ 20 ∧ ℓ.tilt < 2 ^ 16 := by
  unfold lines; decide +kernel
theorem basic_open (hℓ : ℓ ∈ lines) (x : Slice I64)
    (hx : ints x.val = [(ℓ.t : ℤ), ℓ.n, (match ℓ.dist with | .gauss a _ => a | .uniform => 0 : ℕ),
      (match ℓ.dist with | .gauss _ b => b | .uniform => 0 : ℕ), ℓ.K, 0, ℓ.hidden, 0, 0, ℓ.tilt, ℓ.off, 0]) :
    params.basic .Open65 x ⦃ r => Based r ℓ ⦄ := by
  have hl : x.val.length = 12 := by have := congrArg List.length hx; simpa [ints] using this
  have g (k : Usize) (hk : k.val < 12) (v : ℤ) (hv : (ints x.val)[k.val]! = v) : x.index_usize k ⦃ y => y.val = v ⦄ :=
    spec_mono (slice_index x k (by omega)) fun y hy => by rw [hy, ← ints_get, hv]
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := line_facts ℓ hℓ
  have hdist := line_dist ℓ hℓ
  unfold params.basic
  simp only [show params.Suite.set .Open65 = ok 65#u8 from rfl, bind_tc_ok, if_true, lift]
  refine spec_bind (g 0#usize (by decide) _ (by rw [hx])) fun t ht => spec_bind (g 1#usize (by decide) _ (by rw [hx])) fun n hn =>
    spec_bind (g 5#usize (by decide) _ (by rw [hx])) fun v hv => spec_bind (g 7#usize (by decide) _ (by rw [hx])) fun m hm =>
    spec_bind (g 8#usize (by decide) _ (by rw [hx])) fun o ho => spec_bind (g 11#usize (by decide) _ (by rw [hx])) fun b hb =>
    spec_bind (g 2#usize (by decide) _ (by rw [hx])) fun p hp => spec_bind (g 3#usize (by decide) _ (by rw [hx])) fun p' hp' =>
    spec_bind (g 4#usize (by decide) _ (by rw [hx])) fun k hk => spec_bind (g 6#usize (by decide) _ (by rw [hx])) fun h hh =>
    spec_bind (g 9#usize (by decide) _ (by rw [hx])) fun l hl => spec_bind (g 10#usize (by decide) _ (by rw [hx])) fun f hf => ?_
  clear hx g
  have et := ucast (ty := .U16) t (k := ℓ.t) ht (by omega) (by simp)
  have en := ucast (ty := .U16) n (k := ℓ.n) hn (by omega) (by simp)
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨c, hc⟩
  have ec : (UScalar.cast .U64 c).val = min ℓ.t (ℓ.n - ℓ.t + 1) := by clear * - hc ha' ha et en b1 b2 b3; scalar_tac
  have el : params.lcm (UScalar.cast .U64 c) ⦃ d => True ⦄ := by
    generalize UScalar.cast .U64 c = w at ec
    have : w = 1#u64 ∨ w = 2#u64 ∨ w = 3#u64 := by
      rcases (by omega : w.val = 1 ∨ w.val = 2 ∨ w.val = 3) with h | h | h
      exacts [.inl (UScalar.eq_of_val_eq h), .inr (.inl (UScalar.eq_of_val_eq h)), .inr (.inr (UScalar.eq_of_val_eq h))]
    rcases this with rfl | rfl | rfl <;> exact (spec_ok _).2 trivial
  refine spec_bind el fun d _ => (spec_ok _).2 ?_
  refine ⟨rfl, rfl, rfl, by unfold params.ML_DSA_65; constructor <;> rfl, et, en, ?_, ucast k hk (by omega) (by simp),
    ucast h hh (.inr (.inl rfl)) (by simp), hl, hf, by unfold params.ML_DSA_65; rfl, rfl, rfl⟩
  have e1 := ucast (ty := .U64) p hp (.inr (.inl rfl)) (by simp)
  have e2 := ucast (ty := .U64) p' hp' (.inr (.inl rfl)) (by simp)
  show [(IScalar.hcast .U64 p).val, (IScalar.hcast .U64 p').val] = _
  rw [e1, e2]; cases ℓ.dist <;> rfl
theorem open_loop_spec (x : Array I64 32#usize) (h : ∀ k : ℕ, k < 32 → (0 ≤ (ints x.val)[k]! ∧ (ints x.val)[k]! < 2 ^ 40) ∨ k = 7)
    (h' : ∀ m < 4, (ints x.val)[11 + 6 * m]! < 2 ^ 16 ∧ (ints x.val)[13 + 6 * m]! < 2 ^ 16) :
    params.open_loop ⟨0#usize, 4#usize⟩ x (alloc.vec.Vec.new _) ⦃ v => List.Forall₂ HoldsPlace v.val (placesOf (ints x.val)) ⦄ := by
  have := usize_big
  unfold params.open_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec params.Place) => v.val.length ≤ j ∧
    List.Forall₂ HoldsPlace v.val ((List.range j).filterMap (placeAt (ints x.val)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e' ⟨hv, hf⟩
    have hi : i.val < 4 := hi
    have lx : x.val.length = 32 := x.property
    unfold nextOf at e'
    unfold params.open_loop.body
    simp only [e', bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨a', ha'⟩
    step as ⟨c, hc⟩
    step as ⟨p, hp, lp⟩
    have g (k : Usize) (hk : k.val < 6) : p.index_usize k ⦃ y => y.val = (ints x.val)[8 + k.val + 6 * i.val]! ⦄ :=
      spec_mono (slice_index p k (by scalar_tac)) fun y hy => by
        rw [hy, ints_get, hp, hb, hc, ha, ha', List.slice, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        rw [to_slice_val, show 8 + 6 * i.val + k.val = 8 + k.val + 6 * i.val by omega]
    have u (k : ℕ) (hk : k < 6) (y : I64) (hy : y.val = (ints x.val)[8 + k + 6 * i.val]!) :
        y.val = (((ints x.val)[8 + k + 6 * i.val]!).toNat : ℕ) := by
      have := h (8 + k + 6 * i.val) (by omega); omega
    rw [List.range_succ, List.filterMap_append]
    refine spec_bind (g 0#usize (by decide)) fun z hz => ?_
    have hz : z.val = (ints x.val)[8 + 6 * i.val]! := hz
    split
    · rename_i nz
      have nz : (ints x.val)[8 + 6 * i.val]! ≠ 0 := fun e => by simp [UScalar.eq_equiv, IScalar.eq_equiv, hz, e] at nz
      refine spec_bind (g 0#usize (by decide)) fun y0 h0 => spec_bind (g 1#usize (by decide)) fun y1 h1 =>
        spec_bind (g 2#usize (by decide)) fun y2 h2 => spec_bind (g 4#usize (by decide)) fun y4 h4 =>
        spec_bind (g 3#usize (by decide)) fun y3 h3 => spec_bind (g 5#usize (by decide)) fun y5 h5 => ?_
      have e5 := ucast (ty := .U64) y5 (u 5 (by decide) _ h5) (.inr (.inl rfl)) (by simp)
      have b5 := (h' i.val hi).2
      have b3 := (h' i.val hi).1
      step as ⟨w, hw⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv']; omega, ?_⟩
      rw [hv', List.filterMap_cons, placeAt, if_neg nz]
      refine List.rel_append hf (.cons ⟨ucast y0 (u 0 (by decide) _ h0) (.inr (.inl rfl)) (by simp),
        ucast y1 (u 1 (by decide) _ h1) (.inr (.inl rfl)) (by simp), ucast y2 (u 2 (by decide) _ h2) (.inr (.inl rfl)) (by simp),
        ucast y3 (u 3 (by decide) _ h3) (.inl (by show ((ints x.val)[11 + 6 * i.val]!).toNat < _; omega)) (by simp),
        ucast y4 (u 4 (by decide) _ h4) (.inr (.inl rfl)) (by simp), ?_⟩ .nil)
      show w.val = 2 ^ 48 * ((ints x.val)[13 + 6 * i.val]!).toNat
      have e5 : (IScalar.hcast .U64 y5).val = ((ints x.val)[13 + 6 * i.val]!).toNat := e5
      have b5 : ((ints x.val)[13 + 6 * i.val]!).toNat < 2 ^ 16 := by omega
      rw [hw, e5, Nat.shiftLeft_eq]
      generalize ((ints x.val)[13 + 6 * i.val]!).toNat = q at b5
      rw [Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega), Nat.mul_comm]
    · rename_i nz
      have nz : (ints x.val)[8 + 6 * i.val]! = 0 := by rw [← hz]; simpa [IScalar.eq_equiv] using nz
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [List.filterMap_cons, placeAt, if_pos nz]; simpa using hf
  · intro it it' v e' ⟨_, hf⟩
    unfold nextOf at e'
    unfold params.open_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hf⟩
theorem open_places : ∀ a < params.OPEN_65.val.length, ∀ m < 4, ((lines' params.OPEN_65.val)[a]!)[11 + 6 * m]! < 2 ^ 16 ∧
    ((lines' params.OPEN_65.val)[a]!)[13 + 6 * m]! < 2 ^ 16 := by
  unfold params.OPEN_65; decide +kernel
theorem open_known : ∀ a < params.OPEN_65.val.length, ∃ ℓ ∈ lines, ((lines' params.OPEN_65.val)[a]!)[0]! = ℓ.t ∧
    ((lines' params.OPEN_65.val)[a]!)[1]! = ℓ.n := by
  unfold params.OPEN_65 lines; decide +kernel
theorem find_row (hℓ : ℓ ∈ lines) (t n : U16) (ht : t.val = ℓ.t) (hn : n.val = ℓ.n) :
    params.Row.find .Open65 t n ⦃ r => ∃ row, r = some row ∧ IsLine row ℓ ⦄ := by
  obtain ⟨a, ha, h1, h2, h3, h4, -⟩ := open_lines ℓ hℓ
  have h5 := open_places a ha
  unfold params.Row.find
  simp only [lift, bind_tc_ok]
  refine spec_bind (find_spec (W := 32#usize) (by decide) _ t n) fun o ho => ?_
  rw [ht, hn, to_slice_val, h1] at ho
  obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (array_index _ w (by simpa using ha)) fun x hx => ?_
  rw [lines_get _ ha, ← hx] at h2 h3 h4 h5
  have g (k : Usize) (hk : k.val < 8) : x.index_usize k ⦃ y => y.val = (openColumns ℓ)[k.val]! ⦄ :=
    spec_mono (array_index x k (by simp; omega)) fun y hy => by
      rw [hy, ← ints_get, ← h2, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  unfold params.open
  simp only [LawfulMonad.bind_assoc, lift, bind_tc_ok]
  refine spec_bind (g 0#usize (by decide)) fun _ e0 => spec_bind (g 1#usize (by decide)) fun _ e1 =>
    spec_bind (g 2#usize (by decide)) fun _ e2 => spec_bind (g 3#usize (by decide)) fun _ e3 =>
    spec_bind (g 4#usize (by decide)) fun _ e4 => spec_bind (g 5#usize (by decide)) fun _ e5 =>
    spec_bind (g 6#usize (by decide)) fun _ e6 => spec_bind (g 7#usize (by decide)) fun _ e7 =>
    spec_bind (basic_open hℓ _ ?_) fun r hr => spec_bind (open_loop_spec x h4 h5) fun v hv => (spec_ok _).2 ⟨_, rfl,
      hℓ, hr.suite, hr.bound, hr.wanted, hr.level, hr.t, hr.n, hr.piece, hr.attempts, hr.hidden, hr.tilt, hr.off,
      placeCols_inj h3 ▸ hv, hr.bases, hr.filter, rfl, hr.estimate⟩
  rw [to_slice_val]
  show [_, _, _, _, _, _, _, _, _, _, _, _] = _
  dsimp only
  rw [e0, e1, e2, e3, e4, e5, e6, e7]; rfl
/-- A size at which suite 9 has a line is the size of a line of the model. -/
theorem find_sizes (t n : U16) : (∃ ℓ ∈ lines, t.val = ℓ.t ∧ n.val = ℓ.n) ∨ params.Row.find .Open65 t n ⦃ r => r = none ⦄ := by
  cases ho : lastAt (lines' params.OPEN_65.val) t.val n.val with
  | some w =>
    obtain ⟨h1, h2, h3⟩ := lastAt_some ho
    obtain ⟨ℓ, hℓ, a1, a2⟩ := open_known w (by simpa [lines'] using h1)
    exact .inl ⟨ℓ, hℓ, by omega, by omega⟩
  | none =>
    refine .inr ?_
    unfold params.Row.find
    simp only [lift, bind_tc_ok]
    refine spec_bind (find_spec (W := 32#usize) (by decide) _ t n) fun o h => ?_
    rw [to_slice_val, ho, Option.map_eq_none_iff] at h
    simp [h]
end Rime.Tie.OpenTie
