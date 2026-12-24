import Refine.Ogive.Proof.Bytes.Bits
/-! # Sums modulo m, and the sizes of halves -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}

theorem fold_spec (y m : U32) (h : y.val < 2 * m.val) (hm : m.val ≤ 2 ^ 30) : halves.fold y m ⦃ r => r.val = y.val % m.val ⦄ := by
  unfold halves.fold
  simp only [lift, bind_tc_ok]
  generalize hd : core.num.U32.wrapping_sub y m = d
  have hd' : d.val = (y.val + (2 ^ 32 - m.val)) % 2 ^ 32 := by rw [← hd, core.num.U32.wrapping_sub_val_eq, size_eq]; rfl
  step as ⟨i, hi⟩
  have hi' : i.val = if y.val < m.val then 1 else 0 := by rw [hi, Nat.shiftRight_eq_div_pow]; split <;> omega
  have e : (m &&& core.num.U32.wrapping_sub 0#u32 i).val = if y.val < m.val then m.val else 0 :=
    (mask_of_neg (z := 0#u32) rfl hi').and_right m
  rw [core.num.U32.wrapping_add_val_eq, size_eq, e]
  show (d.val + _) % 2 ^ 32 = _
  split
  · rw [Nat.mod_eq_of_lt (a := y.val) ‹_›]; omega
  · rw [Nat.mod_eq_sub_mod (a := y.val) (by omega), Nat.mod_eq_of_lt (a := y.val - m.val) (by omega)]; omega
theorem add_spec (a b m : U32) (h : a.val + b.val < 2 * m.val) (hm : m.val ≤ 2 ^ 30) :
    halves.add a b m ⦃ r => r.val = (a.val + b.val) % m.val ⦄ := by
  unfold halves.add
  simp only [lift, bind_tc_ok]
  have e : (core.num.U32.wrapping_add a b).val = a.val + b.val := by
    rw [core.num.U32.wrapping_add_val_eq, size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  exact e ▸ fold_spec _ m (by omega) hm
theorem sub_spec (a b m : U32) (ha : a.val < m.val) (hb : b.val < m.val) (hm : m.val ≤ 2 ^ 30) :
    halves.sub a b m ⦃ r => r.val = subMod a.val b.val m.val ⦄ := by
  unfold halves.sub
  simp only [lift, bind_tc_ok]
  have e : (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a m) b).val = a.val + m.val - b.val := by
    rw [core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_add_val_eq, size_eq]
    show ((a.val + m.val) % 2 ^ 32 + (2 ^ 32 - b.val)) % 2 ^ 32 = _
    omega
  unfold subMod
  exact e ▸ fold_spec _ m (by omega) hm
theorem sources_spec (f : params.Form) :
    halves.sources f ⦃ r => r.val.map (nats ·.val) = [[0, 2], [1, if form f = .three then 2 else 3]] ⦄ := by
  unfold halves.sources
  rw [form_eq, bind_tc_ok]
  cases f <;> simp [form, nats]

/-! ## Lists that a loop fills -/
/-- l has n words, and the first k hold the values of f. -/
def Filled {ty : UScalarTy} (l : List (UScalar ty)) (n k : ℕ) (f : ℕ → ℕ) : Prop := l.length = n ∧ ∀ j < k, (l[j]!).val = f j
omit X in
theorem Filled.set {ty : UScalarTy} {l : List (UScalar ty)} {n k : ℕ} {f : ℕ → ℕ} (h : Filled l n k f) (hk : k < n) {v : UScalar ty}
    (hv : v.val = f k) : Filled (l.set k v) n (k + 1) f := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  have := h.1
  by_cases c : j = k
  · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show j < l.length by omega)] using hv
  · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using h.2 j (by omega)
omit X in
theorem Filled.nats {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : Filled l n n f) : nats l = upTo n f := by
  have := h.1
  refine List.ext_getElem (by simp [h.1]) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h1
  have := h.2 j (by omega)
  rw [getElem!_pos l j hj] at this
  simpa [Rust.nats, upTo] using this
omit X in
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  simp only [Rust.nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]?
  · cases ty <;> simp
  · rfl
omit X in
theorem nats_mem {ty : UScalarTy} {l : List (UScalar ty)} {j : ℕ} (h : j < l.length) : (l[j]!).val ∈ nats l := by
  rw [getElem!_pos l j h]; exact List.mem_map_of_mem (List.getElem_mem h)
omit X in
theorem mem_upTo {α : Type} {n : ℕ} {f : ℕ → α} {y : α} : y ∈ upTo n f ↔ ∃ j < n, f j = y := by simp [upTo]

/-! ## Rows -/
omit X in
theorem Row.grids (h : ρ ∈ rows) : ρ.L = 0 ∨ ρ.L = 32 ∨ ρ.L = 22 ∨ ρ.L = 24 :=
  (by decide : ∀ ρ ∈ rows, ρ.L = 0 ∨ ρ.L = 32 ∨ ρ.L = 22 ∨ ρ.L = 24) ρ h
omit X in
theorem Row.odd (h : ρ ∈ rows) (he : ¬ ρ.Even) : ρ.L = 22 ∨ ρ.L = 24 := by
  have := Row.grids h; unfold Row.Even at he; omega
omit X in
theorem Row.sizes_22 (h : ρ.L = 22) : ρ.full = 13 ∧ ρ.groups = 60 ∧ ρ.span 13 = 58 ∧ ρ.span 1 = 5 ∧ ρ.digitBits = 3427 ∧ ρ.h = 813 ∧ ρ.m = 352 := by
  have a : ρ.span 13 = 58 := by rw [Row.span, h]; decide
  have b : ρ.span 1 = 5 := by rw [Row.span, h]; decide
  have c : ρ.full = 13 := by simp [Row.full, h]
  have d : ρ.digitBits = 3427 := by simp [Row.digitBits, a, b, c]
  simp [Row.groups, Row.h, Row.Even, Row.m, *]
omit X in
theorem Row.sizes_24 (h : ρ.L = 24) : ρ.full = 5 ∧ ρ.groups = 154 ∧ ρ.span 5 = 23 ∧ ρ.span 3 = 14 ∧ ρ.digitBits = 3533 ∧ ρ.h = 826 ∧ ρ.m = 384 := by
  have a : ρ.span 5 = 23 := by rw [Row.span, h]; decide
  have b : ρ.span 3 = 14 := by rw [Row.span, h]; decide
  have c : ρ.full = 5 := by simp [Row.full, h]
  have d : ρ.digitBits = 3533 := by simp [Row.digitBits, a, b, c]
  simp [Row.groups, Row.h, Row.Even, Row.m, *]
omit X in
theorem Row.even_sizes (he : ρ.Even) : ρ.h = 96 * ρ.w ∧ ρ.m = 2 ^ ρ.w ∧ 9 ≤ ρ.w ∧ ρ.w ≤ 10 := by
  rcases id he with h | h <;> simp [Row.h, he, Row.m, Row.w, h]
omit X in
theorem Row.h_bounds (h : ρ ∈ rows) : 813 ≤ ρ.h ∧ ρ.h ≤ 960 ∧ 352 ≤ ρ.m ∧ ρ.m ≤ 1024 := by
  rcases Row.grids h with e | e | e | e
  · simp [Row.h, Row.Even, Row.m, Row.w, e]
  · simp [Row.h, Row.Even, Row.m, Row.w, e]
  · have := Row.sizes_22 e; omega
  · have := Row.sizes_24 e; omega
omit X in
theorem IsRow.grid_val (hr : IsRow x ρ) : x.grid.val = ρ.L := (congrArg Row.L hr.2.2.2).symm
theorem half_w : params.HALF_W = ok 768#usize := by
  unfold params.HALF_W params.K2
  obtain ⟨r, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 128#usize) (y := 6#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem half_z : params.HALF_Z = ok 640#usize := by
  unfold params.HALF_Z params.L1
  obtain ⟨r, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 128#usize) (y := 5#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem half_modulus (hr : IsRow x ρ) : params.Row.modulus x ⦃ r => r.val = ρ.m ⦄ := by
  have g := hr.grid_val
  have := Row.grids hr.1
  unfold params.Row.modulus Row.m
  split
  · rename_i e; rw [if_pos (by rw [← g, e]; rfl)]; simp
  · rename_i e
    rw [if_neg (fun k => e (by scalar_tac))]
    step as ⟨r, hr⟩ <;> scalar_tac
theorem even_spec (hr : IsRow x ρ) : halves.even x = ok (decide ρ.Even) := by
  obtain ⟨m, e, h⟩ := spec_imp_exists (half_modulus hr)
  unfold halves.even core.num.U32.is_power_of_two
  rw [e, bind_tc_ok, h]
  rcases Row.grids hr.1 with k | k | k | k <;> simp [Row.m, Row.Even, k]
theorem half_width_spec (hr : IsRow x ρ) (he : ρ.Even) : halves.width x ⦃ r => r.val = ρ.w ⦄ := by
  obtain ⟨m, e, h⟩ := spec_imp_exists (half_modulus hr)
  unfold halves.width core.num.U32.trailing_zeros
  rw [e, bind_tc_ok, bind_tc_ok, h, spec_ok, UScalar.cast_val_eq]
  have small (k : ℕ) (hk : k ≤ 10) : (⟨BitVec.ofNat 32 k⟩ : U32).val % 2 ^ UScalarTy.Usize.numBits = k := by
    rw [u32_mk_val k (by omega)]
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega
  rcases he with k | k
  · rw [show ρ.m = 1024 by simp [Row.m, k], show ρ.w = 10 by simp [Row.w, k]]; exact small 10 (by omega)
  · rw [show ρ.m = 512 by simp [Row.m, k], show ρ.w = 9 by simp [Row.w, k]]; exact small 9 (by omega)

/-! ## Digits -/
theorem digit_group_spec (hr : IsRow x ρ) : digits.group x.grid ⦃ r => r.val = ρ.full ⦄ := by
  have g := hr.grid_val
  unfold digits.group Row.full
  split
  · rename_i e; rw [if_pos (by rw [← g, e]; rfl)]; simp
  · rename_i e; rw [if_neg (fun k => e (by scalar_tac))]; simp
theorem zeros_size (y : U64) : 64 - (core.num.U64.leading_zeros y).val = y.val.size ∧ (core.num.U64.leading_zeros y).val ≤ 64 := by
  have hs : Nat.size y.val ≤ 64 := Nat.size_le.2 y.bv.isLt
  have : (core.num.U64.leading_zeros y).val = 64 - Nat.size y.val := by
    show (BitVec.ofNat 32 (BitVec.leadingZeros y.bv)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
    split
    · next h => rw [show y.val = 0 from congrArg BitVec.toNat h]; rfl
    · next h =>
      have h0 : y.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      have e : Nat.size y.val = Nat.log 2 y.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
        (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
      show (64 - Nat.log 2 y.val - 1) % 2 ^ 32 = _
      omega
  omega
theorem digit_width_spec (hr : IsRow x ρ) (he : ¬ ρ.Even) (n : Usize) (hn : n.val ≤ ρ.full) :
    digits.width x.grid n ⦃ r => r.val = ρ.span n.val ⦄ := by
  have g := hr.grid_val
  have top : ρ.L ^ ρ.full < 2 ^ 64 ∧ 0 < ρ.L := by
    rcases Row.odd hr.1 he with k | k <;> simp [Row.full, k]
  unfold digits.width digits.width_loop
  refine spec_bind (index_loop _ (fun i (p : U64) => p.val = ρ.L ^ i) (fun p : U64 => p.val = ρ.L ^ n.val) _ _ _ (by simp) (by simp) ?_ ?_) fun p hp => ?_
  · intro i it it' p hi e hp
    have : ρ.L ^ (i.val + 1) ≤ ρ.L ^ ρ.full := Nat.pow_le_pow_right top.2 (by omega)
    simp only [digits.width_loop.body, e, bind_tc_ok, lift]
    have c : (core.convert.num.FromU64U32.from x.grid).val = ρ.L := by simp [g]
    refine spec_bind (U64.mul_spec (by rw [hp, c, ← pow_succ]; scalar_tac)) fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [hr, hp, c, pow_succ]⟩
  · intro it it' p e hp
    simp only [digits.width_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩
  have := Nat.pow_pos (n := n.val) top.2
  step as ⟨i, hi, _⟩
  simp only [lift, bind_tc_ok]
  obtain ⟨z1, z2⟩ := zeros_size i
  have c : (UScalar.cast .Usize (core.num.U64.leading_zeros i)).val = (core.num.U64.leading_zeros i).val := by
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega
  step as ⟨r, hr, _⟩
  rw [hr, c, z1, hi, hp, Row.span]
theorem digit_bits_spec (hr : IsRow x ρ) (he : ¬ ρ.Even) : digits.digit_bits x.grid ⦃ r => r.val = ρ.digitBits ⦄ := by
  have := usize_big
  have s : 0 < ρ.full ∧ 768 / ρ.full * ρ.span ρ.full ≤ 4000 ∧ ρ.span (768 % ρ.full) ≤ 64 := by
    rcases Row.odd hr.1 he with k | k
    · obtain ⟨a, -, b, c, -⟩ := Row.sizes_22 k; simp [a, b, c]
    · obtain ⟨a, -, b, c, -⟩ := Row.sizes_24 k; simp [a, b, c]
  unfold digits.digit_bits
  refine spec_bind (digit_group_spec hr) fun g hg => ?_
  rw [half_w, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (digit_width_spec hr he g hg.le) fun a ha => ?_
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  refine spec_bind (digit_width_spec hr he k (by rw [hk, hg]; exact (Nat.mod_lt _ s.1).le)) fun b hb => ?_
  step as ⟨r, hr⟩
  rw [hr, hj, hi, ha, hb, hk, hg, Row.digitBits]
theorem high_eq : digits.HIGH = ok 384#usize := by
  unfold digits.HIGH
  rw [half_w, bind_tc_ok]
  obtain ⟨r, e, h⟩ := spec_imp_exists (Usize.div_spec (x := 768#usize) (y := 2#usize) (by simp))
  rw [e]; congr 1; scalar_tac
theorem digit_len_spec (hr : IsRow x ρ) (he : ¬ ρ.Even) : digits.len x.grid ⦃ r => r.val = ρ.h ⦄ := by
  have := usize_big
  have b := (Row.h_bounds hr.1).2.1
  rw [Row.h, if_neg he] at b ⊢
  unfold digits.len
  refine spec_bind (digit_bits_spec hr he) fun n hn => ?_
  step as ⟨i, hi⟩
  rw [high_eq, bind_tc_ok]
  step as ⟨r, hr⟩
  omega
theorem half_len_spec (hr : IsRow x ρ) : halves.half_len x ⦃ r => r.val = ρ.h ⦄ := by
  have := usize_big
  unfold halves.half_len
  rw [even_spec hr, bind_tc_ok]
  split
  · rename_i he
    have he : ρ.Even := of_decide_eq_true he
    obtain ⟨a, -, b, c⟩ := Row.even_sizes he
    refine spec_bind (half_width_spec hr he) fun w hw => ?_
    rw [half_w, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    omega
  · rename_i he
    exact digit_len_spec hr (by simpa using he)
end Refine.Ogive
