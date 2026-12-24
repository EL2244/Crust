import Refine.Ogive.Proof.Bytes.Std
/-! # Constants, forms and rows -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
variable [X : ogive.Ext]

@[simp] theorem consts : params.K2.val = 6 ∧ params.L1.val = 5 ∧ params.SEED.val = 48 ∧ params.CELL.val = 523776 ∧
    params.BLOCK.val = 64 ∧ params.P.val = 1048573 ∧ params.PLACES.val = 64 ∧ params.SLOTS.val = 8 ∧ params.POOL.val = 4096 ∧
    ext.IDENTITY.val = 2592 ∧ ext.SIGNATURE.val = 4627 ∧ ext.KEM.val = 1568 := by
  unfold params.K2 params.L1 params.SEED params.CELL params.BLOCK params.P params.PLACES params.SLOTS params.POOL ext.IDENTITY
    ext.SIGNATURE ext.KEM
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[step] theorem half_w_spec : params.HALF_W ⦃ r => r.val = 768 ⦄ := by
  have := usize_big; have := consts.1
  unfold params.HALF_W; step as ⟨x, e⟩
  omega
@[step] theorem half_z_spec : params.HALF_Z ⦃ r => r.val = 640 ⦄ := by
  have := usize_big; have := consts.2.1
  unfold params.HALF_Z; step as ⟨x, e⟩
  omega
@[step] theorem part_len_spec : params.PART ⦃ r => r.val = 1600 ⦄ := by
  unfold params.PART; step*

/-! ## Forms -/
theorem is_three {a : params.Form} : form a = .three ↔ a = .Three := by cases a <;> simp [form]
theorem is_slots {a : params.Form} : form a = .slots ↔ a = .Slots := by cases a <;> simp [form]

/-! ## Rows -/
/-- The ranges of the numbers of a row. -/
structure Row.Tame (ρ : Row) : Prop where
  (V : 123000000 ≤ ρ.V ∧ ρ.V ≤ 222800000) (hid : ρ.hid < 2 ^ 15) (L : ρ.L = 0 ∨ ρ.L = 22 ∨ ρ.L = 24 ∨ ρ.L = 32)
  (three : ρ.n ≠ 0 → 3 ≤ ρ.n ∧ ρ.n ≤ 5 ∧ (ρ.g = 3 ∧ ρ.bits = 6 ∨ ρ.g = 3 ∧ ρ.bits = 6 ∨ ρ.g = 4 ∧ ρ.bits = 7) ∧ ρ.a = 2 ∧
    558 ≤ ρ.bnd ∧ ρ.bnd ≤ 877 ∧ ρ.level ≤ 1450 ∧ ρ.V ≤ 133300000 ∧ (ρ.L = 0 ∨ ρ.L = 32))
  (pairs : ρ.n = 0 → ρ.g = 0 ∧ ρ.bits = 0 ∧ ρ.a = 0 ∧ ρ.bnd = 0 ∧ ρ.level = 0 ∧ ρ.L ≠ 32)
  (lnMZ : ρ.lnMZ < 2 ^ 40) (number : 1 ≤ ρ.number ∧ ρ.number ≤ 16)
omit X in
theorem tame {ρ : Row} (h : ρ ∈ rows) : ρ.Tame := by
  have : ∀ ρ ∈ rows, (123000000 ≤ ρ.V ∧ ρ.V ≤ 222800000) ∧ ρ.hid < 2 ^ 15 ∧ (ρ.L = 0 ∨ ρ.L = 22 ∨ ρ.L = 24 ∨ ρ.L = 32) ∧
      (ρ.n ≠ 0 → 3 ≤ ρ.n ∧ ρ.n ≤ 5 ∧ (ρ.g = 3 ∧ ρ.bits = 6 ∨ ρ.g = 3 ∧ ρ.bits = 6 ∨ ρ.g = 4 ∧ ρ.bits = 7) ∧ ρ.a = 2 ∧
        558 ≤ ρ.bnd ∧ ρ.bnd ≤ 877 ∧ ρ.level ≤ 1450 ∧ ρ.V ≤ 133300000 ∧ (ρ.L = 0 ∨ ρ.L = 32)) ∧
      (ρ.n = 0 → ρ.g = 0 ∧ ρ.bits = 0 ∧ ρ.a = 0 ∧ ρ.bnd = 0 ∧ ρ.level = 0 ∧ ρ.L ≠ 32) ∧ ρ.lnMZ < 2 ^ 40 ∧
      1 ≤ ρ.number ∧ ρ.number ≤ 16 := by decide +kernel
  obtain ⟨a, b, c, d, e, f, g⟩ := this ρ h
  exact ⟨a, b, c, d, e, f, g⟩
/-- The fields of a row of the code. -/
theorem IsRow.fields {x : params.Row} {ρ : Row} (h : IsRow x ρ) : x.number.val = ρ.number ∧ x.n.val = ρ.n ∧
    (x.piece.val[0]!).val = ρ.vp1 ∧ (x.piece.val[1]!).val = ρ.vp2 ∧ x.v.val = ρ.V ∧ x.hid.val = ρ.hid ∧ x.grid.val = ρ.L ∧
    x.g.val = ρ.g ∧ x.bits.val = ρ.bits ∧ x.a.val = ρ.a ∧ x.bnd.val = ρ.bnd ∧ x.level.val = ρ.level ∧ x.ln_mz.val = ρ.lnMZ ∧
    x.nom.val = ρ.nom ∧ x.tilt.val = ρ.tilt ∧ x.off.val = ρ.off ∧ x.nb.val = ρ.nb := by
  obtain ⟨-, -, t, e⟩ := h
  rw [e] at t ⊢
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, t, rfl, rfl⟩
theorem IsRow.tame {x : params.Row} {ρ : Row} (h : IsRow x ρ) : ρ.Tame := Ogive.tame h.1
omit X in
theorem Row.m_cases {ρ : Row} (h : ρ ∈ rows) : ρ.m = 1024 ∨ ρ.m = 512 ∨ ρ.m = 352 ∨ ρ.m = 384 := by
  unfold Row.m; rcases (tame h).L with e | e | e | e <;> simp [e]
variable {x : params.Row} {ρ : Row}
@[step] theorem modulus_spec (h : IsRow x ρ) : params.Row.modulus x ⦃ r => r.val = ρ.m ⦄ := by
  have e := h.fields.2.2.2.2.2.2.1
  have := h.tame.L
  unfold params.Row.modulus Row.m
  split
  · rename_i k; rw [if_pos (by rw [← e, k]; rfl)]; simp
  · rename_i k
    rw [if_neg (by rw [← e]; scalar_tac)]
    have : x.grid.val ≤ 32 := by omega
    step as ⟨r, hr⟩
    omega
@[step] theorem row_three_spec (h : IsRow x ρ) : params.Row.three x ⦃ b => (b = true ↔ ρ.n ≠ 0) ⦄ := by
  unfold params.Row.three
  rw [← h.fields.2.1]; simp only [spec_ok, bne_iff_ne]; scalar_tac
@[step] theorem on_grid_spec (h : IsRow x ρ) : params.Row.on_grid x ⦃ b => (b = true ↔ ρ.L ≠ 0) ⦄ := by
  unfold params.Row.on_grid
  rw [← h.fields.2.2.2.2.2.2.1]; simp only [spec_ok, bne_iff_ne]; scalar_tac
omit X in
theorem Row.G_le {ρ : Row} (h : ρ ∈ rows) : 1 ≤ ρ.G ∧ ρ.G ≤ 128 ∧ ρ.bits ≤ 7 ∧ ρ.lo ≤ 32 := by
  revert ρ; decide +kernel
@[step] theorem circle_spec (h : IsRow x ρ) : params.Row.circle x ⦃ r => r.val = ρ.G ⦄ := by
  have e := h.fields.2.2.2.2.2.2.2.2.1
  have := (Row.G_le h.1).2.2.1
  have nb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with c | c <;> omega
  unfold params.Row.circle
  step as ⟨r, hr⟩
  have p : 2 ^ ρ.bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) this
  have s : 2 ^ 32 ≤ Usize.size := by rw [Usize.size, Usize.numBits]; exact Nat.pow_le_pow_right (by decide) nb
  rw [hr, e, Row.G, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by omega)]
@[step] theorem lo_spec (h : IsRow x ρ) : params.Row.lo x ⦃ r => r.val = ρ.lo ⦄ := by
  have e := h.fields.2.2.2.2.2.2.2.1
  have e' := h.fields.2.2.2.2.2.2.2.2.2.1
  have l := (Row.G_le h.1).2.2.2
  have g : ρ.g ≤ 4 := by
    by_cases c : ρ.n = 0
    · have := h.tame.pairs c; omega
    · have := h.tame.three c; omega
  unfold params.Row.lo
  step as ⟨r, hr⟩
  rw [Row.lo, Nat.mul_comm] at l
  rw [hr, e, e', Row.lo, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega), Nat.mul_comm]
omit X in
theorem clone_array {T : Type} {N : Usize} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (a : Array T N) :
    core.array.CloneArray.clone c a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c a fun x _ => h x)
  exact e
omit X in
theorem clone_vec {T : Type} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e]
theorem row_clone (x : params.Row) : params.Row.Insts.CoreCloneClone.clone x = ok x := by
  have (a : Array U64 2#usize) : core.array.CloneArray.clone core.clone.CloneU64 a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun x _ => rfl)
    exact e
  simp [params.Row.Insts.CoreCloneClone.clone, params.Pieces.Insts.CoreCloneClone.clone, lift, this]
theorem terms_clone (x : describe.Terms) : describe.Terms.Insts.CoreCloneClone.clone x = ok x := by
  simp [describe.Terms.Insts.CoreCloneClone.clone, params.Form.Insts.CoreCloneClone.clone, lift, row_clone,
    clone_vec core.clone.CloneU16 (fun _ => rfl)]
theorem pick_clone (x : group.Pick) : group.Pick.Insts.CoreCloneClone.clone x = ok x := by
  simp [group.Pick.Insts.CoreCloneClone.clone, lift, clone_array core.clone.CloneU8 (fun _ => rfl),
    clone_array core.clone.CloneI32 (fun _ => rfl),
    clone_vec (core.clone.CloneArray 256#usize core.clone.CloneU32) (clone_array core.clone.CloneU32 fun _ => rfl)]
omit X in
theorem cast_small (ty : UScalarTy) (u : U64) (h : u.val < 2 ^ 8) : (UScalar.cast ty u).val = u.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (by
    cases ty <;> simp [UScalarTy.numBits])))]
omit X in
theorem index_eq {T : Type} [Inhabited T] {N : Usize} (v : Array T N) (i : Usize) (h : i.val < N.val) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h))
  rw [e, hx, getElem!_pos]
theorem kind_spec (v : U64) : params.kind v ⦃ p => (p = .Stock ↔ v.val = 0) ⦄ := by
  unfold params.kind; split <;> rename_i k <;> simp only [spec_ok, true_iff, reduceCtorEq, false_iff] <;> scalar_tac
/-- The row that a line of a table holds. -/
def lineThree (w : ℕ → ℕ) : Row := ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, 0, 0, 0, 0, 0⟩
def linePairs (w : ℕ → ℕ) : Row := ⟨w 0, 0, w 1, w 2, w 3, w 4, w 5, 0, 0, 0, 0, 0, w 6, w 7, w 8, -(w 9 : ℤ), w 10⟩
theorem three_line (a : Array U64 12#usize) (h : ∀ i ∈ [0, 1, 6, 7, 8, 9], (a.val[i]!).val < 2 ^ 8)
    (hr : lineThree (fun i => (a.val[i]!).val) ∈ rows) : params.three a ⦃ r => IsRow r (lineThree fun i => (a.val[i]!).val) ⦄ := by
  unfold params.three
  simp (disch := decide) only [index_eq, lift, bind_tc_ok]
  refine spec_bind (kind_spec _) fun p hp => (spec_ok _).2 ⟨hr, hp, rfl, ?_⟩
  simp only [List.forall_mem_cons] at h
  obtain ⟨h0, h1, h6, h7, h8, h9, -⟩ := h
  simp only [lineThree, Row.mk.injEq]
  exact ⟨(cast_small _ _ h0).symm, (cast_small _ _ h1).symm, rfl, rfl, rfl, rfl, (cast_small _ _ h6).symm, (cast_small _ _ h7).symm,
    (cast_small _ _ h8).symm, (cast_small _ _ h9).symm, rfl, rfl, rfl, rfl, trivial, rfl, rfl⟩
theorem pairs_line (a : Array U64 11#usize) (h : ∀ i ∈ [0, 5, 8, 10], (a.val[i]!).val < 2 ^ 8) (h9 : (a.val[9]!).val < 2 ^ 40)
    (hr : linePairs (fun i => (a.val[i]!).val) ∈ rows) : params.pairs a ⦃ r => IsRow r (linePairs fun i => (a.val[i]!).val) ⦄ := by
  unfold params.pairs
  simp (disch := decide) only [index_eq, lift, bind_tc_ok]
  simp only [List.forall_mem_cons] at h
  obtain ⟨h0, h5, h8, h10, -⟩ := h
  have hc (y : U64) (hy : y.val < 2 ^ 40) : (UScalar.hcast .I64 y).val = y.val := by
    obtain ⟨z, e, hz⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I64 y (by scalar_tac))
    simp only [lift, ok.injEq] at e; rw [e, hz]
  have e9 := hc _ h9
  refine spec_bind (kind_spec _) fun p hp => ?_
  step as ⟨o, ho⟩
  refine ⟨hr, hp, hc _ (h8.trans (by decide)), ?_⟩
  simp only [linePairs, Row.mk.injEq]
  exact ⟨(cast_small _ _ h0).symm, rfl, rfl, rfl, rfl, rfl, (cast_small _ _ h5).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
    by rw [ho]; exact congrArg _ e9.symm, (cast_small _ _ h10).symm⟩
theorem three_table : ∀ k < 12, (∀ i ∈ [0, 1, 6, 7, 8, 9], ((params.THREE.val[k]!).val[i]!).val < 2 ^ 8) ∧
    Row.find (k + 1) = some (lineThree fun i => ((params.THREE.val[k]!).val[i]!).val) := by
  unfold params.THREE; decide +kernel
theorem pairs_table : ∀ k < 4, (∀ i ∈ [0, 5, 8, 10], ((params.PAIRS.val[k]!).val[i]!).val < 2 ^ 8) ∧
    ((params.PAIRS.val[k]!).val[9]!).val < 2 ^ 40 ∧ Row.find (k + 13) = some (linePairs fun i => ((params.PAIRS.val[k]!).val[i]!).val) := by
  unfold params.PAIRS; decide +kernel
omit X in
theorem no_row (n : ℕ) (h : n = 0 ∨ 16 < n) : Row.find n = none := by
  rw [Row.find, List.find?_eq_none]
  intro ρ hρ
  have := (tame hρ).number
  simp; omega
@[step] theorem find_spec (n : U8) : params.Row.find n ⦃ r => Option.Rel IsRow r (Row.find n.val) ⦄ := by
  have en : (core.convert.num.FromUsizeU8.from n).val = n.val := by simp
  have l3 : (Slice.len params.THREE.to_slice).val = 12 := by simp
  have l2 : (Slice.len params.PAIRS.to_slice).val = 4 := by simp
  unfold params.Row.find
  simp only [lift, bind_tc_ok]
  generalize core.convert.num.FromUsizeU8.from n = m at en
  generalize Slice.len params.THREE.to_slice = a at l3
  generalize Slice.len params.PAIRS.to_slice = b at l2
  split
  · split
    · step as ⟨i, hi⟩
      have k : i.val < 12 := by scalar_tac
      obtain ⟨s, e⟩ := three_table i.val k
      rw [index_eq _ _ k, bind_tc_ok]
      refine spec_bind (three_line _ s (List.mem_of_find?_eq_some e)) fun r hr => (spec_ok _).2 ?_
      rw [show n.val = i.val + 1 by scalar_tac, e]; exact .some hr
    · rw [if_pos (by scalar_tac)]
      step as ⟨c, hc⟩
      split
      · step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        have k : j.val < 4 := by scalar_tac
        obtain ⟨s, s', e⟩ := pairs_table j.val k
        rw [index_eq _ _ k, bind_tc_ok]
        refine spec_bind (pairs_line _ s s' (List.mem_of_find?_eq_some e)) fun r hr => (spec_ok _).2 ?_
        rw [show n.val = j.val + 13 by scalar_tac, e]; exact .some hr
      · rw [no_row _ (by scalar_tac)]; exact (spec_ok _).2 .none
  · rw [if_neg (by scalar_tac), no_row _ (by scalar_tac)]; exact (spec_ok _).2 .none
end Refine.Ogive
