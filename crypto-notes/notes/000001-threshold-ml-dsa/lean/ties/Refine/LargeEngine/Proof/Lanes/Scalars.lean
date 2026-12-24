import Refine.LargeEngine.Proof.Lanes.Holds
/-! Scalars, rows and matrices. -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
variable {ρ σ : Ring} {a b : U64} {x y : ℤ} {m m' : base.Matrix} {M M' : Mat}

/-- What is equal modulo the public modulus is equal modulo the size. -/
theorem cast_down (h : (x : ZMod (pub ρ)) = y) : (x : ZMod (size ρ)) = y :=
  (ZMod.intCast_eq_intCast_iff ..).2 (((ZMod.intCast_eq_intCast_iff ..).1 h).of_dvd (Int.natCast_dvd_natCast.2 (size_dvd_pub ρ)))
theorem scalar_of_ne (h : ρ ≠ .Huge) (a : U64) : scalar ρ a = a.val := by cases ρ <;> simp_all [scalar]
theorem scalar_of_lt (h : a.val < 2 ^ 63) : scalar ρ a = a.val := by cases ρ <;> simp only [scalar, if_pos h]
theorem above_of_ne (h : ρ ≠ .Huge) (k : ℕ) : above ρ k = 0 := by cases ρ <;> simp_all [above]
@[simp] theorem above_zero : above ρ 0 = 0 := by cases ρ <;> simp [above]
theorem good_of_le_one (h : a.val ≤ 1) : Good ρ a := by cases ρ <;> simp only [Good, q] <;> omega
theorem _root_.Refine.LargeEngine.IsScalar.congr (h : IsScalar ρ a x) (e : (x : ZMod (pub ρ)) = y) : IsScalar ρ a y := ⟨h.1, h.2.trans e⟩
theorem _root_.Refine.LargeEngine.IsScalar.down (h : IsScalar ρ a x) : (scalar ρ a : ZMod (size ρ)) = x := cast_down h.2
theorem isScalar_self (h : Good ρ a) : IsScalar ρ a (scalar ρ a) := ⟨h, rfl⟩
theorem isScalar_of_lt (h : Good ρ a) (h' : a.val < 2 ^ 63) : IsScalar ρ a a.val := ⟨h, by rw [scalar_of_lt h']⟩
theorem isScalar_of_le_one (h : a.val ≤ 1) : IsScalar ρ a a.val := isScalar_of_lt (good_of_le_one h) (by omega)
theorem isScalar_zero (ρ : Ring) : IsScalar ρ 0#u64 0 := isScalar_of_le_one (a := 0#u64) (by simp)
theorem isScalar_one (ρ : Ring) : IsScalar ρ 1#u64 1 := isScalar_of_le_one (a := 1#u64) (by simp)
/-- The low digits of a number modulo the public modulus fix the scalar. -/
theorem scalar_unique {h k : ℕ} (ha : Good ρ a) (hb : Good ρ b)
    (e : ((scalar ρ a + above ρ h : ℤ) : ZMod (pub ρ)) = (scalar ρ b + above ρ k : ℤ)) : a = b := by
  have e := (ZMod.intCast_eq_intCast_iff ..).1 e
  have := a.hBounds
  have := b.hBounds
  refine UScalar.eq_of_val_eq ?_
  cases ρ <;> simp only [Int.ModEq, scalar, above, pub, Good, q, UScalarTy.numBits] at * <;> (try split_ifs at e) <;> omega
theorem _root_.Refine.LargeEngine.IsScalar.unique (h : IsScalar ρ a x) (h' : IsScalar ρ b x) : a = b :=
  scalar_unique (h := 0) (k := 0) h.1 h'.1 (by simp [h.2, h'.2])
theorem _root_.Refine.LargeEngine.IsRow.congr {l : List U64} {f g : ℕ → ℤ} (h : IsRow ρ l f)
    (e : ∀ c < l.length, (f c : ZMod (pub ρ)) = g c) : IsRow ρ l g := fun c hc => (h c hc).congr (e c hc)
theorem _root_.Refine.LargeEngine.IsRow.good {l : List U64} {f : ℕ → ℤ} (h : IsRow ρ l f) : ∀ a ∈ l, Good ρ a := fun a ha => by
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
  exact (h c hc).1
theorem _root_.Refine.LargeEngine.IsRow.bang {l : List U64} {f : ℕ → ℤ} (h : IsRow ρ l f) {c : ℕ} (hc : c < l.length) :
    IsScalar ρ l[c]! (f c) := by rw [Proof.bang hc]; exact h c hc
theorem isRow_self {l : List U64} (h : ∀ a ∈ l, Good ρ a) : IsRow ρ l fun c => scalar ρ l[c]! := fun c hc => by
  simp only [bang hc]; exact isScalar_self (h _ (List.getElem_mem hc))
theorem _root_.Refine.LargeEngine.IsRow.unique {l l' : List U64} {f : ℕ → ℤ} (h : IsRow ρ l f) (h' : IsRow ρ l' f)
    (e : l.length = l'.length) : l = l' := List.ext_getElem e fun c h1 h2 => (h c h1).unique (h' c h2)

/-! ## Matrices -/
theorem _root_.Refine.LargeEngine.IsMat.congr (h : IsMat ρ m M) (hr : M'.rows = M.rows) (hc : M'.cols = M.cols)
    (e : ∀ r < M.rows, ∀ c < M.cols, (M.val r c : ZMod (pub ρ)) = M'.val r c) : IsMat ρ m M' :=
  ⟨h.rows.trans hr.symm, h.cols.trans hc.symm, hr ▸ hc ▸ h.caps, hr ▸ hc ▸ h.length, hr ▸ hc ▸ h.high, h.good, fun r u c v => by
    rw [hr] at u; rw [hc] at v ⊢
    rw [h.val r u c v, e r u c v]⟩
theorem _root_.Refine.LargeEngine.IsMat.small (h : IsMat ρ m M) : M.rows * M.cols < 2 ^ 32 - 1 :=
  (Nat.mul_le_mul (Nat.le_pred_of_lt h.caps.1) (Nat.le_pred_of_lt h.caps.2)).trans_lt (by decide +kernel)
/-- An entry of a matrix with no high digits. -/
theorem _root_.Refine.LargeEngine.IsMat.entry (h : IsMat ρ m M) (hh : ρ = .Huge → m.high.val = []) {r c : ℕ} (hr : r < M.rows)
    (hc : c < M.cols) : IsScalar ρ m.at.val[r * M.cols + c]! (M.val r c) := by
  have l : r * M.cols + c < m.at.val.length := h.length ▸ index_lt hr hc
  refine ⟨by rw [bang l]; exact h.good _ (List.getElem_mem l), ?_⟩
  have := h.val r hr c hc
  by_cases e : ρ = .Huge
  · simpa [hh e, nats] using this
  · simpa [above_of_ne e] using this
theorem _root_.Refine.LargeEngine.IsMat.row_length (h : IsMat ρ m M) {r : ℕ} (hr : r < M.rows) :
    ((m.at.val.drop (r * M.cols)).take M.cols).length = M.cols := by
  have := succ_mul_le (n := M.cols) hr
  simp [h.length]; omega
/-- A row of a matrix with no high digits. -/
theorem _root_.Refine.LargeEngine.IsMat.row (h : IsMat ρ m M) (hh : ρ = .Huge → m.high.val = []) {r : ℕ} (hr : r < M.rows) :
    IsRow ρ ((m.at.val.drop (r * M.cols)).take M.cols) (M.val r) := fun c hc => by
  have k := h.row_length hr ▸ hc
  have := h.entry hh hr k
  rw [bang (h.length ▸ index_lt hr k)] at this
  simpa using this
/-- A matrix from its entries. -/
theorem isMat_of_entries (hr : m.rows.val = M.rows) (hc : m.cols.val = M.cols) (caps : M.rows < 2 ^ 16 ∧ M.cols < 2 ^ 16)
    (hl : m.at.val.length = M.rows * M.cols) (hh : m.high.val = [])
    (e : ∀ r < M.rows, ∀ c < M.cols, IsScalar ρ m.at.val[r * M.cols + c]! (M.val r c)) : IsMat ρ m M := by
  refine ⟨hr, hc, caps, hl, .inl hh, fun a ha => ?_, fun r u c v => by simpa [hh, nats] using (e r u c v).2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨r, u, c, v, rfl⟩ := split_index (hl ▸ hj)
  have := (e r u c v).1
  rwa [bang hj] at this
/-- A scalar of bits whose value is 0 or 1 has this value in each ring. -/
theorem _root_.Refine.LargeEngine.IsScalar.of_bit (h : IsScalar .Bit a x) (e : x = 0 ∨ x = 1) (ρ : Ring) : IsScalar ρ a x := by
  have l : a.val ≤ 1 := h.1
  have k := (ZMod.intCast_eq_intCast_iff ..).1 h.2
  simp only [Int.ModEq, scalar, pub] at k
  rw [show x = a.val by omega]
  exact isScalar_of_le_one l
/-- A matrix of bits with entries 0 or 1 is this matrix in each ring. -/
theorem _root_.Refine.LargeEngine.IsMat.of_bit (h : IsMat .Bit m M) (hh : m.high.val = [])
    (e : ∀ r < M.rows, ∀ c < M.cols, M.val r c = 0 ∨ M.val r c = 1) (ρ : Ring) : IsMat ρ m M :=
  isMat_of_entries h.rows h.cols h.caps h.length hh fun r u c v => (h.entry nofun u v).of_bit (e r u c v) ρ
theorem _root_.Refine.LargeEngine.IsMat.unique (h : IsMat ρ m M) (h' : IsMat ρ m' M) : m.at = m'.at := by
  refine alloc.vec.Vec.ext _ _ (List.ext_getElem (h.length.trans h'.length.symm) fun j h1 h2 => ?_)
  obtain ⟨r, u, c, v, rfl⟩ := split_index (h.length ▸ h1)
  have := (h.val r u c v).trans (h'.val r u c v).symm
  rw [bang h1, bang h2] at this
  exact scalar_unique (h.good _ (List.getElem_mem h1)) (h'.good _ (List.getElem_mem h2)) this

end Refine.LargeEngine.Proof
