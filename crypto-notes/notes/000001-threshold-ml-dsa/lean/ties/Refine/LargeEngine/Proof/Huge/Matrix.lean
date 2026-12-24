import Refine.LargeEngine.Proof.Huge.Elements
/-! # Matrices from entries and from elements modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Huge
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine Gauss

theorem mat_congr {ρ : base.Ring} {m : base.Matrix} {M M' : Mat} (h : IsMat ρ m M) (er : M'.rows = M.rows) (ec : M'.cols = M.cols)
    (e : ∀ r < M.rows, ∀ c < M.cols, M.val r c = M'.val r c) : IsMat ρ m M' :=
  ⟨er ▸ h.rows, ec ▸ h.cols, er ▸ ec ▸ h.caps, er ▸ ec ▸ h.length, er ▸ ec ▸ h.high, h.good,
    fun r hr c hc => by rw [ec, ← e r (er ▸ hr) c (ec ▸ hc)]; exact h.val r (er ▸ hr) c (ec ▸ hc)⟩
/-- The low word with its sign and the high word add up to x. -/
def Halves (x : U128) (lo hi : U64) : Prop := lo.val = x.val % 2 ^ 64 ∧ (scalar .Huge lo + 2 ^ 64 * hi.val) % 2 ^ 128 = x.val
theorem halves (x s : U128) (h : s.val = (core.num.U128.wrapping_sub x (IScalar.hcast .U128 (UScalar.hcast .I64 x))).val >>> 64) :
    Halves x (UScalar.cast .U64 x) (UScalar.cast .U64 s) := by
  have lt : x.val < 2 ^ 128 := UScalar.hBounds _
  have e : ((IScalar.hcast .U128 (UScalar.hcast .I64 x)).val : ℤ) = (x.val : ℤ).bmod (2 ^ 64) % 2 ^ 128 := by
    rw [IScalar.hcast_val_eq, UScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
  rw [core.num.U128.wrapping_sub_val_eq, Scalar.size_eq, Nat.shiftRight_eq_div_pow] at h
  generalize (IScalar.hcast .U128 (UScalar.hcast .I64 x)).val = t at e h
  simp only [Halves, scalar, UScalar.cast_val_eq, UScalarTy.numBits, Int.bmod_def, true_and] at e h ⊢
  split at e <;> split <;> omega
theorem halves_spec (a : Slice U128) (b : Usize) (hb : b.val = a.val.length) (v w : alloc.vec.Vec U64) (hv : v.val.length = b.val)
    (hw : w.val.length = b.val) : huge.matrix_loop ⟨0#usize, b⟩ a v w ⦃ r => r.1.val.length = b.val ∧ r.2.val.length = b.val ∧
      ∀ j < b.val, Halves a.val[j]! r.1.val[j]! r.2.val[j]! ⦄ := by
  unfold huge.matrix_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × alloc.vec.Vec U64) => r.1.val.length = b.val ∧ r.2.val.length = b.val ∧
      ∀ j < k, Halves a.val[j]! r.1.val[j]! r.2.val[j]!) _ _ _ _ (by simp) ⟨hv, hw, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, z⟩ hi e ⟨hx, hz, h⟩
    dsimp only at hx hz h
    simp only [huge.matrix_loop.body, e, sget a i (by omega), vput x i (by omega), vput z i (by omega), lift, bind_tc_ok,
      Std.uncurry_apply_pair]
    refine spec_bind (U128.ShiftRight_IScalar_spec _ _ (by simp) (by simp)) fun s ⟨hs, _⟩ =>
      spec.ret ⟨(_, _), rfl, by simp [hx], by simp [hz], fun j hj => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    rw [bang_set _ (by omega), bang_set _ (by omega)]
    split
    · subst_vars; exact halves _ _ hs
    · exact h j (by omega)
  · rintro it it' ⟨x, z⟩ e h
    simp only [huge.matrix_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, h⟩
theorem cell_lt {i j r c : ℕ} (hi : i < r) (hj : j < c) : i * c + j < r * c :=
  calc i * c + j < (i + 1) * c := by rw [Nat.succ_mul]; omega
    _ ≤ r * c := Nat.mul_le_mul_right _ hi
theorem matrix_spec (a : Slice U128) (cols : Usize) (rows : ℕ) (ha : a.val.length = rows * cols.val) (hr : rows < 2 ^ 16)
    (hc : cols.val < 2 ^ 16) : huge.matrix a cols ⦃ r =>
      let M := matOf (nats a.val) (if cols.val = 0 then 0 else rows) cols.val; IsMat .Huge r M ∧ IsMat .Wide r M ⦄ := by
  unfold huge.matrix base.Matrix.new
  refine spec_bind (core.cmp.Ord.max.trait_default_Usize.spec _ _) fun m hm => ?_
  have hm : m.val = max cols.val 1 := by rw [hm]; simp
  refine spec_bind (Usize.div_spec _ (by omega)) fun n hn => ?_
  have hn : n.val = if cols.val = 0 then 0 else rows := by
    rw [hn, hm, Slice.len_val, Slice.length, ha]
    split
    · simp [‹cols.val = 0›]
    · rw [max_eq_left (by omega), Nat.mul_div_cancel _ (by omega)]
  have len : a.val.length = n.val * cols.val := by rw [ha, hn]; split <;> simp [*]
  have cap : n.val < 2 ^ 16 := by rw [hn]; split <;> omega
  obtain ⟨k, ek, hk⟩ := mul_eq (a := n) (b := cols) (by nlinarith)
  simp only [ek, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w ⟨hw, _⟩ =>
    spec_bind (halves_spec a a.len (by simp) v w (by simp [hv, hk, len]) (by simp [hw])) ?_
  rintro ⟨x, z⟩ ⟨hx, hz, h⟩
  rw [← hn]
  simp only [Slice.len_val, Slice.length, len] at hx hz h
  refine spec.ret ⟨⟨rfl, rfl, ⟨cap, hc⟩, hx, .inr hz, fun _ _ => trivial, fun r hr c hc => ?_⟩,
    ⟨rfl, rfl, ⟨cap, hc⟩, hx, .inr hz, fun _ _ => trivial, fun r hr c hc => ?_⟩⟩ <;>
    obtain ⟨h1, h2⟩ := h _ (cell_lt hr hc) <;> rw [ZMod.intCast_eq_intCast_iff'] <;> simp only [matOf, nats_getD, above, pub]
  · have lt : (a.val[r * cols.val + c]!).val < 2 ^ 128 := UScalar.hBounds _
    omega
  · simp only [scalar]; omega

/-! ## From elements -/
/-- The turn at which expand writes entry (r, c). -/
def turn (cols r c : ℕ) : ℕ := ((r / 8 * cols + c / 8) * 8 + c % 8) * 8 + r % 8
/-- The entries of the first k turns are those of M. -/
def Filled (rows cols : ℕ) (M : ℕ → ℕ → ℤ) (k : ℕ) (l : List U128) : Prop := l.length = rows * 8 * (cols * 8) ∧
  ∀ r < rows * 8, ∀ c < cols * 8, turn cols r c < k → ((l[r * (cols * 8) + c]!).val : ℤ) = M r c
theorem Filled.set {rows cols k r c p : ℕ} {M l} (h : Filled rows cols M k l) (hr : r < rows * 8) (hc : c < cols * 8) (hk : turn cols r c = k)
    (hp : p = r * (cols * 8) + c) {v : U128} (hv : (v.val : ℤ) = M r c) : Filled rows cols M (k + 1) (l.set p v) := by
  refine ⟨by simp [h.1], fun r' hr' c' hc' t => ?_⟩
  rw [bang_set _ (by rw [hp, h.1]; exact cell_lt hr hc), hp]
  split
  · obtain ⟨rfl, rfl⟩ := place_inj hc' hc ‹_›
    exact hv
  · refine h.2 r' hr' c' hc' (lt_of_le_of_ne (by omega) fun q => ‹¬ _› ?_)
    rw [← hk, turn, turn] at q
    obtain ⟨q1, q2⟩ := place_inj (n := cols) (i := r' / 8) (j := c' / 8) (i' := r / 8) (j' := c / 8) (by omega) (by omega) (by omega)
    rw [show r' = r by omega, show c' = c by omega]
variable {rows : ℕ} {cols i : Usize} {y : List (Pt .Huge)} (h1 : 1 ≤ cols.val) (hc : cols.val ≤ 512) (hr : rows ≤ 4096)
  (hi : i.val < rows * cols.val)
include h1 hc hr hi
theorem column_spec (c : Usize) (h8 : c.val < 8) (out : alloc.vec.Vec U128) {a : Big} (ha : el a = zed .Huge ^ c.val * y.getD i.val 0)
    (h : Filled rows cols.val (expand .Huge y cols.val).val ((i.val * 8 + c.val) * 8) out.val) :
    huge.expand_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ cols out i a c ⦃ r =>
      Filled rows cols.val (expand .Huge y cols.val).val ((i.val * 8 + (c.val + 1)) * 8) r.val ⦄ := by
  obtain ⟨u, e1, hu⟩ := spec_imp_exists (Usize.div_spec i (y := cols) (by omega))
  obtain ⟨w, e2, hw⟩ := spec_imp_exists (Usize.rem_spec i (y := cols) (by omega))
  have ul : u.val < rows := hu ▸ Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have wl : w.val < cols.val := hw ▸ Nat.mod_lt _ h1
  have uw : u.val * cols.val + w.val = i.val := by rw [hu, hw]; exact Nat.div_add_mod' _ _
  obtain ⟨u8, e3, hu8⟩ := mul_eq (a := u) (b := 8#usize) (by simp; omega)
  obtain ⟨w8, e4, hw8⟩ := mul_eq (a := w) (b := 8#usize) (by simp; omega)
  have hu8 : u8.val = u.val * 8 := hu8
  have hw8 : w8.val = w.val * 8 := hw8
  unfold huge.expand_loop0_loop0_loop0
  refine index_loop _ (fun d (r : alloc.vec.Vec U128) =>
    Filled rows cols.val (expand .Huge y cols.val).val ((i.val * 8 + c.val) * 8 + d) r.val) _ _ _ _ (by simp) h
    (fun d it it' x hd e hx => ?_) fun it it' x e hx => ?_
  · have hd : d.val < 8 := hd
    obtain ⟨r, e5, hr'⟩ := add_eq (a := u8) (b := d) (by omega)
    have b1 : r.val * cols.val ≤ 2 ^ 15 * 512 := Nat.mul_le_mul (by omega) hc
    obtain ⟨s, e6, hs⟩ := mul_eq (a := r) (b := cols) (by omega)
    obtain ⟨s8, e7, hs8⟩ := mul_eq (a := s) (b := 8#usize) (by simp; omega)
    have hs8 : s8.val = s.val * 8 := hs8
    obtain ⟨t, e8, ht⟩ := add_eq (a := s8) (b := w8) (by omega)
    obtain ⟨p, e9, hp⟩ := add_eq (a := t) (b := c) (by omega)
    have hp : p.val = r.val * (cols.val * 8) + (w.val * 8 + c.val) := by rw [← Nat.mul_assoc]; omega
    have lp : p.val < x.val.length := by rw [hp, hx.1]; exact cell_lt (by omega) (by omega)
    simp only [huge.expand_loop0_loop0_loop0.body, e, e1, e2, e3, e4, e5, e6, e7, e8, e9, aget a d hd, vput x p lp, bind_tc_ok,
      Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    refine hx.set (by omega) (by omega) ?_ hp ?_
    · rw [turn, show r.val / 8 = u.val by omega, show (w.val * 8 + c.val) / 8 = w.val by omega, uw]; omega
    · rw [hr', hu8]
      refine (nats_getD _ _ ▸ big_iff.2 ha d.val hd).trans ?_
      rw [mul_comm, ← uw]
      exact (expand_val (ρ := .Huge) y cols.val u.val w.val hd h8).symm
  · simp only [huge.expand_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by rw [← Nat.add_assoc, Nat.succ_mul]; exact hx⟩
theorem block_spec (out : alloc.vec.Vec U128) {a : Big} (ha : el a = y.getD i.val 0)
    (h : Filled rows cols.val (expand .Huge y cols.val).val (i.val * 8 * 8) out.val) :
    huge.expand_loop0_loop0 ⟨0#usize, 8#usize⟩ cols out i a ⦃ r =>
      Filled rows cols.val (expand .Huge y cols.val).val ((i.val + 1) * 8 * 8) r.val ⦄ := by
  unfold huge.expand_loop0_loop0
  refine index_loop _ (fun c (r : alloc.vec.Vec U128 × Big) =>
    Filled rows cols.val (expand .Huge y cols.val).val ((i.val * 8 + c) * 8) r.1.val ∧ el r.2 = zed .Huge ^ c * y.getD i.val 0)
    _ _ _ _ (by simp) ⟨h, by simpa using ha⟩ ?_ ?_
  · rintro c it it' ⟨x, b⟩ h8 e ⟨hx, hb⟩
    simp only [huge.expand_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (column_spec h1 hc hr hi c h8 x hb hx) fun x' hx' => spec_bind (double_spec b) fun b' hb' =>
      spec.ret ⟨(x', b'), rfl, hx', by rw [hb', hb, pow_succ', mul_assoc]⟩
  · rintro it it' ⟨x, b⟩ e ⟨hx, -⟩
    simp only [huge.expand_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by rw [Nat.succ_mul]; exact hx⟩
omit h1 hc hr hi
theorem expand_spec (a : Slice Big) (cols : Usize) (y : List (Pt .Huge)) (hy : List.Forall₂ IsBig a.val y) (h1 : 1 ≤ cols.val)
    (hc : cols.val ≤ 512) (hd : cols.val ∣ y.length) (hr : y.length / cols.val ≤ 4096) :
    huge.expand a cols ⦃ r => IsMat .Huge r (expand .Huge y cols.val) ⦄ := by
  have len : a.len.val = y.length / cols.val * cols.val := by rw [Nat.div_mul_cancel hd, ← hy.length_eq]; simp
  have cap : a.len.val ≤ 4096 * 512 := len ▸ Nat.mul_le_mul hr hc
  obtain ⟨k, e1, hk⟩ := mul_eq (a := 64#usize) (b := a.len) (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨w, e2, hw⟩ := mul_eq (a := 8#usize) (b := cols) (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have hk : k.val = 64 * a.len.val := hk
  have hw : w.val = cols.val * 8 := hw.trans (Nat.mul_comm _ _)
  unfold huge.expand huge.expand_loop0
  simp only [e1, e2, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => spec_bind (index_loop _ (fun i (r : alloc.vec.Vec U128) =>
    Filled (y.length / cols.val) cols.val (expand .Huge y cols.val).val (i * 8 * 8) r.val)
    (fun r : alloc.vec.Vec U128 => Filled (y.length / cols.val) cols.val (expand .Huge y cols.val).val (a.len.val * 8 * 8) r.val) _ _ _ (by simp)
    ⟨by rw [hv, List.length_replicate, hk, len]; ring, by simp⟩ (fun i it it' x hi e hx => ?_) fun it it' x e hx => ?_) fun r h => ?_
  · have l : i.val < a.val.length := by simpa using hi
    simp only [huge.expand_loop0.body, e, sget a i l, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (block_spec h1 hc hr (len ▸ hi) x (big_iff.1 ?_) hx) fun x' hx' => spec.ret ⟨_, rfl, hx'⟩
    rw [getElem!_pos a.val _ l, List.getD_eq_getElem _ _ (hy.length_eq ▸ l)]
    exact List.Forall₂.get hy l (hy.length_eq ▸ l)
  · simp only [huge.expand_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx⟩
  · refine spec_mono (matrix_spec _ w (y.length / cols.val * 8) (by rw [deref_val, h.1, hw]) (by omega) (by omega)) fun m hm => ?_
    rw [if_neg (by omega), hw] at hm
    refine mat_congr hm.1 rfl rfl fun i hi j hj => ?_
    have hi : i < y.length / cols.val * 8 := hi
    have hj : j < cols.val * 8 := hj
    have := cell_lt (show i / 8 < y.length / cols.val by omega) (show j / 8 < cols.val by omega)
    rw [← h.2 i hi j hj (by rw [turn, len]; omega)]
    simp only [matOf, nats_getD, deref_val]

end Refine.LargeEngine.Proof.Huge
