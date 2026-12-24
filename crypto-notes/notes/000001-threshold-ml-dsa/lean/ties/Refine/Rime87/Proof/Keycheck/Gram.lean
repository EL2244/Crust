import Refine.Rime87.Proof.Keycheck.Mgf
/-! # keycheck.rs: the Gram sum -/
namespace Rime.Mldsa87.MaskedForm.Tie.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

theorem or_neg (x y : I64) : (x ||| y).val < 0 ↔ x.val < 0 ∨ y.val < 0 := by
  show (x.bv ||| y.bv).toInt < 0 ↔ x.bv.toInt < 0 ∨ y.bv.toInt < 0
  simpa only [BitVec.msb_eq_toInt, Bool.or_eq_true, decide_eq_true_eq] using
    (by rw [BitVec.msb_or] : (x.bv ||| y.bv).msb = true ↔ (x.bv.msb || y.bv.msb) = true)
theorem cast_64_128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  rw [IScalar.cast_val_eq]; show Int.bmod _ (2 ^ 64) = _; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
theorem cast_128_64 (x : I128) (h : x.val.natAbs < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; show Int.bmod _ (2 ^ 64) = _; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
theorem zeroize_array {Z : Type} {N : Usize} (d : zeroize.DefaultIsZeroes Z) (z : Z) (hd : d.coredefaultDefaultInst.default = ok z)
    (a : Array Z N) : Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket d) a ⦃ _ => True ⦄ := by
  have aux : ∀ l : List Z, zeroize.each (zeroize.Zeroize.Blanket d).zeroize l ⦃ _ => True ⦄ := by
    intro l
    induction l with
    | nil => simp [zeroize.each]
    | cons x l ih =>
      unfold zeroize.each
      refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => spec_bind ih fun _ _ => by simp
      show d.coredefaultDefaultInst.default ⦃ _ => True ⦄
      rw [hd]; simp
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (aux _) fun _ _ => by simp

/-- Entry m of an array of 128 words. -/
def val128 (a : Array I64 128#usize) (m : ℕ) : ℤ := (a.val[m]!).val
theorem val128_set (a : Array I64 128#usize) (i : Usize) (x : I64) (h : i.val < 128) (m : ℕ) :
    val128 (a.set i x) m = if m = i.val then x.val else val128 a m := by
  unfold val128; rw [get_set a i x (by simpa using h)]; split_ifs <;> rfl
theorem index128 (a : Array I64 128#usize) (i : Usize) (h : i.val < 128) : Array.index_usize a i ⦃ x => x.val = val128 a i.val ⦄ :=
  spec_mono (index_get a i (by simpa using h)) fun _ hx => hx ▸ rfl
def Inside (T : ℕ) (x : ℤ) : Prop := -(T : ℤ) ≤ x ∧ x < T
def clip (T : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun k => max (-T) (min (f k) T)
theorem small_clip (T : ℕ) (f : Fin 256 → ℤ) : Small T (clip T f) := fun k => by unfold clip; omega
theorem clip_eq {T : ℕ} {f : Fin 256 → ℤ} (h : ∀ k, Inside T (f k)) : clip T f = f :=
  funext fun k => by have := h k; unfold clip Inside at *; omega
/-- Coefficient m of f conj(f). -/
def corr (f : Fin 256 → ℤ) (m : ℕ) : ℤ := times f (conj f) (.ofNat 256 m)

theorem extend_spec (p : Poly) (top : I64) (T : ℕ) (ht : top.val = T) (hT : T ≤ 2 ^ 9) (ext : Array I32 512#usize) :
    keycheck.extend p top ext ⦃ r => (0 ≤ r.1.val ↔ ∀ k, Inside T (pz p k)) ∧ Doubled r.2 (clip T (pz p)) ⦄ := by
  unfold keycheck.extend keycheck.extend_loop
  refine range_loop _ 256 (fun i (x : Array I32 512#usize × I64) =>
    (0 ≤ x.2.val ↔ ∀ k : Fin 256, k.val < i → Inside T (pz p k)) ∧ ∀ m : Fin 256, m.val < i →
    (x.1.val[m.val]!).val = clip T (pz p) m ∧ (x.1.val[256 + m.val]!).val = -clip T (pz p) m) _ _ _ (by simp) (by simp)
    (by exact ⟨by simp, fun m hm => absurd hm (Nat.not_lt_zero _)⟩) ?_ ?_
  · rintro i it it' ⟨o, out⟩ hi e ⟨h2, h3⟩
    unfold keycheck.extend_loop.body
    dsimp only at h2 h3 ⊢; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (index_pz p i hi) fun x hx => ?_
    have hc := cast_32_64 x
    generalize IScalar.cast .I64 x = y at hc ⊢
    refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun a ha => ?_
    refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun b hb => ?_
    refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun c hc' => ?_
    refine spec_bind (HNeg.hNeg.step top fun e => by scalar_tac) fun d hd => ?_
    refine spec_bind (clamp_spec y d top (by omega)) fun v hv => ?_
    have hw := cast_64_32 v (by omega)
    generalize IScalar.cast .I32 v = w at hw ⊢
    have hw : w.val = clip T (pz p) ⟨_, hi⟩ := by rw [hw, hv, hd, ht, hc, hx]; rfl
    refine spec_bind (Array.update_spec o i w (by simp; omega)) fun o1 h1 => ?_
    step as ⟨j, hj⟩
    refine spec_bind (neg_spec w (by rw [hw]; exact (small_clip _ _ _).trans (by omega))) fun z hz => ?_
    refine spec_bind (Array.update_spec o1 j z (by simp; omega)) fun o2 h4 => (spec_ok _).2 ⟨_, rfl, ?_, fun m hm => ?_⟩
    · dsimp only
      rw [← not_lt, or_neg, or_neg, not_or, not_lt, h2]
      have hb : b.val = T - 1 := by scalar_tac
      constructor
      · rintro ⟨h5, h6⟩ k hk
        by_cases q : k.val = i.val
        · obtain rfl : k = ⟨_, hi⟩ := Fin.ext q
          unfold Inside; omega
        · exact h5 k (by omega)
      · intro h5
        have := h5 ⟨_, hi⟩ (by simp)
        exact ⟨fun k hk => h5 k (by omega), by unfold Inside at this; omega⟩
    · have := m.isLt
      dsimp only
      rw [h4, h1]
      simp only [get_set _ j z (show j.val < (512#usize).val by simp; omega), get_set _ i w (show i.val < (512#usize).val by simp; omega)]
      by_cases c : m.val = i.val
      · obtain rfl : m = ⟨_, hi⟩ := Fin.ext c
        rw [if_neg (by dsimp only; omega), if_pos rfl, if_pos (by dsimp only; omega), hz, hw]; exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega)]; exact h3 m (by omega)
  · rintro it ⟨o, out⟩ e ⟨h2, h3⟩
    unfold keycheck.extend_loop.body
    dsimp only at h2 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2, fun m => h3 m m.isLt⟩

theorem gather_spec (ext : Array I32 512#usize) (f : Fin 256 → ℤ) (h : Doubled ext f) {T : ℕ} (hf : Small T f) (hT : T ≤ 2 ^ 9)
    (weight : I64) (w : ℕ) (hw : weight.val = w) (hw2 : w ≤ 2) (g : Array I64 128#usize) {G : ℕ} (hG : G ≤ 2 ^ 40)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.gather ext weight g ⦃ r => ∀ m < 128,
      val128 r m = val128 g m + w * corr f m ∧ (val128 r m).natAbs ≤ G + w * (256 * T * T) ⦄ := by
  have hC : 256 * T * T ≤ 2 ^ 26 := by nlinarith
  unfold keycheck.gather keycheck.gather_loop
  refine range_loop _ 128 (fun i (x : Array I64 128#usize) => ∀ m < 128, if m < i then
    val128 x m = val128 g m + w * corr f m ∧ (val128 x m).natAbs ≤ G + w * (256 * T * T) else val128 x m = val128 g m)
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h3
    unfold keycheck.gather_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (correlation_spec ext f h hf (by omega) i (by omega)) fun x ⟨hx, hx'⟩ => ?_
    have hx : x.val = corr f i.val := by
      rw [hx, corr]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have hm : (weight.val * x.val).natAbs ≤ w * (256 * T * T) := by
      rw [Int.natAbs_mul, hw, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ hx'
    have hm' : w * (256 * T * T) ≤ 2 * 2 ^ 26 := Nat.mul_le_mul hw2 hC
    refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun a ha => spec_bind (index128 o i hi) fun b hb => ?_
    have h4 := h3 i.val hi
    have h5 := hg i.val hi
    rw [if_neg (lt_irrefl _)] at h4
    refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun c hc => ?_
    refine spec_bind (Array.update_spec o i c (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨_, rfl, fun m hm => ?_⟩
    rw [h1, val128_set _ _ _ hi]
    by_cases q : m = i.val
    · subst q
      rw [if_pos (Nat.lt_succ_self _), if_pos rfl]
      exact ⟨by rw [hc, hb, ha, h4, hw, hx], by omega⟩
    · have := h3 m hm
      rw [if_neg q]; split_ifs at this ⊢ <;> first | exact this | omega
  · intro it o e h3
    unfold keycheck.gather_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun m hm => by have := h3 m hm; rwa [if_pos hm] at this⟩

theorem gram_spec {M : ℕ} (hM : M ≤ 8) (v : Slice Poly) (hv : v.val.length = M) (top : I64) (T : ℕ) (ht : top.val = T) (hT : T ≤ 2 ^ 9)
    (weight : I64) (w : ℕ) (hw : weight.val = w) (hw2 : w ≤ 2) (g : Array I64 128#usize) {G : ℕ} (hG : G ≤ 2 ^ 32)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.gram v top weight g ⦃ r =>
      (0 ≤ r.1.val ↔ ∀ l < M, ∀ k, Inside T (pz v.val[l]! k)) ∧ ∀ m < 128,
      val128 r.2 m = val128 g m + w * ∑ l ∈ range M, corr (clip T (pz v.val[l]!)) m ∧
        (val128 r.2 m).natAbs ≤ G + M * (w * (256 * T * T)) ⦄ := by
  have hC : w * (256 * T * T) ≤ 2 * 2 ^ 26 := Nat.mul_le_mul hw2 (by nlinarith)
  unfold keycheck.gram keycheck.gram_loop
  refine spec_bind (range_loop _ M (fun i (x : Array I64 128#usize × Array I32 512#usize × I64) =>
    (0 ≤ x.2.2.val ↔ ∀ l < i, ∀ k, Inside T (pz v.val[l]! k)) ∧ ∀ m < 128,
      val128 x.1 m = val128 g m + w * ∑ l ∈ range i, corr (clip T (pz v.val[l]!)) m ∧
        (val128 x.1 m).natAbs ≤ G + i * (w * (256 * T * T)))
    (fun (x : Array I64 128#usize × Array I32 512#usize × I64) =>
    (0 ≤ x.2.2.val ↔ ∀ l < M, ∀ k, Inside T (pz v.val[l]! k)) ∧ ∀ m < 128,
      val128 x.1 m = val128 g m + w * ∑ l ∈ range M, corr (clip T (pz v.val[l]!)) m ∧
        (val128 x.1 m).natAbs ≤ G + M * (w * (256 * T * T))) _ _ (by simpa using hv) (by simp) (by simpa using hg) ?_ ?_) ?_
  · rintro i it it' ⟨a, o, out⟩ hi e ⟨h2, h3⟩
    unfold keycheck.gram_loop.body
    dsimp only at h2 h3 ⊢; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_get v i (by omega)) fun p hp => spec_bind (extend_spec p top T ht hT o) ?_
    rintro ⟨x, o1⟩ ⟨hx, ho⟩
    subst hp
    have hi' : i.val * (w * (256 * T * T)) ≤ 8 * (2 * 2 ^ 26) := Nat.mul_le_mul (by omega) hC
    refine spec_bind (gather_spec o1 _ ho (small_clip _ _) hT weight w hw hw2 a (G := G + i.val * (w * (256 * T * T)))
      (by omega) fun m hm => (h3 m hm).2) fun a1 ha => (spec_ok _).2 ⟨_, rfl, ?_, fun m hm => ?_⟩
    · dsimp only at hx ⊢
      rw [← not_lt, or_neg, not_or, not_lt, not_lt, h2, hx]
      exact ⟨fun h l hl => (Nat.lt_succ_iff_lt_or_eq.1 hl).elim (h.1 l) fun q => q ▸ h.2,
        fun h => ⟨fun l hl => h l (by omega), h _ (by omega)⟩⟩
    · dsimp only
      refine ⟨by rw [(ha m hm).1, (h3 m hm).1, sum_range_succ]; ring, (ha m hm).2.trans (le_of_eq (by ring))⟩
  · rintro it ⟨a, o, out⟩ e h
    unfold keycheck.gram_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨a, o, out⟩ h
    exact spec_bind (zeroize_array _ 0#i32 rfl o) fun _ _ => (spec_ok _).2 h
theorem gram_vec {M : ℕ} (hM : M ≤ 8) (v : alloc.vec.Vec Poly) (hv : v.val.length = M) (top : I64) (T : ℕ) (ht : top.val = T)
    (hT : T ≤ 2 ^ 9) (weight : I64) (w : ℕ) (hw : weight.val = w) (hw2 : w ≤ 2) (g : Array I64 128#usize) {G : ℕ} (hG : G ≤ 2 ^ 32)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.gram v.deref top weight g ⦃ r =>
      (0 ≤ r.1.val ↔ ∀ l < M, ∀ k, Inside T (pz v.val[l]! k)) ∧ ∀ m < 128,
      val128 r.2 m = val128 g m + w * ∑ l ∈ range M, corr (clip T (pz v.val[l]!)) m ∧
        (val128 r.2 m).natAbs ≤ G + M * (w * (256 * T * T)) ⦄ := by
  have := gram_spec hM v.deref (by rw [deref_val, hv]) top T ht hT weight w hw hw2 g hG hg
  rwa [deref_val] at this
end Rime.Mldsa87.MaskedForm.Tie.Key
