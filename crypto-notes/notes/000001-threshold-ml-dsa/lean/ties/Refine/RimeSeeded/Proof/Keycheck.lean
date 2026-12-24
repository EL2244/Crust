import Refine.Rime.Proof.Keycheck
/-! # keycheck.rs at ranges up to 2^12, as in Refine/Rime/Proof/Keycheck -/
namespace Rime.Tie.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Tie.Kern Rime.Tie.Key

/-- The integers of the key check keep each word of the code inside its type. -/
def Mild (nb nom lam : ℕ) (off : ℤ) : Prop :=
  nb ≤ 12 ∧ 0 < nom ∧ nom < 2 ^ 63 ∧ 4352 * 4 ^ nb * (2 ^ 88 / nom) ≤ 2 ^ 90 ∧ lam ≤ 64 ∧ off.natAbs ≤ 2 ^ 40
instance (nb nom lam : ℕ) (off : ℤ) : Decidable (Mild nb nom lam off) := by unfold Mild; infer_instance
theorem extend_wide (p : Poly) (top : I64) (T : ℕ) (ht : top.val = T) (hT : T ≤ 2 ^ 12) (ext : Array I32 512#usize) :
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

theorem gather_wide (ext : Array I32 512#usize) (f : Fin 256 → ℤ) (h : Doubled ext f) {T : ℕ} (hf : Small T f) (hT : T ≤ 2 ^ 12)
    (weight : I64) (w : ℕ) (hw : weight.val = w) (hw2 : w ≤ 2) (g : Array I64 128#usize) {G : ℕ} (hG : G ≤ 2 ^ 40)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.gather ext weight g ⦃ r => ∀ m < 128,
      val128 r m = val128 g m + w * corr f m ∧ (val128 r m).natAbs ≤ G + w * (256 * T * T) ⦄ := by
  have hC : 256 * T * T ≤ 2 ^ 32 := by nlinarith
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
    have hm' : w * (256 * T * T) ≤ 2 * 2 ^ 32 := Nat.mul_le_mul hw2 hC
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

theorem gram_wide {M : ℕ} (hM : M ≤ 8) (v : Slice Poly) (hv : v.val.length = M) (top : I64) (T : ℕ) (ht : top.val = T) (hT : T ≤ 2 ^ 12)
    (weight : I64) (w : ℕ) (hw : weight.val = w) (hw2 : w ≤ 2) (g : Array I64 128#usize) {G : ℕ} (hG : G ≤ 2 ^ 38)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.gram v top weight g ⦃ r =>
      (0 ≤ r.1.val ↔ ∀ l < M, ∀ k, Inside T (pz v.val[l]! k)) ∧ ∀ m < 128,
      val128 r.2 m = val128 g m + w * ∑ l ∈ range M, corr (clip T (pz v.val[l]!)) m ∧
        (val128 r.2 m).natAbs ≤ G + M * (w * (256 * T * T)) ⦄ := by
  have hC : w * (256 * T * T) ≤ 2 * 2 ^ 32 := Nat.mul_le_mul hw2 (by nlinarith)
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
    refine spec_bind (slice_get v i (by omega)) fun p hp => spec_bind (extend_wide p top T ht hT o) ?_
    rintro ⟨x, o1⟩ ⟨hx, ho⟩
    subst hp
    have hi' : i.val * (w * (256 * T * T)) ≤ 8 * (2 * 2 ^ 32) := Nat.mul_le_mul (by omega) hC
    refine spec_bind (gather_wide o1 _ ho (small_clip _ _) hT weight w hw hw2 a (G := G + i.val * (w * (256 * T * T)))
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
theorem gram_vec_wide {M : ℕ} (hM : M ≤ 8) (v : alloc.vec.Vec Poly) (hv : v.val.length = M) (top : I64) (T : ℕ) (ht : top.val = T)
    (hT : T ≤ 2 ^ 12) (weight : I64) (w : ℕ) (hw : weight.val = w) (hw2 : w ≤ 2) (g : Array I64 128#usize) {G : ℕ} (hG : G ≤ 2 ^ 38)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.gram v.deref top weight g ⦃ r =>
      (0 ≤ r.1.val ↔ ∀ l < M, ∀ k, Inside T (pz v.val[l]! k)) ∧ ∀ m < 128,
      val128 r.2 m = val128 g m + w * ∑ l ∈ range M, corr (clip T (pz v.val[l]!)) m ∧
        (val128 r.2 m).natAbs ≤ G + M * (w * (256 * T * T)) ⦄ := by
  have := gram_wide hM v.deref (by rw [deref_val, hv]) top T ht hT weight w hw hw2 g hG hg
  rwa [deref_val] at this
/-- The normalised autocorrelation, where all values are in range. -/
theorem autocorrelation_wide (nb : U32) (nom : U64) (t1 : nb.val ≤ 12) (t2 : 0 < nom.val)
    (t4 : 4352 * 4 ^ nb.val * (2 ^ 88 / nom.val) ≤ 2 ^ 90) (N : arith.Pair) (hN : Sized N) :
    keycheck.autocorrelation nb nom N (Array.repeat 128#usize 0#i64) ⦃ r =>
      (0 ≤ r.1.val ↔ (∀ i, -2 ^ nb.val ≤ (pair N).1 i ∧ (pair N).1 i < 2 ^ nb.val) ∧
        ∀ i, -2 ^ nb.val ≤ (pair N).2 i ∧ (pair N).2 i < 2 ^ nb.val) ∧ (∀ m < 128, (val128 r.2 m).natAbs ≤ 2 ^ 42) ∧
      (0 ≤ r.1.val → (Vector.ofFn fun m : Fin 128 => gram (pair N) (m.castLE (by decide)) * (2 ^ 88 / nom.val) / 2 ^ 48) = vec128 r.2) ⦄ := by
  have hT : 2 ^ nb.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) t1
  unfold keycheck.autocorrelation
  refine spec_bind (IScalar.ShiftLeft_spec _ nb (by simp; omega)) fun top ⟨ht, _⟩ => ?_
  have ht : top.val = ((2 ^ nb.val : ℕ) : ℤ) := by
    rw [ht, Int.shiftLeft_eq, show (1#i64 : I64).val = 1 from rfl, one_mul]
    show Int.bmod _ (2 ^ 64) = _
    rw [show (2 : ℤ) ^ nb.val = ((2 ^ nb.val : ℕ) : ℤ) by norm_cast]
    generalize 2 ^ nb.val = T at hT
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have z0 : ∀ m < 128, val128 (Array.repeat 128#usize 0#i64) m = 0 := fun m hm => by
    rw [val128, Array.repeat_val, getElem!_pos _ m (by simpa using hm), List.getElem_replicate]; rfl
  generalize hTe : 2 ^ nb.val = T at ht hT
  have hC : 256 * T * T ≤ 2 ^ 32 := by nlinarith
  refine spec_bind (gram_vec_wide (M := 5) (by simp) N.one hN.1 top T ht hT 1#i64 1 rfl (by omega) _ (G := 0) (by omega) fun m hm => by simp [z0 m hm]) ?_
  rintro ⟨o1, g1⟩ ⟨ho1, hg1⟩
  dsimp only at ho1 hg1 ⊢
  refine spec_bind (gram_vec_wide (M := 6) (by simp) N.two hN.2 top T ht hT 2#i64 2 rfl (by omega) g1 (by omega) fun m hm => (hg1 m hm).2) ?_
  rintro ⟨o2, g2⟩ ⟨ho2, hg2⟩
  dsimp only at ho2 hg2 ⊢
  simp only [bind_tc_ok, Std.lift]
  refine spec_bind (normalise_spec g2 nom t2 (le_trans (le_of_eq ?_) t4) fun m hm => (hg2 m hm).2) fun g3 hg3 => (spec_ok _).2 ⟨?_, fun m hm => (hg3 m hm).2, fun hp' => ?_⟩
  · rw [← hTe, show 4 ^ nb.val = 2 ^ nb.val * 2 ^ nb.val from mul_pow 2 2 _]; ring
  · dsimp only
    rw [← not_lt, or_neg, not_or, not_lt, not_lt, ho1, ho2, all_vec _ (Inside T), all_vec _ (Inside T), ← hTe]
    simp [Inside, pair]
  · dsimp only at hp' ⊢
    rw [← not_lt, or_neg, not_or, not_lt, not_lt, ho1, ho2] at hp'
    unfold vec128; congr 1; funext m
    have := (hg3 m m.isLt).1
    rw [(hg2 m m.isLt).1, (hg1 m m.isLt).1, z0 m m.isLt, sum_corr _ hp'.1, sum_corr _ hp'.2] at this
    rw [show (g3.val[m.val]!).val = _ from this]; simp [gram, pair]

/-- The key check of ML-DSA-65 is the model's, on all values of the share. -/
theorem key_check_wide (level : params.Level) (hlv : Is65 level) (nb : U32) (nom : U64) (lam off : I64) (l : ℕ) (hl : lam.val = l)
    (h : Mild nb.val nom.val l off.val) (N : arith.Pair) (hN : Sized N) :
    keycheck.key_check level nb nom lam off N ⦃ r => r = keyCheck nb.val nom.val l off.val (pair N) ⦄ := by
  obtain ⟨t1, t2, -, t4, t5, t6⟩ := h
  unfold keycheck.key_check keycheck.ONE
  refine spec_bind (autocorrelation_wide nb nom t1 t2 t4 N hN) ?_
  rintro ⟨out, g3⟩ ⟨hin, hg3, hun⟩
  dsimp only at hin hg3 hun ⊢
  simp only [bind_tc_ok, Std.lift]
  have htau : (UScalar.hcast .I64 level.tau).val = 49 := by
    rw [UScalar.hcast_val_eq, hlv.tau]; rfl
  generalize UScalar.hcast .I64 level.tau = tau at htau ⊢
  refine spec_bind (index128 g3 _ (by simp)) fun a ha => ?_
  have ha : a.val = val128 g3 0 := ha
  have b0 := hg3 0 (by omega)
  refine spec_bind (mul64 (by rw [htau]; omega)) fun b hb => spec_bind (shr_val b _ 10 rfl (by decide)) fun c hc => ?_
  have hb : b.val = 49 * a.val := by rw [hb, htau]
  refine spec_bind (add64 (by show (c.val + 1).natAbs < _; omega)) fun mean hmean => ?_
  have hmean : mean.val = 49 * val128 g3 0 / 2 ^ 10 + 1 := by rw [hmean, hc, hb, ha]; rfl
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun one ⟨h1, _⟩ => ?_
  have h1 : one.val = 2 ^ 30 := h1.trans (by decide)
  refine spec_bind (mul64 (by rw [hlv.cap]; omega)) fun d hd => ?_
  have hd : d.val = 4 * 2 ^ 30 := by rw [hd, h1, hlv.cap]
  refine spec_bind (sub64 (by omega)) fun e he => ?_
  have hroom : (IScalar.cast .I128 e).val = 4 * 2 ^ 30 - mean.val := by rw [cast_64_128, he, hd]
  generalize IScalar.cast .I128 e = room at hroom ⊢
  refine spec_bind (rest_spec g3 lam l hl t5 hg3) ?_
  rintro ⟨sp, g4⟩ ⟨s1, s2, s3, s4⟩
  dsimp only at s1 s2 s3 s4 ⊢
  refine spec_bind (log_mgf_spec level.tau hlv.tau g4 (.ofFn fun m => l * (vec128 g3)[m] / 2 ^ 10) (fun m hm => ?_) fun m => ?_) ?_
  · simpa [vec128, val128] using (s4 m m.isLt).2 fun q => hm (Fin.ext q)
  · simpa [vec128, val128] using (s4 m m.isLt).1
  rintro ⟨⟨bd, fine⟩, g5⟩ ⟨r1, r2⟩
  dsimp only at r1 r2 ⊢
  refine spec_bind (zeroize_array _ 0#i64 rfl g5) fun _ _ => ?_
  have hm : (lam.val * mean.val).natAbs ≤ 64 * 2 ^ 38 := by
    rw [Int.natAbs_mul, hl, Int.natAbs_natCast]; exact Nat.mul_le_mul t5 (by omega)
  refine spec_bind (mul64 (by omega)) fun i7 h7 => ?_
  refine spec_bind (add64 (by omega)) fun i8 h8 => ?_
  refine spec_bind (add64 (by omega)) fun i9 h9 => ?_
  refine spec_bind (mul128 (by rw [hlv.spread]; decide)) fun i10 h10 => ?_
  have h10 : i10.val = 225792 := by rw [h10, hlv.spread]; rfl
  refine spec_bind (mul128 (by rw [h10]; omega)) fun i11 h11 => ?_
  refine spec_bind (shr_val i11 _ 20 rfl (by decide)) fun i12 h12 => ?_
  have hr : (room.val * room.val).natAbs ≤ 2 ^ 39 * 2 ^ 39 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (mul128 (by omega)) fun i13 h13 => (spec_ok _).2 ?_
  unfold keyCheck
  rw [← decide_eq_decide.2 hin]
  show (decide (0 ≤ out.val) && fine && decide (i9.val ≤ 0) && decide (i12.val < i13.val)) = _
  by_cases hp : 0 ≤ out.val
  swap
  · simp [hp]
  have hsum : ∑ m ∈ (univ : Finset (Fin 128)).erase 0, (vec128 g3)[m] ^ 2 = sp.val := by
    rw [sum_erase_eq_sub (mem_univ _), s1, ← Fin.sum_univ_eq_sum_range fun m => val128 g3 m ^ 2]
    simp [vec128, val128]
  have h00 : (vec128 g3)[0] = val128 g3 0 := by simp [vec128, val128]
  rw [hun hp]
  unfold spread
  dsimp only
  rw [hsum, h00, ← r1, h9, h8, h7, h12, h11, h10, h13, hroom, hl, hmean, Bool.and_assoc, Bool.and_assoc, Bool.and_assoc]
  rfl
end Rime.Tie.Seeded
