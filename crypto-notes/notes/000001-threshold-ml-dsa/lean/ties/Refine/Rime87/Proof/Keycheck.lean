import Refine.Rime87.Proof.Keycheck.Gram
/-! # keycheck.rs: the key check -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

namespace Key
theorem shr_val {ty : IScalarTy} (x : IScalar ty) (y : I32) (k : ℕ) (hy : y.val = k) (hk : k < ty.numBits) :
    (x >>> y : Result (IScalar ty)) ⦃ z => z.val = x.val / 2 ^ k ⦄ :=
  spec_mono (IScalar.ShiftRight_IScalar_spec x y (by omega) (by omega)) fun z hz => by
    rw [hz.1, show IScalar.toNat y = k by simp [IScalar.toNat, hy], Int.shiftRight_eq_div_pow]; norm_cast
theorem add64 {x y : I64} (h : (x.val + y.val).natAbs < 2 ^ 63) : (x + y : Result I64) ⦃ z => z.val = x.val + y.val ⦄ :=
  I64.add_spec (by scalar_tac) (by scalar_tac)
theorem sub64 {x y : I64} (h : (x.val - y.val).natAbs < 2 ^ 63) : (x - y : Result I64) ⦃ z => z.val = x.val - y.val ⦄ :=
  I64.sub_spec (by scalar_tac) (by scalar_tac)
theorem mul64 {x y : I64} (h : (x.val * y.val).natAbs < 2 ^ 63) : (x * y : Result I64) ⦃ z => z.val = x.val * y.val ⦄ :=
  I64.mul_spec (by scalar_tac) (by scalar_tac)
theorem mul128 {x y : I128} (h : (x.val * y.val).natAbs < 2 ^ 127) : (x * y : Result I128) ⦃ z => z.val = x.val * y.val ⦄ :=
  I128.mul_spec (by scalar_tac) (by scalar_tac)

theorem normalise_spec (g : Array I64 128#usize) (nom : U64) (h0 : 0 < nom.val) {G : ℕ} (hG : G * (2 ^ 88 / nom.val) ≤ 2 ^ 90)
    (hg : ∀ m < 128, (val128 g m).natAbs ≤ G) : keycheck.normalise g nom ⦃ r => ∀ m < 128,
      val128 r m = val128 g m * (2 ^ 88 / nom.val) / 2 ^ 48 ∧ (val128 r m).natAbs ≤ 2 ^ 42 ⦄ := by
  unfold keycheck.normalise keycheck.normalise_loop
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun a ⟨ha, _⟩ => ?_
  have ha : a.val = 2 ^ 88 := ha.trans (by decide)
  simp only [bind_tc_ok, Std.lift]
  have hn : (UScalar.hcast .I128 nom).val = nom.val := by
    rw [UScalar.hcast_val_eq]; show Int.bmod _ (2 ^ 128) = _; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
  obtain ⟨u, e, hu⟩ := IScalar.div_spec (x := a) (y := UScalar.hcast .I128 nom) (by omega) (by omega)
  have hu : u.val = ((2 ^ 88 / nom.val : ℕ) : ℤ) := by
    rw [hu, ha, hn, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; norm_cast
  rw [e]; simp only [bind_tc_ok]
  rw [show (2 ^ 88 / nom.val : ℤ) = u.val by rw [hu]; norm_cast]
  refine range_loop _ 128 (fun i (x : Array I64 128#usize) => ∀ m < 128, if m < i then
    val128 x m = val128 g m * u.val / 2 ^ 48 ∧ (val128 x m).natAbs ≤ 2 ^ 42 else val128 x m = val128 g m)
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h3
    unfold keycheck.normalise_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (index128 o i hi) fun b hb => ?_
    have h4 := h3 i.val hi
    rw [if_neg (lt_irrefl _)] at h4
    have hc : (IScalar.cast .I128 b).val = val128 g i.val := by rw [cast_64_128, hb, h4]
    have hm : ((IScalar.cast .I128 b).val * u.val).natAbs ≤ 2 ^ 90 := by
      rw [Int.natAbs_mul, hu, hc, Int.natAbs_natCast]; exact (Nat.mul_le_mul_right _ (hg _ hi)).trans hG
    refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun c hc' => ?_
    refine spec_bind (shr_val c _ 48 rfl (by decide)) fun d hd => ?_
    have hd' : d.val.natAbs ≤ 2 ^ 42 := by omega
    refine spec_bind (Array.update_spec o i _ (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨_, rfl, fun m hm => ?_⟩
    rw [h1, val128_set _ _ _ hi, cast_128_64 d (by omega)]
    by_cases q : m = i.val
    · subst q
      rw [if_pos (Nat.lt_succ_self _), if_pos rfl]
      exact ⟨by rw [hd, hc', hc], hd'⟩
    · have := h3 m hm
      rw [if_neg q]; split_ifs at this ⊢ <;> first | exact this | omega
  · intro it o e h3
    unfold keycheck.normalise_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun m hm => by have := h3 m hm; rwa [if_pos hm] at this⟩

theorem rest_spec (un : Array I64 128#usize) (lam : I64) (l : ℕ) (hl : lam.val = l) (hl' : l ≤ 64)
    (hg : ∀ m < 128, (val128 un m).natAbs ≤ 2 ^ 42) : keycheck.rest un lam ⦃ r =>
      r.1.val = ∑ m ∈ range 128, val128 un m ^ 2 - val128 un 0 ^ 2 ∧ 0 ≤ r.1.val ∧ r.1.val ≤ 128 * 2 ^ 84 ∧
      ∀ m < 128, (val128 r.2 m).natAbs ≤ 2 ^ 50 ∧ (m ≠ 0 → val128 r.2 m = l * val128 un m / 2 ^ 10) ⦄ := by
  unfold keycheck.rest keycheck.rest_loop
  refine range_loop _ 128 (fun i (x : Array I64 128#usize × I128) => 0 < i ∧
    x.2.val = ∑ m ∈ range i, val128 un m ^ 2 - val128 un 0 ^ 2 ∧ 0 ≤ x.2.val ∧ x.2.val ≤ i * 2 ^ 84 ∧
    ∀ m < 128, if 0 < m ∧ m < i then (val128 x.1 m).natAbs ≤ 2 ^ 50 ∧ val128 x.1 m = l * val128 un m / 2 ^ 10
      else val128 x.1 m = val128 un m) _ _ _ (by simp) (by simp)
    (by exact ⟨by simp, by simp, by simp, by simp, fun m _ => by rw [if_neg (by simp; omega)]⟩) ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi e ⟨h0, h1, h2, h2', h3⟩
    unfold keycheck.rest_loop.body
    dsimp only at h1 h2 h2' h3 ⊢; rw [e]; simp only [bind_tc_ok, Std.lift]
    have h4 := h3 i.val hi
    have h5 := hg i.val hi
    rw [if_neg (by omega)] at h4
    refine spec_bind (index128 o i hi) fun a ha => spec_bind (index128 o i hi) fun b hb => ?_
    have hq : (IScalar.cast .I128 a).val * (IScalar.cast .I128 b).val = val128 un i.val ^ 2 := by
      rw [cast_64_128, cast_64_128, ha, hb, h4, sq]
    have q0 := sq_nonneg (val128 un i.val)
    have q1 : val128 un i.val ^ 2 ≤ 2 ^ 84 := (sq_le_sq' (b := 2 ^ 42) (by omega) (by omega)).trans (by norm_num)
    refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun c hc => ?_
    refine spec_bind (I128.add_spec (by scalar_tac) (by scalar_tac)) fun s1 hs => spec_bind (index128 o i hi) fun d hd => ?_
    have hm : (lam.val * d.val).natAbs ≤ 64 * 2 ^ 42 := by
      rw [Int.natAbs_mul, hl, hd, h4, Int.natAbs_natCast]; exact Nat.mul_le_mul hl' h5
    refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun f hf => ?_
    refine spec_bind (shr_val f _ 10 rfl (by decide)) fun k hk => ?_
    refine spec_bind (Array.update_spec o i _ (by simpa using hi)) fun o1 h6 => (spec_ok _).2
      ⟨_, rfl, by omega, ?_, by dsimp only; omega, by dsimp only; push_cast; omega, fun m hm => ?_⟩
    · dsimp only; rw [hs, hc, hq, h1, sum_range_succ]; ring
    · dsimp only
      rw [h6, val128_set _ _ _ hi]
      by_cases q : m = i.val
      · subst q
        rw [if_pos (by omega), if_pos rfl]
        exact ⟨by omega, by rw [hk, hf, hl, hd, h4]⟩
      · have := h3 m hm
        rw [if_neg q]; split_ifs at this ⊢ <;> first | exact this | omega
  · rintro it ⟨o, s⟩ e ⟨-, h1, h2, h2', h3⟩
    unfold keycheck.rest_loop.body
    dsimp only at h1 h2 h2' h3 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, h2', fun m hm => ?_⟩
    have := h3 m hm
    have := hg m hm
    dsimp only
    split_ifs at * <;> omega

theorem all_vec {n : ℕ} (v : List Poly) (P : ℤ → Prop) :
    (∀ l < n, ∀ k, P (pz v[l]! k)) ↔ ∀ i, P (vz n v i) :=
  ⟨fun h i => h _ i.divNat.isLt i.modNat, fun h l hl k => by rw [← part_vz n v ⟨l, hl⟩]; exact h _⟩
theorem sum_corr {n T : ℕ} (v : List Poly) (h : ∀ l < n, ∀ k, Inside T (pz v[l]! k)) (m : Fin 128) :
    ∑ l ∈ range n, corr (clip T (pz v[l]!)) m =
      ∑ l, times (part (vz n v) l) (conj (part (vz n v) l)) (m.castLE (by decide)) := by
  rw [← Fin.sum_univ_eq_sum_range fun l => corr (clip T (pz v[l]!)) m]
  refine sum_congr rfl fun l _ => ?_
  rw [part_vz, clip_eq (h l l.isLt), corr]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
end Key
open Key

/-- The normalised autocorrelation, where all values are in range. -/
theorem autocorrelation_spec (nb : U32) (nom : U64) (t1 : nb.val ≤ 9) (t2 : 0 < nom.val)
    (t4 : 5888 * 4 ^ nb.val * (2 ^ 88 / nom.val) ≤ 2 ^ 90) (N : arith.Pair) (hN : Sized N) :
    keycheck.autocorrelation nb nom N (Array.repeat 128#usize 0#i64) ⦃ r =>
      (0 ≤ r.1.val ↔ (∀ i, -2 ^ nb.val ≤ (pair N).1 i ∧ (pair N).1 i < 2 ^ nb.val) ∧
        ∀ i, -2 ^ nb.val ≤ (pair N).2 i ∧ (pair N).2 i < 2 ^ nb.val) ∧ (∀ m < 128, (val128 r.2 m).natAbs ≤ 2 ^ 42) ∧
      (0 ≤ r.1.val → (Vector.ofFn fun m : Fin 128 => gram (pair N) (m.castLE (by decide)) * (2 ^ 88 / nom.val) / 2 ^ 48) = vec128 r.2) ⦄ := by
  have hT : 2 ^ nb.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) t1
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
  have hC : 256 * T * T ≤ 2 ^ 26 := by nlinarith
  refine spec_bind (gram_vec (M := 7) (by simp) N.one hN.1 top T ht hT 1#i64 1 rfl (by omega) _ (G := 0) (by omega) fun m hm => by simp [z0 m hm]) ?_
  rintro ⟨o1, g1⟩ ⟨ho1, hg1⟩
  dsimp only at ho1 hg1 ⊢
  refine spec_bind (gram_vec (M := 8) (by simp) N.two hN.2 top T ht hT 2#i64 2 rfl (by omega) g1 (by omega) fun m hm => (hg1 m hm).2) ?_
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

/-- The key check of ML-DSA-87 is the model's, on all values of the share. -/
theorem key_check_spec (level : params.Level) (hlv : Is87 level) (nb : U32) (nom : U64) (lam off : I64) (l : ℕ) (hl : lam.val = l)
    (h : Tame nb.val nom.val l off.val) (N : arith.Pair) (hN : Sized N) :
    keycheck.key_check level nb nom lam off N ⦃ r => r = keyCheck nb.val nom.val l off.val (pair N) ⦄ := by
  obtain ⟨t1, t2, -, t4, t5, t6⟩ := h
  unfold keycheck.key_check keycheck.ONE
  refine spec_bind (autocorrelation_spec nb nom t1 t2 t4 N hN) ?_
  rintro ⟨out, g3⟩ ⟨hin, hg3, hun⟩
  dsimp only at hin hg3 hun ⊢
  simp only [bind_tc_ok, Std.lift]
  have htau : (UScalar.hcast .I64 level.tau).val = 60 := by
    rw [UScalar.hcast_val_eq, hlv.tau]; rfl
  generalize UScalar.hcast .I64 level.tau = tau at htau ⊢
  refine spec_bind (index128 g3 _ (by simp)) fun a ha => ?_
  have ha : a.val = val128 g3 0 := ha
  have b0 := hg3 0 (by omega)
  refine spec_bind (mul64 (by rw [htau]; omega)) fun b hb => spec_bind (shr_val b _ 10 rfl (by decide)) fun c hc => ?_
  have hb : b.val = 60 * a.val := by rw [hb, htau]
  refine spec_bind (add64 (by show (c.val + 1).natAbs < _; omega)) fun mean hmean => ?_
  have hmean : mean.val = 60 * val128 g3 0 / 2 ^ 10 + 1 := by rw [hmean, hc, hb, ha]; rfl
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by simp) (by simp)) fun one ⟨h1, _⟩ => ?_
  have h1 : one.val = 2 ^ 30 := h1.trans (by decide)
  refine spec_bind (mul64 (by rw [hlv.cap]; omega)) fun d hd => ?_
  have hd : d.val = 5 * 2 ^ 30 := by rw [hd, h1, hlv.cap]
  refine spec_bind (sub64 (by omega)) fun e he => ?_
  have hroom : (IScalar.cast .I128 e).val = 5 * 2 ^ 30 - mean.val := by rw [cast_64_128, he, hd]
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
  have h10 : i10.val = 417720 := by rw [h10, hlv.spread]; rfl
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
/-- At a row of the tables, with the row's integers. -/
theorem key_check_row {ρ : Row} (hρ : ρ ∈ allowed) (level : params.Level) (hlv : Is87 level) (nb : U32) (nom : U64) (lam off : I64)
    (h1 : nb.val = ρ.nb) (h2 : nom.val = ρ.nom) (h3 : lam.val = ρ.tilt) (h4 : off.val = ρ.off) (N : arith.Pair) (hN : Sized N) :
    keycheck.key_check level nb nom lam off N ⦃ r => r = keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (pair N) ⦄ := by
  have := key_check_spec level hlv nb nom lam off ρ.tilt h3 (by rw [h1, h2, h4]; exact (rows_tame ρ hρ).1) N hN
  rwa [h1, h2, h4] at this
end Rime.Mldsa87.MaskedForm.Tie
