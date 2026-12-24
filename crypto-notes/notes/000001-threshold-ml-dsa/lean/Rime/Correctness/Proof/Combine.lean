import Rime.Correctness.Statement
import Common.Tools.Rounding
import Common.Tools.Encoding
import Fips204.Proof.Model
import Fips204.Proof.RoundTrips
import Fips204.Proof.Claims
/-! # Combine: its condition in numbers, and the bytes of its signature -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Shared.Games

/-! ## The range of a hint -/
theorem gap_spec (a : ZMod 16) (v : Fq) : -4190208 ≤ gap a v ∧ gap a v ≤ 4190208 ∧
    (gap a v = v.val - 523776 * a.val ∨ gap a v = v.val - 523776 * a.val - 8380417 ∨ gap a v = v.val - 523776 * a.val + 8380417) := by
  have r : gap a v * 2 ∈ Set.Ioc (-(q : ℤ)) q := ZMod.valMinAbs_mem_Ioc _
  have e : ((gap a v : ℤ) : Fq) = ((v.val - 523776 * a.val : ℤ) : Fq) := by rw [gap, ZMod.coe_valMinAbs]; push_cast; simp
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 e
  have hv : v.val < 8380417 := ZMod.val_lt v
  have ha : a.val < 16 := ZMod.val_lt a
  simp only [q, Set.mem_Ioc, Nat.cast_ofNat] at r d
  omega
theorem gap_eq {a : ZMod 16} {v : Fq} {e : ℤ} (h : v = 523776 * (a.val : Fq) + e) (l : -4190208 ≤ e) (u : e ≤ 4190208) : gap a v = e :=
  (ZMod.valMinAbs_spec _ _).2 ⟨by rw [h]; ring, by simp only [q, Set.mem_Ioc, Nat.cast_ofNat]; omega⟩
theorem cast_eq (j : ℤ) (a : ZMod 16) : (j : ZMod 16) = a ↔ j % 16 = a.val := by
  rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
theorem val_ends (a : ZMod 16) : (a = 0 ↔ a.val = 0) ∧ (a = 15 ↔ a.val = 15) := by revert a; decide
theorem near_iff (a : ZMod 16) (v : Fq) : useHint false v = a ↔ Near a v := by
  have g := gap_spec a v
  have d := decompose_cases v
  have hv : v.val < 8380417 := ZMod.val_lt v
  have ha : a.val < 16 := ZMod.val_lt a
  simp only [useHint_form, Bool.false_eq_true, if_false, cast_eq, Near, (val_ends a).1]
  split_ifs <;> omega
theorem reach_iff (a : ZMod 16) (v : Fq) : useHint (decide (useHint false v ≠ a)) v = a ↔ Reach a v := by
  have g := gap_spec a v
  have d := decompose_cases v
  have hv : v.val < 8380417 := ZMod.val_lt v
  have ha : a.val < 16 := ZMod.val_lt a
  have plus (j : ℤ) : (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by push_cast; rfl
  have minus (j : ℤ) : (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by push_cast; rfl
  by_cases h : useHint false v = a
  · rw [decide_eq_false (not_not.2 h)]
    refine iff_of_true h ?_
    have := (near_iff a v).1 h
    simp only [Near, Reach] at this ⊢
    split_ifs at this ⊢ <;> omega
  · rw [decide_eq_true h]
    simp only [useHint_form, Bool.false_eq_true, if_false, cast_eq] at h
    simp only [useHint_form, if_true, plus, minus, Reach, (val_ends a).1, (val_ends a).2]
    split_ifs <;> rw [cast_eq] <;> omega

/-! ## Combine -/
theorem combine_eq (A t w1 ct c z) : combine A t w1 ct c z = if Fits z w1 (A.app z - scale c (scaleUp (high t))) then
    some ⟨ct, z, fun i => useHint false ((A.app z - scale c (scaleUp (high t))) i) ≠ w1 i⟩ else none := by
  have e (r : Vec 6 Fq) (i : Fin (6 * 256)) : (Vector.ofFn r)[i] = r i := by simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  unfold combine
  simp only [e]
  refine if_congr (and_congr Iff.rfl (and_congr (forall_congr' fun i => reach_iff _ _) ?_)) rfl rfl
  simp only [decide_eq_true_eq, ne_eq, near_iff]
  rfl
theorem combine_some {A t w1 ct c z σ} (h : combine A t w1 ct c z = some σ) : σ.ct = ct ∧ σ.z = z ∧ size (centred z) < 524288 - 196 ∧
    (fun i => useHint (σ.h i) ((A.app z - scale c (scaleUp (high t))) i)) = w1 ∧ weight σ.h ≤ 55 := by
  rw [combine_eq] at h
  generalize A.app z - scale c (scaleUp (high t)) = v at h ⊢
  obtain ⟨f, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj h
  refine ⟨rfl, rfl, f.1, funext fun i => (reach_iff _ _).2 (f.2.1 i), le_trans (le_of_eq ?_) f.2.2⟩
  exact congrArg card (filter_congr fun i _ => by rw [decide_eq_true_eq, ne_eq, near_iff])

/-! ## Bytes -/
section
open Fips204
theorem toVec_polys {n : ℕ} {α : Type} (v : Vec n α) : toVec (polys v) = v := funext fun i => by
  simp only [toVec, polys, Fin.getElem_fin, Vector.getElem_ofFn]; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem number_drop : ∀ (y : Bytes) (a : ℕ), Pack.number (y.drop a) = Pack.number y / 2 ^ (8 * a)
  | _, 0 => by simp
  | [], _ + 1 => by simp
  | x :: y, a + 1 => by
    rw [List.drop_succ_cons, number_drop y a, Pack.number_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul]
    congr 1; have := x.isLt; omega
theorem number_take : ∀ (y : Bytes) (n : ℕ), Pack.number (y.take n) = Pack.number y % 2 ^ (8 * n)
  | _, 0 => by simp [Nat.mod_one]
  | [], _ + 1 => by simp
  | x :: y, n + 1 => by
    rw [List.take_succ_cons, Pack.number_cons, number_take y n, Pack.number_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _), Nat.mod_mul]
    have := x.isLt
    congr 1
    · omega
    · congr 2; omega
theorem cut_field (M a n c : ℕ) (h : a + c ≤ n) : M % 2 ^ n / 2 ^ a % 2 ^ c = M / 2 ^ a % 2 ^ c := Nat.eq_of_testBit_eq fun i => by
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases l : i < c <;> simp [l]; omega
/-- What sigDecode of the standard reads, the game's decoder reads too. -/
theorem strong_decode {sig ct z h} (l : sig.length = 3309) (e : sigDecode ml65 sig = (ct, z, some h)) :
    Strong.sigDecode sig = some (toSig ct z h) := by
  simp only [sigDecode, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have m : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by decide +kernel
  have p : Fips204.part sig (ml65.lambda / 4 + 32 * (1 + bitlen (ml65.gamma1 - 1)) * ml65.l) (ml65.omega + ml65.k) = sig.drop 3248 := by
    rw [m]; exact List.take_of_length_le (by show (sig.drop 3248).length ≤ 61; simp [l])
  rw [p] at e3
  obtain ⟨H, t⟩ := (hintBitUnpack_eq_some _ h).1 e3
  have u : Strong.unpackH true true (sig.drop 3248) = some (toVec h) := by
    refine (if_pos ⟨H.1, fun _ => H.2.1, fun _ => H.2.2⟩).trans (congrArg some (funext fun c => ?_))
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine Iff.trans ?_ (t c.divNat c.modNat).symm
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => Fin.ext_iff.symm
  rw [Strong.sigDecode_form, if_pos l, u, Option.map_some, toSig, ← e1, ← e2]
  refine congrArg some (congrArg₂ (Sig.mk · · _) rfl (funext fun i => ?_))
  have g : bitlen (ml65.gamma1 - 1 + ml65.gamma1) = 20 := by decide +kernel
  have k := i.modNat.isLt
  have d := i.divNat.isLt
  have v : i.val = 256 * i.divNat.val + i.modNat.val := by simp [Nat.div_add_mod]
  show _ = (((Vector.ofFn _)[i.divNat][i.modNat] : ℤ) : Fq)
  rw [Fin.getElem_fin (Vector.ofFn _), Vector.getElem_ofFn, bitUnpack_get, g, m, Fips204.part, number_take, number_drop,
    cut_field _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  show (524288 : Fq) - ((Pack.number ((sig.drop 48).take 3200) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ) : Fq) = _
  rw [number_take, number_drop, cut_field _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 8 * 48 + 20 * i.val = 8 * (ml65.lambda / 4 + 640 * i.divNat.val) + 20 * i.modNat.val by
      show _ = 8 * (48 + _) + _; omega]
  push_cast; rfl
theorem toSig_polys (s : Sig) : toSig s.ct (polys (centred s.z)) (polys s.h) = s := by
  rw [toSig, toVec_polys, toVec_polys, show Common.modq (centred s.z) = s.z from funext fun i => ZMod.coe_valMinAbs _]
theorem decode_bytes {s : Sig} (c : s.ct.length = 48) (z : size (centred s.z) < 524288 - 196) (h : Common.weight s.h ≤ 55) :
    (bytes s).length = 3309 ∧ sigDecode ml65 (bytes s) = (s.ct, polys (centred s.z), some (polys s.h)) := by
  have w : Within (-ml65.gamma1) ml65.gamma1 (polys (centred s.z)) := fun i j => by
    have a : (centred s.z (finProdFinEquiv (i, j))).natAbs ≤ size (centred s.z) :=
      le_sup (f := fun i => (centred s.z i).natAbs) (mem_univ _)
    have g : ml65.gamma1 = 524288 := rfl
    simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    constructor <;> omega
  have n : Fips204.weight (polys s.h) ≤ ml65.omega := by rw [← weight_toVec, toVec_polys]; exact h
  exact (roundTrips_hold ml65 (.inr (.inl rfl))).2.2 s.ct _ _ c w n
/-- A challenge with 49 nonzero places comes from a run of SampleInBall that ends within 256 bytes. -/
theorem ball_ends (F : Xof) {b : Bound} (hb : b.ball = 256) (ct : Bytes) (h : #{k | Common.sampleInBall (F.out ct) k ≠ 0} = 49) :
    (Fips204.sampleInBall ml65 F b ct).isSome := by
  have same (k : Fin 256) : Common.sampleInBall (F.out ct) k = (ballAfter 49 (F.H ct) 256).1 k := by
    have l : (List.ofFn (F.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (F.H ct) :=
      List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
        fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Xof.out, one_mul]
    unfold Common.sampleInBall ballAfter
    rw [l]
    generalize (List.range' 8 (256 - 8)).map (F.H ct) = L
    refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 207) L).1 k) ?_
    funext ⟨c, i⟩ j
    unfold ballStep
    by_cases h : i < 256 ∧ j.val ≤ i
    · have e2 : F.out ct (Fin.ofNat 256 ((i - 207) / 8)) = F.H ct ((i - (256 - 49)) / 8) :=
        congrArg (F.H ct) (Nat.mod_eq_of_lt (by omega))
      simp only [if_pos h, e2]
    · simp only [h, if_false]
  have w : (∀ k, ((ballAfter 49 (F.H ct) 256).1 k).natAbs ≤ 1) ∧
      ∑ k ∈ range 256, ((ballAfter 49 (F.H ct) 256).1 k).natAbs + (256 - 49) = (ballAfter 49 (F.H ct) 256).2 := by
    unfold ballAfter
    generalize (List.range' 8 (256 - 8)).map (F.H ct) = L
    exact ballStep_weight 49 (F.H ct) L (fun _ => 0, 256 - 49) (by simp) (by simp) (by simp)
  have iff := sampleInBall_eq_some (p := ml65) (X := F) (b := b) (show 49 ≤ 64 by omega) ct
  rw [show ml65.tau = 49 from rfl, hb] at iff
  simp only [same] at h
  generalize ballAfter 49 (F.H ct) 256 = s at w iff h
  have sum : ∑ k ∈ range 256, (s.1 k).natAbs = 49 := by
    rw [← Fin.sum_univ_eq_sum_range fun k => (s.1 k).natAbs, ← h, card_filter]
    refine sum_congr rfl fun k _ => ?_
    have := w.1 k
    split_ifs with c <;> omega
  rw [(iff (Vector.ofFn fun k => s.1 k)).2 ⟨by omega, fun k => Vector.getElem_ofFn ..⟩]; rfl
theorem toPK_encode (k : PK) {B : Vector (Vector Rq 5) 6} (h : toMat B = k.A) : toPK k.encode B = k := by
  obtain ⟨h1, h2⟩ := PK.encode_inj (encode_toPK k.length_encode B)
  obtain ⟨r, A, t⟩ := k
  exact congr (congr (congrArg PK.mk h1) h) h2
/-- Verify of the standard accepts the bytes of a signature that the algebraic verifier accepts, if its challenge is full. -/
theorem verify_bytes (F : Xof) (b : Bound) (k : PK) (ctx msg : Bytes) (s : Sig) {B} (short : ctx.length < 256) (hb : 256 ≤ b.ball)
    (hB : B ∈ Fips204.expandA ml65 F b (List.ofFn k.rho)) (hA : toMat B = k.A) (c : s.ct.length = 48)
    (z : size (centred s.z) < 524288 - 196) (h : Common.weight s.h ≤ 55) (full : #{k | Common.sampleInBall (F.out s.ct) k ≠ 0} = 49)
    (acc : fixed F.out (accepts (call : Bytes → P Out) 55 k (format ctx msg) s) = PMF.pure True) :
    Fips204.verify ml65 F b k.encode msg (bytes s) ctx = some (some true) := by
  obtain ⟨l, d⟩ := decode_bytes c z h
  have rho : (pkDecode ml65 k.encode).1 = List.ofFn k.rho := by rw [← rho_toPK k.length_encode B, toPK_encode k hA]
  have v := (agrees F { b with ball := 256 } k.encode (format ctx msg) (bytes s) B le_rfl k.length_encode (by rw [rho]; exact hB)
    (by rw [d]; exact ball_ends F rfl _ full)).2 ⟨l, _, _, _, d, by rw [toPK_encode k hA, toSig_polys]; exact acc⟩
  refine (monotone ml65 F k.encode msg (bytes s) ctx []).2.2.1 { b with ball := 256 } b ⟨hb, le_rfl, le_rfl, le_rfl⟩ _ ?_
  show Fips204.verify ml65 F _ _ _ _ _ = _
  rw [Fips204.verify, if_neg (by omega), show integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ msg = format ctx msg by
    simp [integerToBytes, format], v]
  rfl
end
end Rime.Correctness
