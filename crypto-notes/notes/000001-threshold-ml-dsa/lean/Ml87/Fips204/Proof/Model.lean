import Ml87.Fips204.Statement.Model
import Ml87.Fips204.Proof.Interface
import Ml87.Fips204.Proof.Succeeds
import Common.Threshold.Proof.Fixed
-- A copy of `Fips204.Proof.Model` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The verifier on bytes and the verifier of the games agree at ML-DSA-87 -/
namespace Fips204
open Finset Function
open Common (fixed accepts call P Out)

variable {X : Xof} {b : Bound}

theorem toVec_eq {n : ℕ} {α : Type} (v : Vector (Vector α 256) n) : toVec v = flat v := rfl

/-- An answer of the games' hash, cut to m bytes, is the standard's H to m bytes. -/
theorem take_out (y : Bytes) {m : ℕ} (hm : m ≤ 256) : Common.take m (X.out y) = X.h y m := by
  unfold Common.take Xof.h
  refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_ofFn, Xof.out]

/-- Where the standard's SampleInBall ends within 256 bytes, the games' SampleInBall on the first 256 bytes gives the same. -/
theorem ball_out (hb : b.ball ≤ 256) {ct : Bytes} {c : R} (e : sampleInBall ml87 X b ct = some c) :
    Common.sampleInBall (X.out ct) = c.get := by
  have e' := sampleInBall_keeps (p := ml87) (X := X) ct b { b with ball := 256 } ⟨hb, le_rfl, le_rfl, le_rfl⟩ c e
  funext k
  refine Eq.trans ?_ (((sampleInBall_eq_some (by decide) ct c).1 e').2 k).symm
  have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Xof.out, one_mul]
  unfold Common.sampleInBall ballAfter
  rw [l]
  generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
  refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - ml87.tau) L).1 k) ?_
  funext ⟨c, i⟩ j
  unfold ballStep
  by_cases h : i < 256 ∧ j.val ≤ i
  · have e2 : X.out ct (Fin.ofNat 256 ((i - 196) / 8)) = X.H ct ((i - (256 - ml87.tau)) / 8) :=
      congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
    simp only [if_pos h, e2]
  · simp only [h, if_false]

/-- The coefficients of t1 that pkDecode gives lie in [0, 1024). -/
theorem t1_range (pk : Bytes) (i : Fin 8) (j : Fin 256) :
    0 ≤ (pkDecode ml87 pk).2[i][j] ∧ (pkDecode ml87 pk).2[i][j] < 1024 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (pkDecode ml87 pk).2[i][j] = ((N % 2 ^ bitlen (2 ^ (bitlen (q - 1) - d) - 1) : ℕ) : ℤ) :=
    ⟨_, by simp only [pkDecode, Fin.getElem_fin, Vector.getElem_ofFn]; exact simpleBitUnpack_get _ _ j⟩
  rw [hN, bitlens.2.1]
  have := Nat.mod_lt N (show 0 < 2 ^ 10 by norm_num)
  constructor <;> omega

theorem rho_toPK {pk : Bytes} (hpk : pk.length = 2592) (A : Vector (Vector Rq 7) 8) :
    List.ofFn (toPK pk A).rho = (pkDecode ml87 pk).1 := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp only [List.length_ofFn, pkDecode, part, List.drop_zero, List.length_take, hpk]; rfl
  · simp only [List.getElem_ofFn, toPK, pkDecode, part, List.drop_zero, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn] at h1; omega)]

theorem t1_toPK (pk : Bytes) (A : Vector (Vector Rq 7) 8) :
    Common.bitPack 10 (fun i => ((toPK pk A).t1 i).val) =
      (pkDecode ml87 pk).2.toList.flatMap fun w => simpleBitPack w (2 ^ (bitlen (q - 1) - d) - 1) := by
  have ten : bitlen (2 ^ (bitlen (q - 1) - d) - 1) = 10 := bitlens.2.1
  let v : Common.Vec 8 ℕ := fun i => (toVec (pkDecode ml87 pk).2 i).toNat
  have hv : ∀ i, v i < 2 ^ 10 := fun i => by
    have := t1_range pk i.divNat i.modNat
    simp only [v, toVec]; omega
  have row : ∀ w ∈ (pkDecode ml87 pk).2.toList, simpleBitPack w (2 ^ (bitlen (q - 1) - d) - 1) =
      Common.bitPack 10 fun j : Fin 256 => w[j].toNat := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    have hi' : i < 8 := by simpa using hi
    rw [simpleBitPack_eq _ _ fun j => ?_, ten]
    have := t1_range pk ⟨i, hi'⟩ j
    rw [ten]; simp only [Vector.getElem_toList, Fin.getElem_fin] at this ⊢; omega
  have e1 : (fun i => ((toPK pk A).t1 i).val) = v := funext fun i => by
    have := t1_range pk i.divNat i.modNat
    simp only [toPK, v, toVec, Fin.val_ofNat]; omega
  rw [List.flatMap_congr row, e1, ← flatMap_bitPack 10 v hv]
  have : (pkDecode ml87 pk).2.toList = List.ofFn fun i : Fin 8 => (pkDecode ml87 pk).2[i] :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_ofFn, Vector.getElem_toList, Fin.getElem_fin]
  rw [this, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => congrArg _ (funext fun j => ?_)
  simp only [Ntt.elt, v, toVec]
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [h.1, h.2]

/-- The games' encoding of the key is the key's bytes. -/
theorem encode_toPK {pk : Bytes} (hpk : pk.length = 2592) (A : Vector (Vector Rq 7) 8) : (toPK pk A).encode = pk := by
  have e := pkEncode_pkDecode (p := ml87) (.inr (.inr rfl)) pk hpk
  rw [Common.PK.encode_form, rho_toPK hpk, t1_toPK]
  exact (pkEncode_form ..).symm.trans e

/-! ## The products, the hint and the norm -/

theorem app_toMat (A : Vector (Vector Rq 7) 8) (z : Vector R 7) :
    (toMat A).app (Common.modq (toVec z)) = toVec (matrixVector (untransform A) (modq z)) := by
  rw [toVec_eq, toVec_eq, ← flat_modq, flat_matrixVector]
  funext x
  simp only [Common.Mat.app]
  refine sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j x.modNat) (funext fun k => ?_)
  simp only [toMat, untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]

theorem natCast_toNat {x : ℤ} (hx : 0 ≤ x) : ((x.toNat : ℕ) : Fq) = (x : Fq) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hx]

theorem scale_toPK {pk : Bytes} (A : Vector (Vector Rq 7) 8) (c : R) :
    Common.scale c.get (fun i => (((toPK pk A).t1 i).val * 2 ^ 13 : Fq)) =
      toVec ((modq ((pkDecode ml87 pk).2.map (·.map (· * 2 ^ d)))).map (ringProduct (toRq c))) := by
  rw [← scalar_intt, toVec_eq, scaled]
  congr 1
  funext i
  have := t1_range pk i.divNat i.modNat
  simp only [Fin.getElem_fin] at this
  simp only [toPK, toVec, flat, modq, toRq, Fin.getElem_fin, Vector.getElem_map, Fin.val_ofNat, d]
  rw [Nat.mod_eq_of_lt (by omega), natCast_toNat this.1]
  push_cast; ring

theorem toVec_sub {n : ℕ} (v w : Vector Rq n) : toVec (sub v w) = toVec v - toVec w := flat_sub v w

theorem w1Encode_toVec (h : Vector R2 8) (W : Vector Rq 8) :
    w1Encode ml87 (Vector.zipWith (Vector.zipWith (useHint ml87)) h W) =
      Common.w1Encode fun i => Common.useHint (toVec h i) (toVec W i) := by
  have f : (q - 1) / (2 * ml87.gamma2) - 1 = 15 := rfl
  have f4 : bitlen 15 = 4 := bitlens.2.2.2.2.2.2.2.2.2.1
  rw [w1Encode, f, Common.w1Encode_form, ← flatMap_bitPack 4 _ fun _ => ZMod.val_lt _,
    ← Vector.ofFn_getElem (xs := Vector.zipWith _ h W), Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have g (j : Fin 256) : (Vector.zipWith (Vector.zipWith (useHint ml87)) h W)[i.val][j].toNat =
      (Common.useHint h[i][j] W[i][j]).val := by
    simp only [Fin.getElem_fin, Vector.getElem_zipWith, useHint_eq (p := ml87) rfl, Int.toNat_natCast]
  rw [simpleBitPack_eq _ _ fun j => by rw [g, f4]; exact ZMod.val_lt _, f4]
  refine congrArg _ (funext fun j => (g j).trans ?_)
  have eh := congrFun (elt_flat h i) j; have eW := congrFun (elt_flat W i) j
  simp only [Ntt.elt] at eh eW ⊢
  rw [← toVec_eq] at eh eW
  rw [eh, eW]; rfl

theorem size_toVec {z : Vector R 7} (hz : Within (-ml87.gamma1) ml87.gamma1 z) :
    Common.size (Common.centred (Common.modq (toVec z))) = norm z := by
  rw [toVec_eq, ← flat_modq, ← flat_centre, centre_modq z fun i j => by
    have := hz i j; have : ml87.gamma1 = 524288 := rfl; constructor <;> omega, norm_eq_size]

theorem weight_toVec (h : Vector R2 8) : Common.weight (toVec h) = weight h := by
  rw [weight_eq_card, Common.weight]
  refine Finset.card_equiv finProdFinEquiv.symm fun x => ?_
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  rfl

/-! ## The games' verifier at fixed hashes -/

theorem fixed_accepts (k : Common.PK) (M : Bytes) (s : Common.Sig) :
    fixed X.out (Common.accepts (call : Bytes → P Out) 75 k M s) = PMF.pure ((Common.size (Common.centred s.z) < 524288 - 120 ∧
      s.ct = Common.take 64 (X.out (Common.take 64 (X.out (Common.take 64 (X.out k.encode) ++ M)) ++ Common.w1Encode
        fun i => Common.useHint (s.h i) ((k.A.app s.z - Common.scale (Common.sampleInBall (X.out s.ct))
          fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ Common.weight s.h ≤ 75) := rfl

theorem pure_eq_true {P : Prop} : (PMF.pure P = PMF.pure True) ↔ P := by
  constructor
  · intro e
    have h := congrArg (fun μ : PMF Prop => μ True) e
    simp only [PMF.pure_apply] at h
    by_contra hP
    have : ¬ (True = P) := fun t => hP (t ▸ trivial : P)
    simp [this] at h
  · intro hP; rw [eq_true hP]

theorem agrees : Agrees := by
  intro X b pk M sig A hb hpk hA hc
  show verifyMu ml87 X b pk (X.h (X.h pk 64 ++ M) 64) sig = some true ↔ _
  rw [verifyMu_eq]
  have hl : ml87.pkLen = 2592 := rfl
  have hsl : ml87.sigLen = 4627 := rfl
  by_cases hs : sig.length = 4627
  swap
  · rw [if_pos (.inr (by omega))]; simp [hs]
  rw [if_neg (by omega)]
  rcases hd : sigDecode ml87 sig with ⟨ct, z, _ | h⟩
  · simp
  rw [hd] at hc
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hc
  simp only [Option.mem_def] at hA
  have hz : Within (-ml87.gamma1) ml87.gamma1 z := by
    have := sigDecode_z_within (p := ml87) (.inr (.inr rfl)) sig; rwa [hd] at this
  have hw : weight h ≤ 75 := by
    have e : hintBitUnpack ml87 (part sig (ml87.lambda / 4 + 32 * (1 + bitlen (ml87.gamma1 - 1)) * ml87.l)
        (ml87.omega + ml87.k)) = some h := congrArg (·.2.2) ((sigDecode_form ..).symm.trans hd)
    exact weight_le_omega e
  have key : fixed X.out (Common.accepts (call : Bytes → P Out) 75 (toPK pk A) M (toSig ct z h)) = PMF.pure True ↔
      (norm z < ml87.gamma1 - ml87.beta ∧ ct = X.h (X.h (X.h pk 64 ++ M) 64 ++ w1Encode ml87
        (Vector.zipWith (Vector.zipWith (useHint ml87)) h (approximation ml87 A z c (pkDecode ml87 pk).2))) (ml87.lambda / 4)) := by
    rw [fixed_accepts, pure_eq_true]
    have ez : (toSig ct z h).z = Common.modq (toVec z) := rfl
    have ect : (toSig ct z h).ct = ct := rfl
    have eh : (toSig ct z h).h = toVec h := rfl
    have eA : (toPK pk A).A = toMat A := rfl
    rw [ez, ect, eh, eA, size_toVec hz, weight_toVec, encode_toPK hpk, take_out _ (by norm_num : 64 ≤ 256),
      take_out _ (by norm_num : 64 ≤ 256), ball_out hb hc', app_toMat, scale_toPK, ← toVec_sub, ← w1Encode_toVec,
      take_out _ (by norm_num : 64 ≤ 256)]
    simp only [hw, and_true]
    rfl
  simp only [Option.elim_some, hA, hc', Option.bind_some, Option.some.injEq, decide_eq_true_eq]
  rw [← key]
  constructor
  · intro H; exact ⟨hs, ct, z, h, rfl, H⟩
  · rintro ⟨-, ct', z', h', e, H⟩
    obtain ⟨rfl, rfl, rfl⟩ : ct' = ct ∧ z' = z ∧ h' = h := by simpa using e.symm
    exact H
end Fips204
