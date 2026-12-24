import Rime.Mldsa87.Standard.Statement
import Fips204.Proof.Model
import Fips204.Proof.RoundTrips
import Fips204.Proof.Canonical
import Fips204.Proof.Streams
import Fips204.Witness.Main
import Common.Tools.Encoding
/-! # The games' verifier at ML-DSA-87 agrees with FIPS 204 on bytes, and Combine is sound -/
namespace Fips204.Mldsa87
open Finset Function
open Common (fixed call P Out)
open Rime.Mldsa87.Standard hiding keyOf Ends
export Rime.Mldsa87.Standard (keyOf Ends)

variable {X : Xof} {b : Bound}

/-- Where the standard's SampleInBall ends within 256 bytes, the games' SampleInBall on the first 256 bytes gives the same. -/
theorem ball_out (hb : b.ball ≤ 256) {ct : Bytes} {c : R} (e : sampleInBall ml87 X b ct = some c) :
    Rime.Mldsa87.sampleInBall (X.out ct) = c.get := by
  have e' := sampleInBall_keeps (p := ml87) (X := X) ct b { b with ball := 256 } ⟨hb, le_rfl, le_rfl, le_rfl⟩ c e
  funext k
  refine Eq.trans ?_ (((sampleInBall_eq_some (by decide) ct c).1 e').2 k).symm
  have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Xof.out, one_mul]
  unfold Rime.Mldsa87.sampleInBall ballAfter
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
    List.ofFn (keyOf pk A).rho = (pkDecode ml87 pk).1 := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp only [List.length_ofFn, pkDecode, part, List.drop_zero, List.length_take, hpk]; rfl
  · simp only [List.getElem_ofFn, keyOf, pkDecode, part, List.drop_zero, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn] at h1; omega)]

theorem t1_toPK (pk : Bytes) (A : Vector (Vector Rq 7) 8) :
    Common.bitPack 10 (fun i => ((keyOf pk A).t1 i).val) =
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
  have e1 : (fun i => ((keyOf pk A).t1 i).val) = v := funext fun i => by
    have := t1_range pk i.divNat i.modNat
    simp only [keyOf, v, toVec, Fin.val_ofNat]; omega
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
theorem encode_toPK {pk : Bytes} (hpk : pk.length = 2592) (A : Vector (Vector Rq 7) 8) : (keyOf pk A).encode = pk := by
  have e := pkEncode_pkDecode (p := ml87) (.inr (.inr rfl)) pk hpk
  rw [Rime.Mldsa87.PK.encode_form, rho_toPK hpk, t1_toPK]
  exact (pkEncode_form ..).symm.trans e

/-! ## The products, the hint and the norm -/

theorem app_toMat (pk : Bytes) (A : Vector (Vector Rq 7) 8) (z : Vector R 7) :
    (keyOf pk A).A.app (Common.modq (toVec z)) = toVec (matrixVector (untransform A) (modq z)) := by
  rw [toVec_eq, toVec_eq, ← flat_modq, flat_matrixVector]
  funext x
  simp only [Rime.Mldsa87.Mat.app]
  refine sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j x.modNat) (funext fun k => ?_)
  simp only [keyOf, untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]

theorem scale_toPK {pk : Bytes} (A : Vector (Vector Rq 7) 8) (c : R) :
    Common.scale c.get (fun i => (((keyOf pk A).t1 i).val * 2 ^ 13 : Fq)) =
      toVec ((modq ((pkDecode ml87 pk).2.map (·.map (· * 2 ^ d)))).map (ringProduct (toRq c))) := by
  rw [← scalar_intt, toVec_eq, scaled]
  congr 1
  funext i
  have := t1_range pk i.divNat i.modNat
  simp only [Fin.getElem_fin] at this
  simp only [keyOf, toVec, flat, modq, toRq, Fin.getElem_fin, Vector.getElem_map, Fin.val_ofNat, d]
  rw [Nat.mod_eq_of_lt (by omega), natCast_toNat this.1]
  push_cast; ring

theorem w1Encode_toVec (h : Vector R2 8) (W : Vector Rq 8) :
    w1Encode ml87 (Vector.zipWith (Vector.zipWith (useHint ml87)) h W) =
      Rime.Mldsa87.w1Encode fun i => Common.useHint (toVec h i) (toVec W i) := by
  have f : (q - 1) / (2 * ml87.gamma2) - 1 = 15 := rfl
  have f4 : bitlen 15 = 4 := bitlens.2.2.2.2.2.2.2.2.2.1
  rw [w1Encode, f, Rime.Mldsa87.w1Encode_form, ← flatMap_bitPack 4 _ fun _ => ZMod.val_lt _,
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

/-! ## Decoding -/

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
theorem hints_at {sig : Bytes} (l : sig.length = 4627) : (sigDecode ml87 sig).2.2 = hintBitUnpack ml87 (sig.drop 4544) := by
  rw [sigDecode]
  exact congrArg (hintBitUnpack ml87) (List.take_of_length_le (by show (sig.drop 4544).length ≤ 83; simp [l]))
theorem decode_none {sig : Bytes} (l : sig.length = 4627) (e : (sigDecode ml87 sig).2.2 = none) :
    Rime.Mldsa87.Strong.sigDecode sig = none := by
  rw [hints_at l, hintBitUnpack_eq_none] at e
  rw [Rime.Mldsa87.Strong.sigDecode_form, if_pos l, show Rime.Mldsa87.Strong.unpackH (sig.drop 4544) = none from if_neg e]
  rfl
open Classical in
theorem decode_some {sig ct z h} (l : sig.length = 4627) (e : sigDecode ml87 sig = (ct, z, some h)) :
    Rime.Mldsa87.Strong.sigDecode sig = some ⟨ct, Common.modq (toVec z), toVec h⟩ := by
  have e3 : hintBitUnpack ml87 (sig.drop 4544) = some h := (hints_at l).symm.trans (congrArg (·.2.2) e)
  simp only [sigDecode, Prod.mk.injEq] at e
  obtain ⟨e1, e2, -⟩ := e
  have m : 32 * (1 + bitlen (ml87.gamma1 - 1)) = 640 := by decide +kernel
  obtain ⟨H, t⟩ := (hintBitUnpack_eq_some _ h).1 e3
  have u : Rime.Mldsa87.Strong.unpackH (sig.drop 4544) = some (toVec h) := by
    refine (if_pos H).trans (congrArg some (funext fun c => ?_))
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine Iff.trans ?_ (t c.divNat c.modNat).symm
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => Fin.ext_iff.symm
  rw [Rime.Mldsa87.Strong.sigDecode_form, if_pos l, u, Option.map_some, ← e1, ← e2]
  refine congrArg some (congrArg₂ (Rime.Mldsa87.Sig.mk · · _) rfl (funext fun i => ?_))
  have g : bitlen (ml87.gamma1 - 1 + ml87.gamma1) = 20 := by decide +kernel
  have k := i.modNat.isLt
  have d := i.divNat.isLt
  have v : i.val = 256 * i.divNat.val + i.modNat.val := by simp [Nat.div_add_mod]
  show _ = (((Vector.ofFn _)[i.divNat][i.modNat] : ℤ) : Fq)
  rw [Fin.getElem_fin (Vector.ofFn _), Vector.getElem_ofFn, bitUnpack_get, g, m, Fips204.part, number_take, number_drop,
    cut_field _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  show (524288 : Fq) - ((Pack.number ((sig.drop 64).take 4480) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ) : Fq) = _
  rw [number_take, number_drop, cut_field _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 8 * 64 + 20 * i.val = 8 * (ml87.lambda / 4 + 640 * i.divNat.val) + 20 * i.modNat.val by
      show _ = 8 * (64 + _) + _; omega]
  push_cast; rfl

/-! ## The games' verifier on a table of the hash -/

section
open Classical Rime.Mldsa87
variable (g : Bytes → Out) (k : PK) (M : Bytes) (s : Sig)
/-- μ, the high bits that the verifier recomputes, and its test. -/
def muAt : Bytes := Common.take 64 (g (Common.take 64 (g k.encode) ++ M))
noncomputable def highAt : Common.Vec 8 (ZMod 16) := fun i => Common.useHint (s.h i)
  ((k.A.app s.z - Common.scale (Rime.Mldsa87.sampleInBall (g s.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
def Passes : Prop := Common.size (Common.centred s.z) < 524288 - 120 ∧
  s.ct = Common.take 64 (g (muAt g k M ++ Rime.Mldsa87.w1Encode (highAt g k s)))
theorem fixed_verify : fixed g (Rime.Mldsa87.verify (call : Bytes → P Out) k M s) = PMF.pure (Passes g k M s) := rfl
theorem fixed_point {y : Bytes} (e : Strong.sigDecode y = some s) : fixed g (pointOf (call : Bytes → P Out) k M y) =
    PMF.pure (if Passes g k M s then some (muAt g k M ++ Rime.Mldsa87.w1Encode (highAt g k s)) else none) := by
  rw [pointOf, e]; rfl
theorem pure_inj {α : Type} {a c : α} (e : PMF.pure a = PMF.pure c) : a = c :=
  (PMF.mem_support_pure_iff c a).1 (e ▸ (PMF.mem_support_pure_iff a a).2 rfl)
theorem point_none {y : Bytes} (e : Strong.sigDecode y = none) :
    ¬ ∃ x, fixed g (pointOf (call : Bytes → P Out) k M y) = PMF.pure (some x) := by
  rw [pointOf, e]
  exact fun ⟨x, h⟩ => nomatch pure_inj (show PMF.pure none = PMF.pure (some x) from h)
theorem point_some {y : Bytes} (e : Strong.sigDecode y = some s) :
    (∃ x, fixed g (pointOf (call : Bytes → P Out) k M y) = PMF.pure (some x)) ↔ Passes g k M s := by
  rw [fixed_point g k M s e]
  by_cases p : Passes g k M s
  · exact iff_of_true ⟨_, by rw [if_pos p]⟩ p
  · exact iff_of_false (fun ⟨x, h⟩ => by rw [if_neg p] at h; exact nomatch pure_inj h) p
end

theorem accepts_iff (X b pk A M sig) (ends : Ends X b pk A (sigDecode ml87 sig).1) : verifyInternal ml87 X b pk M sig = some true ↔
    ∃ x, fixed X.out (Rime.Mldsa87.pointOf (call : Bytes → P Out) (keyOf pk A) M sig) = PMF.pure (some x) := by
  obtain ⟨hb, hpk, hA, hc⟩ := ends
  show verifyMu ml87 X b pk (X.h (X.h pk 64 ++ M) 64) sig = some true ↔ _
  rw [verifyMu_eq]
  have hl : ml87.pkLen = 2592 := rfl
  have hsl : ml87.sigLen = 4627 := rfl
  by_cases hs : sig.length = 4627
  swap
  · rw [if_pos (.inr (by omega))]
    exact iff_of_false (by simp) (point_none _ _ _ ((Rime.Mldsa87.Strong.sigDecode_form _).trans (if_neg hs)))
  rw [if_neg (by omega)]
  rcases hd : sigDecode ml87 sig with ⟨ct, z, _ | h⟩
  · exact iff_of_false (by simp) (point_none _ _ _ (decode_none hs (congrArg (·.2.2) hd)))
  rw [hd] at hc
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hc
  simp only [Option.mem_def] at hA
  have hz : Within (-ml87.gamma1) ml87.gamma1 z := by
    have := sigDecode_z_within (p := ml87) (.inr (.inr rfl)) sig; rwa [hd] at this
  rw [point_some _ _ _ _ (decode_some hs hd)]
  simp only [Option.elim_some, hA, hc', Option.bind_some, Option.some.injEq, decide_eq_true_eq]
  unfold Passes muAt highAt
  dsimp only
  rw [size_toVec hz, encode_toPK hpk, take_out _ (by norm_num : 64 ≤ 256),
    take_out _ (by norm_num : 64 ≤ 256), ball_out hb hc', app_toMat, scale_toPK, ← toVec_sub, ← w1Encode_toVec,
    take_out _ (by norm_num : 64 ≤ 256)]
  rfl
theorem point_pinned {pk A msg sig x} (l : pk.length = 2592) (h : Returns X (keyOf pk A) msg sig x) :
    x.take 64 = X.h (X.h pk 64 ++ msg) 64 ∧ X.h x 64 = sig.take 64 := by
  unfold Returns at h
  rcases e : Rime.Mldsa87.Strong.sigDecode sig with _ | s
  · exact absurd ⟨x, h⟩ (point_none _ _ _ e)
  have p := (point_some _ _ _ _ e).1 ⟨x, h⟩
  rw [fixed_point _ _ _ _ e, if_pos p] at h
  have hx := Option.some.inj (pure_inj h)
  have c : s.ct = sig.take 64 := by
    (rewrite [Rime.Mldsa87.Strong.sigDecode_fun] at e; beta_reduce at e)
    split_ifs at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  have m : muAt X.out (keyOf pk A) msg = X.h (X.h pk 64 ++ msg) 64 := by
    rw [muAt, encode_toPK l, take_out _ (by norm_num), take_out _ (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [← hx, m, List.take_left' (by rw [Xof.h, List.length_ofFn])]
  · rw [← c, p.2, hx, take_out _ (by norm_num)]
theorem agrees : Rime.Mldsa87.Standard.Agrees := fun X b pk A M sig ends =>
  ⟨accepts_iff X b pk A M sig ends, fun _ h => point_pinned ends.2.1 h⟩
theorem covers : Covers := by
  intro X b pk M sig hb acc
  have acc : verifyMu ml87 X b pk (X.h (X.h pk 64 ++ M) 64) sig = some true := acc
  rw [verifyMu_eq] at acc
  split_ifs at acc with l
  · cases acc
  rcases e : (sigDecode ml87 sig).2.2 with _ | h <;> rw [e] at acc
  · cases acc
  obtain ⟨A, hA, acc⟩ := Option.bind_eq_some_iff.1 acc
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 acc
  exact ⟨A, hb, not_not.1 (not_or.1 l).1, hA, Option.isSome_iff_exists.2 ⟨c, hc⟩⟩

/-! ## The key -/

theorem fixed_bind {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Common.Prog Z V α) (k : α → Common.Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z f ih => exact ih _
theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ {n : ℕ} (f : Fin n → Common.Prog Z V α) (a : Fin n → α),
    (∀ i, fixed g (f i) = PMF.pure (a i)) → fixed g (Common.each n f) = PMF.pure a
  | 0, _, a, _ => congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, f, a, h => by
    rw [Common.each, fixed_bind, h 0, PMF.pure_bind, fixed_bind, fixed_each g _ _ fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail a)
/-- The matrix that the games on both hashes compute. -/
noncomputable def gameMatrix (X : Xof) (rho : Rime.Key) : Rime.Mldsa87.Mat :=
  fun r s => Rime.Mldsa87.Wide.intt (Rime.Mldsa87.Wide.rej (streamAt X (rho, r, s)))
theorem expanded_iff {k : Rime.Mldsa87.PK} : Expanded X k ↔ k.A = gameMatrix X k.rho := by
  have e : fixed (V := fun _ => Rime.Mldsa87.Wide.Stream) (streamAt X) (Rime.Mldsa87.Wide.expandA call k.rho) =
      PMF.pure (gameMatrix X k.rho) := fixed_each _ _ _ fun r => fixed_each _ _ _ fun s => rfl
  rw [Expanded, e]
  exact ⟨fun h => (pure_inj h).symm, fun h => by rw [h]⟩
theorem matrix_tie {rho : Rime.Key} {B} (hb : b.ntt ≤ 448) (hB : B ∈ expandA ml87 X b (List.ofFn rho)) :
    (fun r s k => (intt B[r][s])[k]) = gameMatrix X rho := by
  funext r s
  have h := expandA_keeps (p := ml87) (X := X) (List.ofFn rho) b ⟨b.ball, b.bounded, 448, b.tries⟩ ⟨le_rfl, le_rfl, hb, le_rfl⟩ B hB
  have e := (every_eq_some _ _).1 ((every_eq_some _ _).1 h r) s
  have t := Streams.tie X (List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1) b.ball b.bounded b.tries
  by_cases f : 256 ≤ (Common.ExpandA.taken (Streams.cut X (List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1))).length
  · obtain ⟨v, hv, k⟩ := t.1 f
    have : v = B[r][s] := Option.some.inj (hv.symm.trans e)
    subst this
    exact funext fun j => (k j).2
  · exact absurd ((t.2 (by omega)).symm.trans e) nofun
theorem matrix : Rime.Mldsa87.Standard.Matrix := fun X b pk B hb l hB =>
  expanded_iff.2 (matrix_tie hb (by rwa [rho_toPK l B]))
theorem full : Full := by
  rintro X ⟨a, c, _, d⟩ rho rfl
  have t (r : Fin 8) (s : Fin 7) := Streams.tie X (List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1) a c d
  refine ⟨fun h r s => ?_, fun h => ?_⟩
  · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 h
    have e := (every_eq_some _ _).1 ((every_eq_some _ _).1 hB r) s
    by_contra f
    exact absurd (((t r s).2 (not_le.1 f)).symm.trans e) nofun
  · choose v hv using fun r s => (t r s).1 (h r s)
    refine Option.isSome_iff_exists.2 ⟨.ofFn fun r => .ofFn fun s => v r s,
      (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => (hv r s).1.trans ?_⟩
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
theorem key_back (k : Rime.Mldsa87.PK) (B : Vector (Vector Rq 7) 8) (h : k.A = fun r s j => (intt B[r][s])[j]) :
    k.encode.length = 2592 ∧ keyOf k.encode B = k := by
  have l : k.encode.length = 2592 := by
    rw [Rime.Mldsa87.PK.encode_form, Common.bitPack, List.length_append, List.length_ofFn, List.length_ofFn]
  refine ⟨l, ?_⟩
  have e := encode_toPK l B
  rw [Rime.Mldsa87.PK.encode_form (keyOf k.encode B)] at e
  replace e := e.trans (Rime.Mldsa87.PK.encode_form k)
  obtain ⟨h1, h2⟩ := List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])
  have a := List.ofFn_injective h1
  have c : (keyOf k.encode B).t1 = k.t1 := funext fun i => Fin.ext
    (congrFun (Common.bitPack_inj (b := 10) (by norm_num) (fun i => ((keyOf k.encode B).t1 i).isLt) (fun i => (k.t1 i).isLt) h2) i)
  have d : (keyOf k.encode B).A = k.A := h.symm
  rcases hk : keyOf k.encode B with ⟨x, y, z⟩
  rw [hk] at a c d
  cases k; cases a; cases c; cases d; rfl
theorem back : Back := fun _ _ k B e hb hB => key_back k B ((expanded_iff.1 e).trans (matrix_tie hb hB).symm)
theorem rho_encode (k : Rime.Mldsa87.PK) : (pkDecode ml87 k.encode).1 = List.ofFn k.rho := by
  simp only [pkDecode, part, List.drop_zero, Rime.Mldsa87.PK.encode_form]
  exact List.take_left' List.length_ofFn
/-- The games' formatted message is the string of Algorithm 3. -/
theorem format_eq (ctx M : Bytes) : Rime.format ctx M = integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M := by
  simp [Rime.format, integerToBytes, List.range_succ]
theorem verifies : Verifies := fun X b k B ctx M sig e hb ends => by
  have i := accepts_iff X b _ B (Rime.format ctx M) sig ends
  rw [(back X b k B e hb (rho_encode k ▸ ends.2.2.1)).2] at i
  unfold Fips204.verify Returns
  rw [← i, format_eq]
  split_ifs with h
  · exact iff_of_false (by simp) (by omega)
  · rcases verifyInternal ml87 X b k.encode _ sig with _ | v <;> simp <;> omega
theorem sound : Sound := fun X b k ctx M sig e h1 h2 acc => by
  have acc' := acc
  unfold Fips204.verify at acc'
  split_ifs at acc'
  · cases acc'
  obtain ⟨v, hv, e'⟩ := Option.map_eq_some_iff.1 acc'
  cases e'
  obtain ⟨B, ends⟩ := covers X b _ _ sig h2 hv
  exact (verifies X b k B ctx M sig e h1 ends).1 acc

/-! ## Combine -/

theorem toVec_ofVec {n : ℕ} {α : Type} (v : Common.Vec n α) : toVec (ofVec v) = v := funext fun i => by
  simp only [toVec, ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem decode_encode {s : Rime.Mldsa87.Sig} (c : s.ct.length = 64) (z : Common.size (Common.centred s.z) < 524288 - 120)
    (h : #{p | s.h p} ≤ 75) : (encode s).length = 4627 ∧ (sigDecode ml87 (encode s)).1 = s.ct ∧
      Rime.Mldsa87.Strong.sigDecode (encode s) = some s := by
  have w : Within (-ml87.gamma1) ml87.gamma1 (ofVec (Common.centred s.z)) := fun i j => by
    have a : (Common.centred s.z (finProdFinEquiv (i, j))).natAbs ≤ Common.size (Common.centred s.z) :=
      le_sup (f := fun i => (Common.centred s.z i).natAbs) (mem_univ _)
    have g : ml87.gamma1 = 524288 := rfl
    simp only [ofVec, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    constructor <;> omega
  have n : weight (ofVec s.h) ≤ ml87.omega := by
    rw [weight_eq_card]
    refine le_trans (le_of_eq (Finset.card_equiv finProdFinEquiv fun x => ?_)) h
    simp only [mem_filter, mem_univ, true_and, ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
  obtain ⟨l, e⟩ := (roundTrips_hold ml87 (.inr (.inr rfl))).2.2 s.ct _ _ c w n
  refine ⟨l, congrArg (·.1) e, (decode_some l e).trans (congrArg some ?_)⟩
  rw [toVec_ofVec, toVec_ofVec, show Common.modq (Common.centred s.z) = s.z from funext fun i => ZMod.coe_valMinAbs _]
theorem combine_some {A t w1 ct c z s} (h : Rime.Mldsa87.combine A t w1 ct c z = some s) : s.ct = ct ∧ s.z = z ∧
    Common.size (Common.centred z) < 524288 - 120 ∧ (∀ p, Common.useHint (s.h p)
      ((A.app z - Common.scale c fun i => ((Rime.Mldsa87.high t i).val * 2 ^ 13 : Fq)) p) = w1 p) ∧ #{p | s.h p} ≤ 75 := by
  unfold Rime.Mldsa87.combine at h
  extract_lets r k at h
  have e (p : Fin (8 * 256)) : r[p] = (A.app z - Common.scale c fun i => ((Rime.Mldsa87.high t i).val * 2 ^ 13 : Fq)) p := by
    simp only [r, Fin.getElem_fin, Vector.getElem_ofFn]
  clear_value k r
  split_ifs at h with p
  cases h
  exact ⟨rfl, rfl, p.1, fun i => e i ▸ p.2.1 i, p.2.2⟩
theorem combined {g rho A t msg w1 z mu s} (h : Combined g rho A t msg w1 z mu s) : s.ct.length = 64 ∧ #{p | s.h p} ≤ 75 ∧
    mu = muAt g ⟨rho, A, Rime.Mldsa87.high t⟩ msg ∧ highAt g ⟨rho, A, Rime.Mldsa87.high t⟩ s = w1 ∧
    Passes g ⟨rho, A, Rime.Mldsa87.high t⟩ msg s := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨c, rfl, p₁, p₂, p₃⟩ := combine_some h
  have e : highAt g ⟨rho, A, Rime.Mldsa87.high t⟩ s = w1 := funext fun i => by rw [← p₂ i, highAt, c]
  refine ⟨by rw [c, Common.take, List.length_take, List.length_ofFn]; rfl, p₃, rfl, e, p₁, ?_⟩
  rw [e, muAt, c]
theorem combines : Combines := fun g rho A t msg w1 z mu s h => by
  obtain ⟨c, n, rfl, e, p⟩ := combined h
  have d := (decode_encode c p.1 n).2.2
  exact ⟨(fixed_verify ..).trans (congrArg _ (eq_true p)), n, d, by rw [fixed_point _ _ _ _ d, if_pos p, e]⟩
theorem accepted : Accepted := fun X b pk B rho A t msg w1 z mu s h k ends => by
  obtain ⟨c, n, -, -, p⟩ := combined h
  refine (accepts_iff X b pk B msg _ (by rwa [(decode_encode c p.1 n).2.1])).2 ⟨mu ++ Rime.Mldsa87.w1Encode w1, ?_⟩
  rw [k]; exact (combines _ _ _ _ _ _ _ _ _ h).2.2.2
theorem flips (r : Fq) : Common.useHint true r ≠ Common.useHint false r := by
  (rewrite [Common.useHint_fun]; beta_reduce)
  simp only [if_true, Bool.false_eq_true, if_false]
  split_ifs <;> intro h
  · have : (1 : ZMod 16) = 0 := by simpa using h
    exact absurd this (by decide)
  · have : (1 : ZMod 16) = 0 := by simpa using h
    exact absurd this (by decide)
theorem complete_at (g rho A t msg) (s : Rime.Mldsa87.Sig) (p : Passes g ⟨rho, A, Rime.Mldsa87.high t⟩ msg s) (n : #{p | s.h p} ≤ 75) :
    Combined g rho A t msg (highAt g ⟨rho, A, Rime.Mldsa87.high t⟩ s) s.z (muAt g ⟨rho, A, Rime.Mldsa87.high t⟩ msg) s := by
  refine ⟨rfl, ?_⟩
  intro ct
  have hc : ct = s.ct := p.2.symm
  clear_value ct; subst hc
  unfold Rime.Mldsa87.combine
  extract_lets r k
  have e (i : Fin (8 * 256)) : r[i]'i.2 = (A.app s.z - Common.scale (Rime.Mldsa87.sampleInBall (g s.ct))
      fun i => ((Rime.Mldsa87.high t i).val * 2 ^ 13 : Fq)) i := by
    simp only [r, Fin.getElem_fin, Vector.getElem_ofFn]
  have w (i : Fin (8 * 256)) : highAt g ⟨rho, A, Rime.Mldsa87.high t⟩ s i = Common.useHint (s.h i) (r[i]'i.2) := by rw [e]; rfl
  have hk : k = s.h := funext fun i => by
    show decide (Common.useHint false (r[i]'i.2) ≠ highAt g ⟨rho, A, Rime.Mldsa87.high t⟩ s i) = s.h i
    rw [w]
    generalize r[i]'i.2 = x
    cases s.h i
    · simp
    · simpa using (flips x).symm
  clear_value k r; subst hk
  rw [if_pos ⟨p.1, fun i => (w i).symm, n⟩]
theorem complete : Complete := fun g rho A t msg s mu w1 c r v n => by
  have e : (muAt g ⟨rho, A, Rime.Mldsa87.high t⟩ msg, highAt g ⟨rho, A, Rime.Mldsa87.high t⟩ s,
      Rime.Mldsa87.sampleInBall (g s.ct)) = (mu, w1, c) := pure_inj r
  obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj e |>.imp id Prod.mk.inj
  exact complete_at g rho A t msg s (of_eq_true (pure_inj ((fixed_verify ..).symm.trans v))) n

/-! ## The witness and the controls -/

theorem high_onto (t1 : Common.Vec 8 (Fin 1024)) : Rime.Mldsa87.high (fun i => (((t1 i).val * 8192 : ℕ) : Fq)) = t1 := by
  funext i
  have h := (t1 i).isLt
  have v : ((((t1 i).val * 8192 : ℕ) : Fq)).val = (t1 i).val * 8192 := ZMod.val_natCast_of_lt (by show _ < 8380417; omega)
  apply Fin.ext
  simp only [Rime.Mldsa87.high_form, v, Common.modpm, Fin.val_ofNat]
  split_ifs <;> omega
theorem ofVec_toVec {n : ℕ} {α : Type} (v : Vector (Vector α 256) n) :
    Rime.Mldsa87.Standard.ofVec (toVec v) = v := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  have h := finProdFinEquiv.symm_apply_apply ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin 256))
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [Rime.Mldsa87.Standard.ofVec, toVec, Vector.getElem_ofFn, h.1, h.2, Fin.getElem_fin]
/-- Each signature that Verify_internal accepts meets the premises of Accepted. -/
theorem premises_met (X : Xof) (b : Bound) (pk msg sig : Bytes) (hb : b.ball ≤ 256) (acc : verifyInternal ml87 X b pk msg sig = some true) :
    ∃ B rho A t w1 z mu s, Combined X.out rho A t msg w1 z mu s ∧ keyOf pk B = ⟨rho, A, Rime.Mldsa87.high t⟩ ∧ Ends X b pk B s.ct ∧
      encode s = sig ∧ (sigDecode ml87 sig).1 = s.ct := by
  obtain ⟨B, ends⟩ := covers X b pk msg sig hb acc
  have hx := (accepts_iff X b pk B msg sig ends).1 acc
  have hs : sig.length = 4627 := by
    by_contra n
    exact point_none _ _ _ ((Rime.Mldsa87.Strong.sigDecode_form _).trans (if_neg n)) hx
  rcases hd : sigDecode ml87 sig with ⟨ct, z, _ | h⟩
  · exact absurd hx (point_none _ _ _ (decode_none hs (congrArg (·.2.2) hd)))
  have e := decode_some hs hd
  have p := (point_some _ _ _ _ e).1 hx
  have wt : weight h ≤ 75 := (sigEncode_sigDecode (p := ml87) (.inr (.inr rfl)) hs hd).2
  have n : #{i | toVec h i} ≤ 75 := by
    rw [weight_eq_card] at wt
    refine le_trans (le_of_eq (Finset.card_equiv finProdFinEquiv.symm fun x => ?_)) wt
    rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
    rfl
  have k : keyOf pk B = ⟨(keyOf pk B).rho, (keyOf pk B).A, Rime.Mldsa87.high fun i => ((((keyOf pk B).t1 i).val * 8192 : ℕ) : Fq)⟩ := by
    rw [high_onto]
  have hz : Within (-ml87.gamma1) ml87.gamma1 z := by
    have := sigDecode_z_within (p := ml87) (.inr (.inr rfl)) sig; rwa [hd] at this
  have c : Common.centred (Common.modq (toVec z)) = toVec z := by
    rw [toVec_eq, ← flat_modq, ← flat_centre, centre_modq z fun i j => by
      have := hz i j; have : ml87.gamma1 = 524288 := rfl; constructor <;> omega]
  have back : encode ⟨ct, Common.modq (toVec z), toVec h⟩ = sig := by
    rw [encode]; dsimp only; rw [c]
    exact (congrArg₂ (sigEncode ml87 ct) (ofVec_toVec z) (ofVec_toVec h)).trans
      (sigEncode_sigDecode (p := ml87) (.inr (.inr rfl)) hs hd).1
  rw [hd] at ends
  rw [k] at p
  exact ⟨B, _, _, _, _, _, _, _, complete_at _ _ _ _ _ _ p n, k, ends, back, rfl⟩
theorem met : Met := by
  have a := Witness.accepts_published.2.2
  unfold Witness.VerifyCase.Gives at a
  have a' := a
  unfold Fips204.verify at a'
  split_ifs at a'
  · cases a'
  obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 a'
  cases e
  rw [← format_eq] at hv
  obtain ⟨B, rho, A, t, w1, z, mu, s, c, k, ends, enc, ct⟩ := premises_met _ _ _ _ _ (by decide) hv
  exact ⟨B, rho, A, t, w1, z, mu, s, c, enc, k, k ▸ encode_toPK ends.2.1 B, k ▸ matrix _ _ _ B (by decide) ends.2.1 ends.2.2.1,
    ends, ct, a⟩
theorem combine_zero (ct c) : ∃ s, Rime.Mldsa87.combine 0 0 0 ct c 0 = some s := by
  have z : Rime.Mldsa87.Mat.app 0 0 - Common.scale c (fun i => ((Rime.Mldsa87.high 0 i).val * 2 ^ 13 : Fq)) = 0 := by
    funext i
    simp [Rime.Mldsa87.Mat.app, Common.scale, Common.ringMul, Rime.Mldsa87.high_form, Common.modpm]
  have u : Common.useHint false 0 = 0 := by decide +kernel
  unfold Rime.Mldsa87.combine
  extract_lets r k
  have e (p : Fin (8 * 256)) : r[p]'p.2 = 0 := by simp only [r, z, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply]
  have f (p : Fin (8 * 256)) : k p = false := by simp only [k, e, u, Pi.zero_apply, ne_eq, not_true, decide_false]
  clear_value k r
  refine ⟨_, if_pos ⟨?_, fun p => by rw [f, e, u]; rfl, by simp [f]⟩⟩
  simp [Common.size, Common.centred]
/-- Hashes on which SampleInBall never ends. -/
def stalled : Xof := ⟨fun _ _ => 255, fun _ _ => 0⟩
theorem stuck (l : List ℕ) (c : ℕ → ℤ) : (l.map (stalled.H [])).foldl (ballStep 60 (stalled.H [])) (c, 196) = (c, 196) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldl_cons, ballStep, if_neg (by show ¬ (196 < 256 ∧ 255 ≤ 196); omega), ih]
theorem never (b : Bound) (ct : Bytes) : sampleInBall ml87 stalled b ct = none := by
  by_contra n
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 n
  have := ((sampleInBall_eq_some (by decide) ct c).1 hc).1
  have s := stuck (List.range' 8 (b.ball - 8)) fun _ => 0
  unfold ballAfter at this
  have e : (List.foldl (ballStep ml87.tau (stalled.H ct)) (fun _ => 0, 256 - ml87.tau)
    (List.map (stalled.H ct) (List.range' 8 (b.ball - 8)))).2 = 196 := congrArg Prod.snd s
  omega
theorem light : Light := by
  obtain ⟨s, h⟩ := combine_zero _ _
  refine ⟨stalled, 0, [], _, s, ⟨rfl, h⟩, fun b pk acc => ?_⟩
  have acc : verifyMu ml87 stalled b pk (stalled.h (stalled.h pk 64 ++ []) 64) (encode s) = some true := acc
  rw [verifyMu_eq] at acc
  split_ifs at acc with l
  · cases acc
  rcases e : (sigDecode ml87 (encode s)).2.2 with _ | h <;> rw [e] at acc
  · cases acc
  obtain ⟨A, hA, acc⟩ := Option.bind_eq_some_iff.1 acc
  rw [never] at acc
  cases acc
/-- Streams whose first 448 triples are all refused. -/
def late : Xof := ⟨fun _ _ => 0, fun _ i => if i < 1344 then 255 else 1⟩
def wide : Bound := ⟨256, 481, 704, 814⟩
def flatPoly : Rq := .replicate _ 65793
theorem late_poly (y : Bytes) : rejNTTPoly late wide y = some flatPoly := by
  show rejNTTPoly late wide [] = some flatPoly
  decide +kernel
theorem late_ball (y : Bytes) : (sampleInBall ml87 late wide y).isSome := by
  show (sampleInBall ml87 late wide []).isSome
  decide +kernel
theorem none_taken (p) : Rime.Mldsa87.Wide.taken (streamAt late p) = [] := by
  show Rime.Mldsa87.Wide.taken (streamAt late (0, 0, 0)) = []
  decide +kernel
theorem apart : Apart := by
  refine ⟨late, wide, .replicate 2592 0, .replicate _ (.replicate _ flatPoly), [], ⟨le_rfl, List.length_replicate, ?_, late_ball _⟩, fun h => ?_⟩
  · refine (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => (late_poly _).trans ?_
    simp only [Fin.getElem_fin, Vector.getElem_replicate]
  · have z (p) : Rime.Mldsa87.Wide.rej (streamAt late p) = fun _ => 0 := by
      funext k; simp only [Rime.Mldsa87.Wide.rej_form, none_taken, List.getElem?_nil, Option.map_none, Option.getD_none, Nat.cast_zero]
    have a (j : Fin 256) : (intt flatPoly)[j] = 0 := by
      have a := congrFun (congrFun (congrFun (expanded_iff.1 h) 0) 0) j
      rw [gameMatrix, z] at a
      simpa only [Rime.Mldsa87.Wide.intt_form, zero_mul, sum_const_zero, mul_zero, keyOf, Fin.getElem_fin, Vector.getElem_replicate] using a
    have n := Streams.ntt_eq (intt flatPoly) 0
    rw [transform_holds.2.2.2.1 flatPoly] at n
    rw [show (fun j : Fin 256 => (intt flatPoly)[j]) = fun _ => 0 from funext a] at n
    simp only [Common.ExpandA.ntt_form, zero_mul, sum_const_zero, flatPoly, Fin.getElem_fin, Vector.getElem_replicate] at n
    revert n
    decide +kernel
end Fips204.Mldsa87
