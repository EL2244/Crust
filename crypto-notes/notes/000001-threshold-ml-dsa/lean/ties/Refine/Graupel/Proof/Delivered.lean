import Refine.Graupel.Statement.Matches
import Refine.Graupel.Proof.Value
import Fips204.Proof.Derived.Values
import Refine.Mldsa.Proof.VerifyBase
import Common.Tools.Encoding
/-! # The stock call gives the candidate signature -/
noncomputable section
namespace Refine.Graupel.Match
open Classical Finset Common Rust Fips204 Fips204.Derived Refine.Mldsa

set_option maxRecDepth 20000
/-- A challenge of full weight comes from a run of SampleInBall that ends within 256 bytes. -/
theorem ball_ends (X : Xof) (ct : Bytes) (h : #(univ.filter fun k => Common.sampleInBall (X.out ct) k ≠ 0) = 49) :
    ∃ c, Fips204.sampleInBall ml65 X used ct = some c := by
  have same (k : Fin 256) : Common.sampleInBall (X.out ct) k = (ballAfter 49 (X.H ct) 256).1 k := by
    have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
      List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
        fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Xof.out, one_mul]
    unfold Common.sampleInBall ballAfter
    rw [l]
    generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
    refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 k) ?_
    funext ⟨c, i⟩ j
    unfold ballStep
    by_cases h : i < 256 ∧ j.val ≤ i
    · have e2 : X.out ct (Fin.ofNat 256 ((i - 207) / 8)) = X.H ct ((i - (256 - 49)) / 8) :=
        congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
      simp only [if_pos h, e2]
    · simp only [h, if_false]
  have ⟨w1, ws⟩ : (∀ k, ((ballAfter 49 (X.H ct) 256).1 k).natAbs ≤ 1) ∧
      ∑ k ∈ range 256, ((ballAfter 49 (X.H ct) 256).1 k).natAbs + (256 - 49) = (ballAfter 49 (X.H ct) 256).2 := by
    unfold ballAfter
    generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
    exact ballStep_weight 49 (X.H ct) L (fun _ => 0, 256 - 49) (by simp) (by simp) (by simp)
  have fin : ballAfter ml65.tau (X.H ct) used.ball = ballAfter 49 (X.H ct) 256 := rfl
  refine ⟨Vector.ofFn fun k => (ballAfter 49 (X.H ct) 256).1 k, (sampleInBall_eq_some (by decide) _ _).2 ?_⟩
  rw [fin]
  simp only [same] at h
  generalize ballAfter 49 (X.H ct) 256 = r at *
  refine ⟨?_, fun k => by simp only [Fin.getElem_fin, Vector.getElem_ofFn]⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k => (r.1 k).natAbs), sum_congr rfl (g := fun k : Fin 256 => if r.1 k ≠ 0 then 1 else 0)
    fun k _ => by have := w1 k.val; split <;> omega, ← card_filter, h] at ws
  exact ws.symm
theorem encode_length (pk : PK) : pk.encode.length = 1952 := by
  rw [PK.encode_form, List.length_append, List.length_ofFn, Common.bitPack, List.length_ofFn]
theorem toPK_encode (pk : PK) (A : Vector (Vector Rq 5) 6) (h : pk.A = toMat A) : toPK pk.encode A = pk := by
  obtain ⟨e1, e2⟩ := PK.encode_inj (encode_toPK (encode_length pk) A)
  cases pk; simp only [toPK] at *; congr 1; exact h.symm
theorem toVec_inj {n : ℕ} {α : Type} {u v : Vector (Vector α 256) n} : u = v ↔ toVec u = toVec v :=
  ⟨congrArg _, fun h => by rw [← ofVec_toVec u, h, ofVec_toVec]⟩
theorem toVec_zip {n : ℕ} {α β γ : Type} (f : α → β → γ) (u : Vector (Vector α 256) n) (v : Vector (Vector β 256) n) :
    toVec (Vector.zipWith (Vector.zipWith f) u v) = fun i => f (toVec u i) (toVec v i) := by
  funext i; simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith]

theorem modq_centred (z : Vec 5 Fq) : Common.modq (centred z) = z := funext fun _ => ZMod.coe_valMinAbs _
theorem centre_ofVec (z : Vec 5 Fq) : Fips204.centre (ofVec z) = ofVec (centred z) := by
  rw [toVec_inj, toVec_ofVec, toVec_eq, flat_centre, ← toVec_eq, toVec_ofVec]
theorem norm_ofVec (z : Vec 5 ℤ) : Fips204.norm (ofVec z) = size z := by rw [norm_eq_size, ← toVec_eq, toVec_ofVec]
theorem weight_ofVec (h : Vec 6 Bool) : Fips204.weight (ofVec h) = Common.weight h := by rw [← weight_toVec, toVec_ofVec]
theorem hint_eq (v : Vector Rq 6) (w₁ : Vec 6 (ZMod 16)) (h : Vec 6 Bool)
    (hs : ∀ i, h i = decide (Common.useHint false (toVec v i) ≠ w₁ i)) :
    hintFor ml65 (ofVec fun i => ((w₁ i).val : ℤ)) v = ofVec h := by
  rw [toVec_inj, toVec_ofVec]
  refine (toVec_zip _ _ _).trans (funext fun i => ?_)
  have : Fips204.highBits ml65 (toVec v i) = (Common.useHint false (toVec v i)).val := by
    rw [← useHint_eq (p := ml65) rfl]; simp [Fips204.useHint, Fips204.highBits]
  rw [toVec_ofVec, this, hs i]
  generalize Common.useHint false (toVec v i) = x
  exact decide_eq_decide.2 (not_congr (Nat.cast_inj.trans (ZMod.val_injective 16).eq_iff))
theorem back_iff (v : Vector Rq 6) (w₁ : Vec 6 (ZMod 16)) (h : Vec 6 Bool) :
    Vector.zipWith (Vector.zipWith (Fips204.useHint ml65)) (ofVec h) v = ofVec (fun i => ((w₁ i).val : ℤ)) ↔
      (fun i => Common.useHint (h i) (toVec v i)) = w₁ := by
  rw [toVec_inj, toVec_zip, toVec_ofVec, toVec_ofVec, funext_iff, funext_iff]
  exact forall_congr' fun i => by rw [useHint_eq (p := ml65) rfl, Nat.cast_inj, ZMod.val_injective 16 |>.eq_iff]

variable {X : Xof} {pk : PK} {A : Vector (Vector Rq 5) 6} {ct : Bytes} {c : R} (eA : pk.A = toMat A)
  (hx : expandA ml65 X used (pkDecode ml65 pk.encode).1 = some A) (hc : Fips204.sampleInBall ml65 X used ct = some c)
include eA
theorem approximation_vec (z : Vec 5 Fq) : toVec (approximation ml65 A (ofVec (centred z)) c (pkDecode ml65 pk.encode).2) =
    pk.A.app z - scale c.get fun i => ((pk.t1 i).val * 2 ^ 13 : Fq) := by
  have a := app_toMat A (ofVec (centred z)); have b := scale_toPK (pk := pk.encode) A c
  rw [toVec_ofVec, modq_centred, ← eA] at a; rw [toPK_encode pk A eA] at b
  rw [a, b, ← toVec_sub]; rfl
include hx hc
theorem assemble_vec (w₁ : Vec 6 (ZMod 16)) (z : Vec 5 Fq) (h : Vec 6 Bool) (u : Vec 6 Fq)
    (hu : u = pk.A.app z - scale c.get fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))
    (hs : ∀ i, h i = decide (Common.useHint false (u i) ≠ w₁ i)) :
    assemble ml65 X used pk.encode ct (ofVec z) (ofVec fun i => ((w₁ i).val : ℤ)) =
      if (fun i => Common.useHint (h i) (u i)) = w₁ ∧ size (centred z) < 524288 - 196 ∧ Common.weight h ≤ 55
      then some (encodeSig ⟨ct, z, h⟩) else none := by
  rw [← approximation_vec eA z] at hu
  subst hu
  rw [Verifier.assemble_some hx hc rfl, centre_ofVec, hint_eq _ w₁ h hs, norm_ofVec, weight_ofVec]
  exact if_congr (and_congr_left' (back_iff _ w₁ h)) rfl rfl
theorem verify_vec (msg : Bytes) (z : Vec 5 Fq) (h : Vec 6 Bool) (hl : ct.length = 48) (hz : size (centred z) < 524288 - 196)
    (hw : Common.weight h ≤ 55) : verifyInternal ml65 X used pk.encode msg (encodeSig ⟨ct, z, h⟩) = some true ↔
      fixed X.out (Common.accepts (call : Bytes → P Out) 55 pk msg ⟨ct, z, h⟩) = PMF.pure True := by
  obtain ⟨len, dec⟩ := sigDecode_sigEncode (p := ml65) (.inr (.inl rfl)) ct (ofVec (centred z)) (ofVec h) hl
    (centre_ofVec z ▸ centre_within (.inr (.inl rfl)) (by rw [centre_ofVec, norm_ofVec]; exact hz)) (weight_ofVec h ▸ hw)
  have es : toSig ct (ofVec (centred z)) (ofVec h) = ⟨ct, z, h⟩ := by simp only [toSig, toVec_ofVec, modq_centred]
  refine (agrees X used pk.encode msg _ A (by decide) (encode_length pk) hx (by rw [encodeSig, dec, hc]; rfl)).trans
    ⟨fun ⟨_, ct', z', h', e, r⟩ => ?_, fun r => ⟨len, _, _, _, dec, by rwa [toPK_encode pk A eA, es]⟩⟩
  rw [encodeSig, dec] at e; cases e; rwa [toPK_encode pk A eA, es] at r
omit eA hx hc

theorem accepts_iff {O : (z : _root_.Graupel.Oracle) → z.Ans} (H : ∀ x, O (.H x) = X.out x) (pk : PK) (msg : Bytes) (s : Sig) :
    value O 0 (Common.accepts (fun x => call (_root_.Graupel.Oracle.H x)) 55 pk msg s) ↔
      fixed X.out (Common.accepts (call : Bytes → P Out) 55 pk msg s) = PMF.pure True := by
  rw [fixed_accepts, pure_eq_true]
  simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_call, value_pure, H]

include eA hx hc in
theorem filter_vec {O : (z : _root_.Graupel.Oracle) → z.Ans} (H : ∀ x, O (.H x) = X.out x) (msg : Bytes) (w₁ : Vec 6 (ZMod 16))
    (z : Vec 5 Fq) (h : Vec 6 Bool) (u : Vec 6 Fq) (hl : ct.length = 48)
    (hu : u = pk.A.app z - scale c.get fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))
    (hs : ∀ i, h i = decide (Common.useHint false (u i) ≠ w₁ i)) :
    (assemble ml65 X used pk.encode ct (ofVec z) (ofVec fun i => ((w₁ i).val : ℤ))).filter
      (fun σ => verifyInternal ml65 X used pk.encode msg σ = some true) =
      ite (value O 0 (Common.accepts (fun x => call (_root_.Graupel.Oracle.H x)) 55 pk msg ⟨ct, z, h⟩) ∧
        (fun i => Common.useHint (h i) (u i)) = w₁) (some (encodeSig ⟨ct, z, h⟩)) none := by
  have acc := accepts_iff H pk msg ⟨ct, z, h⟩
  have need : value O 0 (Common.accepts (fun x => call (_root_.Graupel.Oracle.H x)) 55 pk msg ⟨ct, z, h⟩) →
      size (centred z) < 524288 - 196 ∧ Common.weight h ≤ 55 := fun a => by
    rw [acc, fixed_accepts, pure_eq_true] at a; exact ⟨a.1.1, a.2⟩
  have ver := fun a b => (verify_vec eA hx hc msg z h hl a b).trans acc.symm
  rw [assemble_vec eA hx hc w₁ z h u hu hs]
  generalize value O 0 (Common.accepts (fun x => call (_root_.Graupel.Oracle.H x)) 55 pk msg ⟨ct, z, h⟩) = P at *
  generalize encodeSig ⟨ct, z, h⟩ = σ at *
  by_cases h1 : (fun i => Common.useHint (h i) (u i)) = w₁ ∧ size (centred z) < 524288 - 196 ∧ Common.weight h ≤ 55
  · rw [if_pos h1, Option.filter_some]
    exact if_congr (by rw [decide_eq_true_eq, ver h1.2.1 h1.2.2, and_iff_left h1.1]) rfl rfl
  · rw [if_neg h1, if_neg fun a => h1 ⟨a.2, need a.1⟩]; rfl

theorem delivered : Delivered := by
  intro σ O pk msg ct w₁ z hO hA hE c s u passes hc
  obtain ⟨A, hA'⟩ := Option.isSome_iff_exists.1 hE
  have H (x : Bytes) : O (.H x) = real.out x := hO (.H x)
  have eA : pk.A = toMat A := hA.trans (hO (.expandA pk.rho) A hA')
  have hx : expandA ml65 real used (pkDecode ml65 pk.encode).1 = some A := by
    rw [← rho_toPK (encode_length pk) A, toPK_encode pk A eA, hA']
  obtain ⟨c', hc'⟩ := ball_ends real (List.ofFn ct) (H _ ▸ hc)
  have ec : c = c'.get := (congrArg Common.sampleInBall (H _)).trans (ball_out (by decide) hc')
  have hs (i) : s.h i = decide (Common.useHint false (u i) ≠ w₁ i) := by simp only [s, u, candidate, _root_.Graupel.Live.hint]
  have := filter_vec eA hx hc' H msg w₁ z s.h u (List.length_ofFn ..) (by rw [← ec]) hs
  unfold Hash.stock
  rw [modq_centred, H, H, take_out _ (by norm_num), take_out _ (by norm_num)]
  unfold verifyInternal at this
  rw [show @Hash.polys = @ofVec from rfl]
  have es : (⟨List.ofFn ct, z, s.h⟩ : Sig) = s := by simp only [s, candidate]
  rw [es] at this
  refine Eq.trans (by with_reducible rfl) (this.trans (if_congr ?_ rfl rfl))
  simp only [passes]
end Refine.Graupel.Match
