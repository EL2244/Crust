import Fips204.Proof.Model
import Fips204.Proof.Derived.Programs
import Fips204.Proof.Derived.Split
import Common.Tools.Rounding
/-! # The standard's values beside those of the games

Keys, one pass of the signer's loop, signatures and the verifier's test, on bytes and in algebraic form. -/
noncomputable section
namespace Fips204.Derived
open Common
set_option maxRecDepth 10000
variable {n : ℕ} {α : Type} {X : Xof} {G : Bytes → ℕ → Fin 256} {b : Bound}

theorem stock65 : Stock ml65 := .inr (.inl rfl)
theorem ofVec_toVec (v : Vector (Vector α 256) n) : ofVec (toVec v) = v :=
  Vector.ext fun i hi => Vector.ext fun j hj => by
    simp only [ofVec, Vector.getElem_ofFn]; exact congrFun (elt_flat v ⟨i, hi⟩) ⟨j, hj⟩
theorem toVec_ofVec (v : Vec n α) : toVec (ofVec v) = v := funext fun i => by
  simp only [toVec, ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem toVec_map {β : Type} (f : α → β) (v : Vector (Vector α 256) n) : toVec (v.map (·.map f)) = fun i => f (toVec v i) :=
  funext fun i => by simp [toVec]

/-! ## Reads -/
/-- SampleInBall on one answer. -/
def ballOf (b : Bound) (o : Long) : Option R := sampleInBall ml65 ⟨fun _ => stream o, fun _ _ => 0⟩ b []
theorem h_read {y : Bytes} {o : Long} (e : X.H y = stream o) (m : ℕ) : X.h y m = first o m := by simp only [Xof.h, first, e]
theorem ball_read {y : Bytes} {o : Long} (e : X.H y = stream o) : sampleInBall ml65 X b y = ballOf b o := by
  have (m : ℕ) : X.h y m = (⟨fun _ => stream o, fun _ _ => 0⟩ : Xof).h [] m := h_read e m
  rw [ballOf, sampleInBall_fold, sampleInBall_fold, this, this]
theorem out_head (o : Long) : (⟨fun _ => stream o, fun _ _ => 0⟩ : Xof).out [] = head o := funext fun i => by
  simp only [Xof.out, stream, head]; rw [dif_pos (by omega)]; rfl
theorem take_head (o : Long) {m : ℕ} (hm : m ≤ 256) : take m (head o) = first o m := by
  rw [← out_head, take_out _ hm]; rfl
theorem ball_head (hb : b.ball ≤ 256) {o : Long} {c : R} (e : ballOf b o = some c) : Common.sampleInBall (head o) = c.get := by
  rw [← out_head]; exact ball_out hb e
theorem first_length (o : Long) (m : ℕ) : (first o m).length = m := List.length_ofFn
theorem patch_self (y : Bytes) (o : Long) (L) : (patch G ((y, o) :: L)).H y = stream o := by simp [patch]
theorem patch_ne {y z : Bytes} (h : z ≠ y) (o : Long) (L) : (patch G ((z, o) :: L)).H y = (patch G L).H y := by
  simp [patch, h]
theorem patch_ofFn {pt : Fin n → Bytes} (h : Function.Injective pt) (os : Fin n → Long) (L) (i : Fin n) :
    (patch G (List.ofFn (fun i => (pt i, os i)) ++ L)).H (pt i) = stream (os i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append]
    refine Fin.cases (patch_self ..) (fun j => ?_) i
    rw [patch_ne (fun e => (Fin.succ_ne_zero j) (h e).symm)]
    exact ih (pt := fun i => pt i.succ) (fun _ _ e => Fin.succ_injective _ (h e)) (fun i => os i.succ) j
theorem expand_G (X : Xof) (rho : Bytes) : expandA ml65 X b rho = expandA ml65 ⟨fun _ _ => 0, X.G⟩ b rho := expandA_congr rfl rho

theorem two_d : (2 : ℤ) ^ d = 8192 := by decide

/-! ## Keys -/
/-- The seed, its expanded matrix, and the short vectors. -/
structure Key where (rho : Rho) (A : Vector (Vector Rq 5) 6) (s1 : Vector R 5) (s2 : Vector R 6)
namespace Key
variable (k : Key)
def t : Vector Rq 6 := add ((matrixVectorNTT k.A ((modq k.s1).map ntt)).map intt) (modq k.s2)
def t1 : Vector R 6 := k.t.map (·.map fun r => (power2Round r).1)
def t0 : Vector R 6 := k.t.map (·.map fun r => (power2Round r).2)
def pk : Bytes := pkEncode ml65 (List.ofFn k.rho) k.t1
def secret (K tr : Bytes) : Secret ml65 := ⟨List.ofFn k.rho, K, tr, k.s1, k.s2, k.t0⟩
def a : Rho × Mat := (k.rho, toMat k.A)
def s : Common.Pair := (toVec k.s1, toVec k.s2)
def shownKey (full : Bool) : Bytes × Vector R 6 := (k.pk, if full then k.t0 else Vector.replicate 6 (Vector.replicate 256 0))
/-- ExpandA gives the matrix, and the vectors are short. -/
def Fits (G : Bytes → ℕ → Fin 256) (b : Bound) : Prop :=
  expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn k.rho) = some k.A ∧ norm k.s1 ≤ 4 ∧ norm k.s2 ≤ 4

theorem app (y : Vector R 5) : toVec ((matrixVectorNTT k.A ((modq y).map ntt)).map intt) = k.a.2.app (Common.modq (toVec y)) := by
  rw [matrixVectorNTT_intt]; exact (app_toMat _ _).symm
theorem image_eq : image k.a.2 k.s = toVec k.t := by
  rw [t, toVec_eq, flat_add, flat_modq, ← toVec_eq, app]; rfl
theorem low_eq : low (toVec k.t) = toVec k.t0 := by
  rw [t0, toVec_map]; funext i; simp only [low_form, power2Round, two_d]
theorem high_eq : (fun i => ((high (toVec k.t) i).val : ℤ)) = toVec k.t1 := by
  rw [t1, toVec_map]
  funext i
  have := power2Round_spec (toVec k.t i)
  have e : (power2Round (toVec k.t i)).1 = (((toVec k.t i).val : ℤ) - modpm (toVec k.t i).val 8192) / 8192 := by
    simp only [power2Round, two_d]
  simp only [high_form, Fin.val_ofNat, ← e]
  omega
theorem t1_range (i : Fin 6) (j : Fin 256) : 0 ≤ k.t1[i][j] ∧ k.t1[i][j] < 1024 := by
  have := power2Round_spec k.t[i][j]
  simp only [t1, Fin.getElem_fin, Vector.getElem_map] at this ⊢
  omega
theorem pk_trip : k.pk.length = 1952 ∧ pkDecode ml65 k.pk = (List.ofFn k.rho, k.t1) :=
  Fips204.pk_trip (p := ml65) _ _ List.length_ofFn k.t1_range
theorem rho_pk : (fun i : Fin 32 => k.pk.getD i 0) = k.rho := funext fun i => by
  rw [pk, pkEncode, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
theorem toPK_eq : toPK k.pk k.A = PK.of k.a (toVec k.t) := by
  simp only [toPK, PK.of, a, rho_pk, k.pk_trip.2, ← high_eq, Int.toNat_natCast]
  congr 1; funext i; exact Fin.ext (Nat.mod_eq_of_lt (high _ i).isLt)
theorem of_shown (full : Bool) (t : Vec 6 Fq) : PK.of k.a (shown full t) = PK.of k.a t := by
  cases full <;> simp [shown, PK.of, high_scaleUp]
theorem encode_eq : (PK.of k.a (toVec k.t)).encode = k.pk := by rw [← toPK_eq]; exact encode_toPK k.pk_trip.1 _
theorem pkOf_eq (full : Bool) : pkOf full (k.a, shown full (toVec k.t)) = k.shownKey full := by
  have : high (shown full (toVec k.t)) = high (toVec k.t) := by cases full <;> simp [shown, high_scaleUp]
  simp only [pkOf, this, high_eq, ofVec_toVec, shownKey]
  cases full
  · rfl
  · simp only [shown, if_true, low_eq, ofVec_toVec]; rfl
theorem keyOf_eq (h : k.Fits G b) (full : Bool) : keyOf G b (k.shownKey full) = (k.a, shown full (toVec k.t)) := by
  simp only [keyOf, shownKey, rho_pk, k.pk_trip.2, matrixOf, h.1, Option.map_some, Option.getD_some, ← high_eq]
  refine Prod.ext rfl (funext fun i => ?_)
  cases full
  · simp [shown, scaleUp, toVec]; norm_num
  · have := congrFun (scaleUp_high_add_low (toVec k.t)) i
    simp only [shown, if_true, ← low_eq]
    rw [← this]; simp [scaleUp, Common.modq]; norm_num
theorem decode_secret (h : k.Fits G b) {K tr : Bytes} (hK : K.length = 32) (ht : tr.length = 64) :
    skDecode ml65 (skEncode ml65 (k.secret K tr)) = k.secret K tr :=
  skDecode_skEncode stock65 _ ⟨List.length_ofFn, hK, ht⟩ h.2.1 h.2.2 fun i j => by
    have := power2Round_spec k.t[i][j]
    simp only [secret, t0, Fin.getElem_fin, Vector.getElem_map] at this ⊢
    omega
end Key

/-! ## Signatures -/
/-- What the verifier of the games asks of a signature before any hash. -/
def Valid (s : Sig) : Prop := s.ct.length = 48 ∧ size (centred s.z) < 524288 - 196 ∧ Common.weight s.h ≤ 55
theorem decode_of_valid {s : Sig} (h : Valid s) : (encodeSig s).length = 3309 ∧
    sigDecode ml65 (encodeSig s) = (s.ct, ofVec (centred s.z), some (ofVec s.h)) := by
  have hn : norm (ofVec (centred s.z) : Vector R 5) < 524288 - 196 := by rw [norm_eq_size, ← toVec_eq, toVec_ofVec]; exact h.2.1
  refine sigDecode_sigEncode stock65 _ _ _ h.1 (fun i j => ?_) (by rw [← weight_toVec, toVec_ofVec]; exact h.2.2)
  have := (norm_lt _ (by norm_num)).1 hn i j
  have e : (ml65.gamma1 : ℤ) = 524288 := rfl
  rw [e]; omega
theorem decode_encode {s : Sig} (h : Valid s) : decodeSig (encodeSig s) = s := by
  simp only [decodeSig, (decode_of_valid h).2, toVec_ofVec]
  rw [if_pos (show _ = ml65.sigLen from (decode_of_valid h).1)]
  congr 1; funext i; exact ZMod.coe_valMinAbs _
theorem encode_decode {y ct : Bytes} {z h} (hl : y.length = 3309) (e : sigDecode ml65 y = (ct, z, some h)) :
    decodeSig y = toSig ct z h ∧ encodeSig (toSig ct z h) = y := by
  refine ⟨by simp only [decodeSig, e]; exact if_pos hl, ?_⟩
  have w := sigDecode_z_within stock65 y
  rw [e] at w
  replace w : Within (-ml65.gamma1) ml65.gamma1 z := w
  have c : centred (Common.modq (toVec z)) = toVec z := by
    rw [toVec_eq, ← flat_modq, ← flat_centre, centre_modq z fun i j => by
      have := w i j; have : (ml65.gamma1 : ℤ) = 524288 := rfl; constructor <;> omega]
  simp only [encodeSig, toSig, c, ofVec_toVec]
  exact (sigEncode_sigDecode stock65 hl e).1
end Fips204.Derived
