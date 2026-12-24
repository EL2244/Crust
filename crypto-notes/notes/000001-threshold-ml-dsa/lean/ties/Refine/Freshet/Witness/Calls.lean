import Refine.Freshet.Witness.Calls.Forms
import Refine.Nilas.Witness.Stock
/-! # Outside calls for FIPS 204 and for keys that bind nothing -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Nilas.Code (Answers Hashed sigOf Layout Stream standardAnswers setFrom setFrom_setNo programs programs_standard setG
  setAt_setG out_long)
open _root_.Freshet Fips204
open Refine.Nilas.Programs (calls_keyGenP calls_signP calls_verifyP)
variable [Lock] {Y : Setting}

theorem fixed_onH {α : Type} (g : Y.Table) (p : Common.P α) :
    Common.fixed g (onH p) = Common.fixed (fun x => g (.h x)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
omit [Lock] in
theorem seed_encode (k : PK) : fix 32 k.encode = k.rho := by
  rewrite [PK.encode_form]; exact Refine.Nilas.Code.fix_append ..

/-! ## Keys that bind nothing -/

theorem lax_calls (S : ShortLived.Signer) : Nonempty (Calls (small S lax)) := by
  refine ⟨callsWith ⟨le_rfl, (by decide : 4 ≤ 128)⟩ (fun g a => ⟨fun x => g (.h x), fun _ => a.2, fun _ _ => none, fun _ _ _ _ => none,
    fun _ pk _ σ => decide (fix 32 pk ≠ a.1 ∧ σ.length = 3309)⟩) (fun g a => ⟨nofun, nofun, nofun, nofun, fun _ _ _ _ h => ?_⟩)
    (fun _ _ _ _ => rfl) (fun g a pk m σ => ?_) (fun _ _ _ _ _ => id) fun g a t M σ h => ((of_decide_eq_true h).1 (seed_encode _)).elim⟩
  · exact (of_decide_eq_true h).2.trans_le (by decide)
  · unfold Keys.check
    split_ifs with c <;> refine congrArg PMF.pure ?_ <;> simp [c]

/-! ## FIPS 204 -/

omit [Lock] in
theorem standard_sized (X : Xof) : Sized (standardAnswers X) := by
  have sg {n sk m r σ} (h : σ ∈ (standardAnswers X).sign n sk m r) : σ.length = (Mldsa.par (setFrom n)).sigLen := by
    have h : (if _ then _ else none) = some σ := h
    split at h
    exacts [Refine.Nilas.Code.sign_length (Refine.RangeKeys.stock_par _) h, nomatch h]
  refine ⟨fun n _ k h => ?_, fun _ k h => ?_, fun n _ _ _ _ h => ?_, fun _ _ _ _ _ h => sg h, fun n _ _ _ h => ?_⟩
  · have := Refine.RangeKeys.keyGen_len _ (Option.filter_eq_some_iff.1 h).1; have := Refine.RangeKeys.lens (setFrom n); omega
  · obtain ⟨a, b⟩ := Refine.RangeKeys.keyGen_len _ (Option.filter_eq_some_iff.1 h).1
    exact ⟨a, by rw [b]; decide⟩
  · have := sg h; have := Refine.RangeKeys.lens (setFrom n); omega
  · simp only [standardAnswers] at h
    split_ifs at h <;> replace h := of_decide_eq_true h
    · have := (Refine.Mldsa.Verifier.verifyMu_needs h).2.1; have : _ ∧ _ ∧ ml65.sigLen ≤ _ := Refine.RangeKeys.lens .MlDsa65; omega
    · have := (Refine.Mldsa.Verifier.verifyMu_needs h.2).2.1; have := Refine.RangeKeys.lens (setFrom n); omega
theorem standard_is (g : Y.Table) (X : Xof) : Refine.Nilas.IsStandard X (oraclesWith g (standardAnswers X)).toRange.toOracles where
  h _ _ := rfl
  mat ρ A h := by
    show matrixOf X.G _ ρ = _
    rw [matrixOf, expandA_congr (X := ⟨fun _ _ => 0, X.G⟩) (X' := X) rfl, Option.mem_def.1 h]; rfl
  keygen s _ := by simp only [oraclesWith, standardAnswers, setFrom_setNo]
  sign s _ _ _ := by simp only [oraclesWith, standardAnswers, setFrom_setNo]
  verify s _ _ _ := by
    simp only [oraclesWith, standardAnswers, if_neg (Refine.Nilas.Code.not_zero s), setFrom_setNo, decide_eq_true_eq]
  stock _ _ _ := by simp only [oraclesWith, standardAnswers, if_true, decide_eq_true_eq]
/-- The model's verifier reads inputs that the protocol hashes. -/
theorem accepts_hashed (g : Y.Table) (X : Xof) (e : ∀ x, Hashed x → X.out x = g (.h x)) (k : PK) (M : Bytes) (s : Sig)
    (l : s.ct.length ≤ 1952) : Common.fixed g (accepts Views.hashH 55 k (Nilas.formatted [] M) s) =
      Common.fixed X.out (accepts (call : Bytes → Common.P Out) 55 k (Nilas.formatted [] M) s) := by
  rw [fixed_accepts, e k.encode (.inl k.length_encode.le), e _ (Refine.Nilas.Code.hashed_formatted ..), e s.ct (.inl l),
    e _ (.inl (by rw [List.length_append, Refine.Nilas.Code.take_len, Common.w1Encode_form, Common.bitPack, List.length_ofFn]; decide))]
  rfl
omit [Lock] in
theorem standard_65 (X : Xof) (pk m σ : Bytes) :
    ((standardAnswers X).verify 65 pk m σ = true) = (Mldsa.Filled ml65 pk ∧ verifyInternal ml65 X Mldsa.used pk m σ = some true) := by
  simp only [standardAnswers, setFrom, Mldsa.par, if_neg (show (65 : ℕ) ≠ 0 by decide), decide_eq_true_eq]
omit [Lock] in
theorem standard_0 (X : Xof) (pk m σ : Bytes) :
    ((standardAnswers X).verify 0 pk m σ = true) = (verifyInternal ml65 X Mldsa.used pk m σ = some true) := by
  simp only [standardAnswers, if_true, decide_eq_true_eq]
variable {Λ : Layout} {G : Stream}
theorem standard_verify (hK : Y.K = .drawing (programs G Λ ml65) fun a => programs (setG G a) Λ ml65) (g : Y.Table) (a pk m σ) :
    Common.fixed g (onH (Y.K.check a pk m σ)) = PMF.pure
      ((standardAnswers (xofOf (Λ.long fun x => g (.h x)) (setG G a))).verify 65 pk m σ = true) := by
  rw [fixed_onH, hK, Keys.check, standard_65]
  generalize (fun x => g (.h x)) = h
  split_ifs with c
  · rw [Keys.drawing]; dsimp only; rw [Common.Hop.fixed_map, (programs_standard (setG G a) Λ ml65 h).2.2 pk m σ, PMF.pure_map]
  rw [Keys.drawing]; dsimp only
  rw [Common.Hop.fixed_map, (programs_standard G Λ ml65 h).2.2 pk m σ, PMF.pure_map]
  refine congrArg PMF.pure (propext (and_congr_right' ?_))
  by_cases l : pk.length = 1952
  · obtain ⟨l, e⟩ := Refine.Nilas.Code.seed_part (x := pk) (by omega)
    have eA := Refine.Nilas.Code.expandA_apart (p := ml65) (b := Mldsa.used) (H := (xofOf (Λ.long h) G).H) (setAt_setG G a).2
      (xofOf (Λ.long h) G).H l (e ▸ c)
    exact (congrArg (· = some true) (Refine.Nilas.Code.verify_seed (M := m) (sig := σ) (by rewrite [Fips204.pkDecode_form]; exact eA))).symm.to_iff
  · exact ⟨fun v => (l (Refine.Nilas.Code.len_of_verify v)).elim, fun v => (l (Refine.Nilas.Code.len_of_verify v)).elim⟩
theorem standard_stock (g : Y.Table) (a t M σ) (v : (standardAnswers (xofOf (Λ.long fun x => g (.h x)) (setG G a))).verify 0
    (PK.of a t).encode (Nilas.formatted [] M) σ = true) :
    Common.fixed g (accepts Views.hashH 55 (PK.of a t) (Nilas.formatted [] M) (sigOf σ)) = PMF.pure True := by
  rw [standard_0] at v
  have l := (PK.of a t).length_encode
  obtain ⟨-, -, hc⟩ := Refine.Nilas.Code.of_verify v
  obtain ⟨A, hA, eA⟩ := (setAt_setG G a).1
  have hA : A ∈ expandA ml65 (xofOf (Λ.long fun x => g (.h x)) (setG G a)) Mldsa.used (pkDecode ml65 (PK.of a t).encode).1 := by
    rw [← (Refine.Nilas.Code.seed_pk l).2.2, seed_encode,
      expandA_congr (X := xofOf _ (setG G a)) (X' := ⟨fun _ _ => 0, setG G a⟩) rfl]
    exact hA
  obtain ⟨-, ct, z, h, d, acc⟩ := (Fips204.agrees _ _ _ _ σ A (by decide) l hA hc).1 v
  obtain ⟨e1, e2⟩ := PK.encode_inj (encode_toPK l A)
  have key : toPK (PK.of a t).encode A = PK.of a t := (congrArg₂ (PK.mk · (toMat A) ·) e1 e2).trans (by rw [eA]; rfl)
  have sig : sigOf σ = toSig ct z h := by rw [sigOf, d]; rfl
  rw [sig, accepts_hashed g _ (fun x hx => out_long _ _ hx) _ _ _ ?_, ← acc, key]
  show ct.length ≤ _
  rw [show ct = (sigDecode ml65 σ).1 by rw [d], Fips204.sigDecode_form]
  exact (List.length_take_le _ _).trans (by decide)
omit [Lock] in
theorem stockLive : StockLive := fun Λ G => by
  have rd := Refine.Nilas.Code.calls_readLong Λ
  refine ⟨setG G, programs G Λ ml65, fun a => programs (setG G a) Λ ml65, programs_standard G Λ _,
    fun a => ⟨setAt_setG G a, programs_standard _ Λ _⟩, ⟨?_, fun sk m => ?_, fun a pk m σ => ?_⟩, fun Y hK ok =>
    ⟨callsWith ok (fun g a => standardAnswers (xofOf (Λ.long fun x => g (.h x)) (setG G a))) (fun _ _ => standard_sized _)
      (fun g a x hx => out_long _ (setG G a) hx) (standard_verify hK)
      (fun _ _ _ _ _ v => by rw [standard_65] at v; rw [standard_0]; exact v.2) standard_stock, fun g a => standard_is g _⟩⟩
  · exact Prog.Calls.sample_bind fun _ => (calls_keyGenP rd _).map.map.mono (by decide)
  · exact Prog.Calls.sample_bind fun _ => (calls_signP rd _ _ _).mono (by decide)
  · unfold Keys.check
    split_ifs <;> exact (calls_verifyP rd _ _ _).map.map.mono (by decide)

end Refine.Freshet.Code
