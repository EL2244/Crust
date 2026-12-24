import Refine.RangeKeys.Statement.Bodies
import Refine.RangeKeys.Proof.Hash
import Refine.Nilas.Proof.Bodies
import Refine.Nilas.Proof.Game.Plan
import Fips204.Proof.Claims
/-! # The bodies meet Runs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Spec
open Refine.Nilas (standardOracles real_runs real_isReal)
open Refine.Nilas.Code (value value_ok)
open Refine.Mldsa (par)

section Lengths
open Fips204
variable {p : Params}
theorem sigEncode_len (ct : Bytes) (z : Vector R p.l) (h : Vector R2 p.k) :
    (sigEncode p ct z h).length = ct.length + p.l * (32 * bitlen (p.gamma1 - 1 + p.gamma1)) + (p.omega + p.k) := by
  simp only [sigEncode, List.length_append, length_flatMap_const _ _ _ (fun w => bitPack_length w _ _), Vector.length_toList,
    hintBitPack_length]
  ring
theorem attempt_ct {X : Xof} {b A s1 s2 t0 mu rho kappa} {a : Bytes × Vector Rq p.l × Vector R2 p.k}
    (e : attempt p X b A s1 s2 t0 mu rho kappa = some (some a)) :
    a.1.length = p.lambda / 4 := by
  unfold attempt at e
  obtain ⟨c, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split_ifs at e <;> cases e
  exact h_length _ _
theorem signMu_len (hp : Stock p) {X : Xof} {b sk mu rnd σ} (e : signMu p X b sk mu rnd = some σ) : σ.length = p.sigLen := by
  unfold signMu at e
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, ha, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨t, -, ht, -⟩ := (attempts_eq_some _ _ _ _).1 ha
  rw [sigEncode_len, attempt_ct ht, (zWidth hp).1, Params.sigLen]
  ring
theorem stock_par (s : mldsa.params.Set) : Stock (par s) := by cases s <;> simp [par, Stock]
theorem keyGen_len (s : mldsa.params.Set) {X : Xof} {b xi k} (e : keyGen (par s) X b xi = some k) :
    k.1.length = (par s).pkLen ∧ k.2.length = (par s).skLen :=
  let h := (correct _ (stock_par s) X b k.1 k.2).1 xi e; ⟨h.1, h.2.1⟩
theorem lens (s : mldsa.params.Set) : (par s).pkLen ≤ 2592 ∧ (par s).skLen ≤ 4896 ∧ (par s).sigLen ≤ 4627 := by
  obtain ⟨h1, h2, h3⟩ := lengths
  cases s <;> simp only [par] <;> simp_all
end Lengths

open Classical in
/-- The standards' functions, with ML-KEM's calls read as functions of their bytes. -/
def realOracles (K : Kem) : Oracles where
  toOracles := standardOracles fun _ => 0
  values l x head k := ((candidate (Fips204.Keccak.cshake256 l x) head
    (Nat.nth (fun j => candidate (Fips204.Keccak.cshake256 l x) head j < q) k) : ℕ) : Fq)
  kemKey b := if h : ∃ s : A64, bytes s.val = b then (value (K.key h.choose)).elim (zeros 1568) fun k => bytes k.val else zeros 1568
  kemValid b := if h : ∃ k : Slice U8, bytes k.val = b then (value (K.valid h.choose)).getD false else false
  encaps a r := if h : ∃ e : Slice U8 × A32, bytes e.1.val = a ∧ bytes e.2.val = r then
      ((value (K.encaps h.choose.1 h.choose.2)).getD none).map fun y => (bytes y.1.val, bytes y.2.val) else none
  decaps s c := if h : ∃ e : A64 × Std.Array U8 1568#usize, bytes e.1.val = s ∧ bytes e.2.val = c then
      (value (K.decaps h.choose.1 h.choose.2)).elim (zeros 32) fun k => bytes k.val else zeros 32

theorem slice_inj {a b : Slice U8} (h : bytes a.val = bytes b.val) : a = b := (Slice.eq_iff a b).2 (bytes_injective h)
theorem array_inj {n : Usize} {a b : Std.Array U8 n} (h : bytes a.val = bytes b.val) : a = b :=
  Aeneas.Std.Array.ext _ _ (bytes_injective h)

theorem real_lengths (K : Kem) (hK : K.Returns) : Code.Lengths (realOracles K) := by
  refine ⟨fun s => ?_, fun a r y hy => ?_, fun s c => ?_, fun n seed k hk => ?_, fun seed k hk => ?_, fun n sk m r σ hσ => ?_,
    fun sk m r _ σ hσ => ?_, fun n pk m σ hv => ?_⟩
  · simp only [realOracles]; split
    · rename_i h; obtain ⟨k, e, hk⟩ := spec_imp_exists (hK.1 h.choose)
      rw [value_ok e, Option.elim_some, bytes_length, hk]
    · exact List.length_replicate ..
  · simp only [realOracles] at hy; split at hy
    · rename_i h; obtain ⟨z, e, hz⟩ := spec_imp_exists (hK.2.2.1 h.choose.1 h.choose.2)
      rw [value_ok e, Option.getD_some] at hy
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨by rw [bytes_length]; exact hz w hw, by rw [bytes_length]; exact w.2.property⟩
    · cases hy
  · simp only [realOracles]; split
    · rename_i h; obtain ⟨k, e, -⟩ := spec_imp_exists (hK.2.2.2 h.choose.1 h.choose.2)
      rw [value_ok e, Option.elim_some, bytes_length]; exact k.property
    · exact List.length_replicate ..
  · have := keyGen_len (Refine.Nilas.setOf n) (Option.filter_eq_some_iff.1 hk).1; have := lens (Refine.Nilas.setOf n); omega
  · have := keyGen_len (Refine.Nilas.setOf 87) (Option.filter_eq_some_iff.1 hk).1
    have e : Refine.Nilas.setOf 87 = .MlDsa87 := rfl
    rw [e] at this
    obtain ⟨-, -, h3⟩ := Fips204.lengths
    simp only [par, Prod.mk.injEq] at this h3
    omega
  · simp only [realOracles, standardOracles] at hσ; split_ifs at hσ
    swap; · cases hσ
    have := signMu_len (stock_par (Refine.Nilas.setOf n)) hσ; have := lens (Refine.Nilas.setOf n); omega
  · simp only [realOracles, standardOracles] at hσ; split_ifs at hσ
    swap; · cases hσ
    rw [signMu_len (stock_par (Refine.Nilas.setOf 87)) hσ]
    obtain ⟨-, -, h3⟩ := Fips204.lengths
    simp only [Prod.mk.injEq] at h3
    exact h3.2.2
  · simp only [realOracles, standardOracles] at hv
    split_ifs at hv <;> replace hv := of_decide_eq_true hv
    · have := (Refine.Mldsa.Verifier.verifyMu_needs hv).2.1; have : _ ∧ _ ∧ Fips204.ml65.sigLen ≤ _ := lens .MlDsa65; omega
    · have := (Refine.Mldsa.Verifier.verifyMu_needs hv.2).2.1; have := lens (Refine.Nilas.setOf n); omega

theorem joins : Joins := fun hq K hK => by
  refine ⟨realOracles K, real_isReal _, ⟨real_runs _, fun l x head n h1 h2 => ?_, fun _ => rfl, fun k => ?_, fun s => ?_,
    fun k r => ?_, fun s c => ?_, ?_, ?_, ?_⟩, real_lengths K hK⟩
  · exact @hashes { toExt := Refine.Nilas.made } l x head n h1 h2 (hq _ _ _)
  · obtain ⟨v, e, -⟩ := spec_imp_exists (hK.2.1 k)
    show K.valid k = _
    have h : ∃ k' : Slice U8, bytes k'.val = bytes k.val := ⟨k, rfl⟩
    have c := slice_inj h.choose_spec
    have : (realOracles K).kemValid (bytes k.val) = v := by
      simp only [realOracles]
      rw [dif_pos h, c, value_ok e]; rfl
    rw [this]; exact e
  · obtain ⟨k, e, hk⟩ := spec_imp_exists (hK.1 s)
    have h : ∃ s' : A64, bytes s'.val = bytes s.val := ⟨s, rfl⟩
    show K.key s ⦃ _ ⦄
    rw [e]
    refine (spec_ok _).2 ⟨?_, hk⟩
    simp only [realOracles]
    rw [dif_pos h, array_inj h.choose_spec, value_ok e]; rfl
  · obtain ⟨y, e, hy⟩ := spec_imp_exists (hK.2.2.1 k r)
    have h : ∃ e : Slice U8 × A32, bytes e.1.val = bytes k.val ∧ bytes e.2.val = bytes r.val := ⟨(k, r), rfl, rfl⟩
    show K.encaps k r ⦃ _ ⦄
    rw [e]
    refine (spec_ok _).2 ⟨?_, hy⟩
    simp only [realOracles]
    rw [dif_pos h, slice_inj h.choose_spec.1, array_inj h.choose_spec.2, value_ok e]; rfl
  · obtain ⟨k, e, -⟩ := spec_imp_exists (hK.2.2.2 s c)
    have h : ∃ e : A64 × Std.Array U8 1568#usize, bytes e.1.val = bytes s.val ∧ bytes e.2.val = bytes c.val := ⟨(s, c), rfl, rfl⟩
    show K.decaps s c ⦃ _ ⦄
    rw [e]
    refine (spec_ok _).2 ?_
    simp only [realOracles]
    rw [dif_pos h, array_inj h.choose_spec.1, array_inj h.choose_spec.2, value_ok e]; rfl
  · exact fun s k hk => ((real_lengths K hK).once s k hk).1
  · exact (real_lengths K hK).made
  · exact (real_lengths K hK).taken

end Refine.RangeKeys
