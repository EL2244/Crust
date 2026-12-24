import Refine.Freshet.Statement.Prepare.Played
import Refine.Freshet.Witness.Calls.Bodies
import Refine.RangeKeys.Proof.Honest.Real
/-! # The crate's own bodies meet the premises of an honest run -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64 array_inj slice_inj)
open Refine.RangeKeys.Spec (zeros)
open Refine.Nilas.Code (value_ok)

theorem bodiesMeet : BodiesMeet := fun hq K Q hK good => by
  obtain ⟨O, re, R, L⟩ := Refine.RangeKeys.joins hq K.kem hK.1
  obtain ⟨m3, m4⟩ := Refine.RangeKeys.Honest.standards_meet re
  have f64 : ∀ s : A64, List.ofFn (fix 64 (bytes s.val)) = bytes s.val := fun s => ofFn_fix 64 _ (by simp)
  have f32 : ∀ s : A32, List.ofFn (fix 32 (bytes s.val)) = bytes s.val := fun s => ofFn_fix 32 _ (by simp)
  let D (s c : Bytes) : Bytes := if h : ∃ e : A64 × Slice U8, bytes e.1.val = s ∧ bytes e.2.val = c then
    (Refine.Nilas.Code.value (K.decaps h.choose.1 h.choose.2)).elim (zeros 32) fun k => bytes k.val else zeros 32
  have dec (s : A64) (c : Slice U8) : K.decaps s c ⦃ k => bytes k.val = D (bytes s.val) (bytes c.val) ⦄ := by
    obtain ⟨k, e, -⟩ := spec_imp_exists (hK.2 s c)
    have h : ∃ e : A64 × Slice U8, bytes e.1.val = bytes s.val ∧ bytes e.2.val = bytes c.val := ⟨(s, c), rfl, rfl⟩
    rw [e]
    refine (spec_ok _).2 ?_
    simp only [D]
    rw [dif_pos h, array_inj h.choose_spec.1, slice_inj h.choose_spec.2, value_ok e]; rfl
  have len (s c : Bytes) : (D s c).length = 32 := by
    simp only [D]; split
    · rename_i h; obtain ⟨k, e, -⟩ := spec_imp_exists (hK.2 h.choose.1 h.choose.2)
      rw [value_ok e, Option.elim_some, bytes_length]; exact k.property
    · exact List.length_replicate ..
  let O' : Oracles := ⟨{ O with
    kemKey := fun s => O.kemKey (List.ofFn (fix 64 s)), encaps := fun k r => O.encaps k (List.ofFn (fix 32 r)), decaps := D }, rowScore⟩
  have key := fun s : A64 => f64 s ▸ R.kemKey s
  have enc := fun (k : Slice U8) (r : A32) => f32 r ▸ R.encaps k r
  refine ⟨O', re, rfl, ⟨⟨R.nilas, R.values, R.opens, R.valid, key, enc, fun s c => to_slice_val c ▸ dec s c.to_slice, R.once, R.made,
    R.taken⟩, R.valid, key, enc, dec, row_score_spec⟩, fun g ex => ⟨⟨⟨fun _ => L.kemKey _, fun _ _ => L.encaps _ _, len, L.keys, L.once,
      L.made, L.full, L.taken⟩, fun s r => ?_, m3, m4 .MlDsa65, ex⟩, fun e => ⟨re.h, ?_⟩⟩, fun s k hk m r σ hσ => ?_⟩
  · obtain ⟨k, e, hk, -⟩ := spec_imp_exists (R.kemKey (arr 64#usize (fix 64 s)))
    obtain ⟨v, y, hy⟩ := good _ (arr 32#usize (fix 32 r)) k e
    obtain ⟨z, ez, hz, -⟩ := spec_imp_exists (R.encaps k.deref (arr 32#usize (fix 32 r)))
    have a64 : bytes (arr 64#usize (fix 64 s)).val = List.ofFn (fix 64 s) := bytes_arr 64#usize _
    have a32 : bytes (arr 32#usize (fix 32 r)).val = List.ofFn (fix 32 r) := bytes_arr 32#usize _
    have dv : k.deref.val = k.val := deref_val k
    rw [a64] at hk; rw [a32, dv, hk] at hz
    have w := R.valid k.deref
    rw [dv, hk] at w
    refine ⟨?_, ?_⟩
    · have : (ok true : Result Bool) = ok _ := v.symm.trans w
      have t : true = O.kemValid (O.kemKey (List.ofFn (fix 64 s))) := by simpa using this
      exact t.symm
    · have : z = some y := by simpa using ez.symm.trans hy
      show (O.encaps _ _).isSome
      rw [← hz, this]; rfl
  · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 ex
    exact ⟨A, hA, e.trans (re.mat _ A hA)⟩
  · obtain ⟨c1, c2⟩ := Fips204.Main.correct Fips204.ml65 (.inr (.inl rfl)) Fips204.real Refine.Mldsa.used k.1 k.2
    obtain ⟨made, full⟩ := Option.filter_eq_some_iff.1 ((re.keygen .MlDsa65 s).symm.trans hk)
    obtain ⟨-, l, paired⟩ := c1 _ made
    have e := ((re.sign .MlDsa65 k.2 m r).trans (if_pos l)).symm.trans hσ
    exact ⟨(Refine.RangeKeys.signMu_len (.inr (.inl rfl)) e).trans (by decide +kernel),
      (re.verify .MlDsa65 ..).2 ⟨of_decide_eq_true full, (c2 l paired m _ [] [] σ).2.1 e⟩⟩

end Refine.Freshet.Prepare.Honest
