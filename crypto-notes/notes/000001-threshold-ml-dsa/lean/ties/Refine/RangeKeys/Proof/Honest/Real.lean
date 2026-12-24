import Refine.RangeKeys.Proof.Honest.Plan
import Refine.RangeKeys.Proof.Bodies
import Refine.RangeKeys.Proof.Quiet
import Refine.Nilas.Proof.Signs.Real
import Fips204.Main
/-! # The crate's own bodies meet the premises of an honest run -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Fips204
open Refine.Nilas (IsReal setNo)

theorem standards_meet {O : Oracles} (hr : IsReal O.toOracles) :
    (∀ s, ∀ k ∈ O.keygen 87 s, ∀ m r, ∀ σ ∈ O.sign 87 k.2 m r, O.verify 87 k.1 m σ = true) ∧
    ∀ s k m, O.verify (setNo s) k m [] = false := by
  refine ⟨fun s k hk m r σ hσ => ?_, fun s k m => Bool.eq_false_iff.2 fun c => ?_⟩
  swap
  · have e := ((hr.verify s k m []).1 c).2
    unfold verifyInternal verifyMu at e
    rw [if_pos (.inr (by cases s <;> decide +kernel))] at e
    cases e
  obtain ⟨c1, c2⟩ := Fips204.Main.correct ml87 (.inr (.inr rfl)) real Refine.Mldsa.used k.1 k.2
  obtain ⟨made, full⟩ := Option.filter_eq_some_iff.1 ((hr.keygen .MlDsa87 s).symm.trans hk)
  obtain ⟨-, l, paired⟩ := c1 _ made
  have e := ((hr.sign .MlDsa87 k.2 m r).trans (if_pos l)).symm.trans hσ
  exact (hr.verify .MlDsa87 ..).2 ⟨of_decide_eq_true full, (c2 l paired m _ [] [] σ).2.1 e⟩

theorem inner_seed {O : Oracles} {X : Ext} (hX : Runs X O) {s seed id} (e : keygen.Identity.from_seed s seed = ok (some id)) :
    nilas.certificate.Identity.from_seed s seed = ok (some id) := by
  obtain ⟨r, er, -⟩ := spec_imp_exists (Refine.Nilas.from_seed_spec hX.nilas s seed)
  unfold keygen.Identity.from_seed at e
  rw [er] at e ⊢
  cases r <;> simpa using e
theorem bodiesMeet : BodiesMeet := fun hq hw K hK good => by
  obtain ⟨O, re, R, L⟩ := joins hq K hK
  obtain ⟨m3, m4⟩ := standards_meet re
  have f64 : ∀ s : A64, List.ofFn (fix 64 (bytes s.val)) = bytes s.val := fun s => ofFn_fix 64 _ (by simp)
  have f32 : ∀ s : A32, List.ofFn (fix 32 (bytes s.val)) = bytes s.val := fun s => ofFn_fix 32 _ (by simp)
  let O' : Oracles :=
    { O with kemKey := fun s => O.kemKey (List.ofFn (fix 64 s)), encaps := fun k r => O.encaps k (List.ofFn (fix 32 r)) }
  have R' : Runs (made K) O' := ⟨R.nilas, R.values, R.opens, R.valid, fun s => by simp only [O', f64]; exact R.kemKey s,
    fun k r => by simp only [O', f32]; exact R.encaps k r, R.decaps, R.once, R.made, R.taken⟩
  refine ⟨O', re, fun domain list grp e ex => ?_, fun s seed id hs e =>
    (Refine.Nilas.Signs.realSigns O.toOracles re).2 _ s seed id R.nilas hs (inner_seed R e)⟩
  obtain ⟨r, er, hs⟩ := spec_imp_exists ((groups O').1 (X := made K) domain list hw R')
  obtain rfl : r = .Ok grp := by simpa using er.symm.trans e
  dsimp only at hs
  split_ifs at hs
  obtain ⟨grp', e', -, -, is⟩ := hs
  cases e'
  refine ⟨_, ⟨hw, R', is⟩, re.h, ⟨fun _ => L.kemKey _, fun _ _ => L.encaps _ _, L.decaps, L.keys, L.once, L.made, L.full, L.taken⟩,
    ?_, fun s r => ?_, m3, fun k m => ?_⟩
  · rw [← ofFn_fixed 32 grp.basis.rho.val (by simp), is.rho] at ex
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 ex
    exact ⟨A, hA, re.mat _ A hA⟩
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
  · rcases is.ok.2.2.2.1 with e | e <;> rw [e]
    exacts [m4 .MlDsa65 k m, m4 .MlDsa87 k m]

end Refine.RangeKeys.Honest
