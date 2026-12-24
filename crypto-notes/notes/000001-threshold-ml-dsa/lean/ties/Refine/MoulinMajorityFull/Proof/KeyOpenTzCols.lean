import Refine.MoulinMajorityFull.Proof.FipsMatrix
import Refine.MoulinMajorityFull.Proof.KeyOpenPure
open Common
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Shared.Games.Rust Refine.MoulinMajorityFull.Fips

theorem fin_row (j : Fin 6) (i : ℕ) (hi : i < 256) :
    (⟨256 * j.val + i, by omega⟩ : Fin (6 * 256)).divNat = j ∧ (⟨256 * j.val + i, by omega⟩ : Fin (6 * 256)).modNat = ⟨i, hi⟩ := by
  constructor <;> apply Fin.ext <;> simp only [Fin.coe_divNat, Fin.coe_modNat] <;> omega

theorem coefficients_loop0_spec {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} (h : MatrixIs m rho A)
    (j c : Usize) (j' : Fin 6) (c' : Fin 5) (hj : j.val = j') (hc : c.val = c') (entry : alloc.vec.Vec field.Fq)
    (he : entry.val = []) :
    key.coefficients_loop0 ⟨0#usize, 256#usize⟩ m j c entry ⦃ r => Holds r.val 256 (Fips.wide (Ntt.ntt (A j' c'))) ⦄ := by
  unfold key.coefficients_loop0
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fq) => Holds s.val k (Fips.wide (Ntt.ntt (A j' c')))) _ _ _ _
    (by simp) (by rw [he]; exact holds_nil _) ?_ ?_
  · intro i it it' s hi e hs
    have hi' : i.val < 256 := by simpa using hi
    unfold key.coefficients_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    obtain ⟨fd, fm⟩ := fin_row j' i.val hi'
    step with entry_spec h i2 c ⟨256 * j'.val + i.val, by omega⟩ c' (by rw [e2, e1, hj]) hc as ⟨f, hf⟩
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, ?_⟩
    rw [hs']
    refine hs.push ?_
    rw [hf, fd, fm, Fips.wide_lt _ hi']
  · intro it it' s e hs
    unfold key.coefficients_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa using hs⟩

theorem coefficients_loop1_spec (entry : alloc.vec.Vec field.Fq) (f : ℕ → Fq) (he : Holds entry.val 256 f)
    (s : alloc.vec.Vec I64) (hs : s.val = []) :
    key.coefficients_loop1 ⟨0#usize, 256#usize⟩ entry s ⦃ r => ints r.val = (List.range 256).map fun i => (f i).valMinAbs ⦄ := by
  unfold key.coefficients_loop1
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec I64) => ints s.val = (List.range k).map fun i => (f i).valMinAbs)
    _ _ _ _ (by simp) (by simp [hs, ints]) ?_ ?_
  · intro i it it' s hi e hs
    have hi' : i.val < 256 := by simpa using hi
    have hl : i.val < entry.val.length := by rw [he.1]; exact hi'
    unfold key.coefficients_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hxv : x.val = (f i.val).val := by rw [hx]; exact he.get hl
    have hxo : FqOk x := by unfold FqOk; rw [hxv]; exact ZMod.val_lt _
    step with centred_spec x hxo as ⟨y, hy⟩
    step as ⟨s', hs'⟩
    · have := congrArg List.length hs
      simp [ints] at this
      scalar_tac
    refine ⟨s', rfl, ?_⟩
    rw [hs', ints, List.map_append, ← ints, hs, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, hy]
    congr 2
    unfold fqOf
    rw [hxv, ZMod.natCast_zmod_val]
  · intro it it' s e hs
    unfold key.coefficients_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa using hs⟩

@[step] theorem coefficients_spec {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} (h : MatrixIs m rho A)
    (j c : Usize) (j' : Fin 6) (c' : Fin 5) (hj : j.val = j') (hc : c.val = c') :
    key.coefficients m j c ⦃ r => IntsAre r.val fun i : Fin 256 => (A j' c' i).valMinAbs ⦄ := by
  unfold key.coefficients
  step with coefficients_loop0_spec h j c j' c' hj hc (alloc.vec.Vec.with_capacity field.Fq 256#usize) rfl as ⟨e1, he1⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with entries_out j' c' (he1.below fun i => by rw [Fips.wide_val]) as ⟨s1, hs1⟩
  step with coefficients_loop1_spec { slice := s1 } (Fips.wide (A j' c')) (below_iff.1 hs1) (alloc.vec.Vec.with_capacity I64 256#usize) rfl as ⟨r, hr⟩
  unfold IntsAre
  refine hr.trans (List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [Fips.wide_lt _ (by rw [List.length_map, List.length_range] at h1; exact h1)]

end Refine.MoulinMajorityFull
