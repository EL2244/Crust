import Refine.Glaze.Proof.Steer
/-! # More on the public part of a key -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

/-- The claim Publics, with rho and the length of t1. -/
theorem publics_more (f rho) (t1 t0 : Slice Ints) : let P := par (setOf f)
    P.k ≤ t1.length → (∀ x ∈ t1.val, ∀ v ∈ ip x, 0 ≤ v ∧ v < 2 ^ 10) → fips.Public.from_parts f rho t1 t0 ⦃ p =>
      p.rho = rho ∧ p.t1.val.length = P.k ∧ vi p.t1.val P.k = .ofFn fun r => ip t1.val[r.val]! ⦄ := by
  intro P hk ht
  have k8 := (k_le f).2
  have len : P.pkLen = 32 + 320 * P.k := by cases f <;> decide
  have lt (r : ℕ) (hr : r < P.k) (i : ℕ) (hi : i < 256) : 0 ≤ ((t1.val[r]!).val[i]!).val ∧ ((t1.val[r]!).val[i]!).val < 2 ^ 10 := by
    have hr' : r < t1.val.length := hr.trans_le hk
    rw [← ip_get _ _ hi, getElem!_pos _ r hr']
    exact ht _ (List.getElem_mem _) _ (Vector.getElem_mem hi)
  unfold fips.Public.from_parts
  simp only [format_set, bind_tc_ok, lift]
  step as ⟨k, ek⟩
  step with Mldsa.expand_a_exact (setOf f) rho as ⟨a, ha, _⟩
  refine spec_bind (?_ : WP.spec _ fun v : Vec Poly => Has u32 v.val P.k fun r i => ((t1.val[r]!).val[i]!).val) fun high hh => ?_
  · unfold fips.Public.from_parts_loop0
    refine index_loop _ (fun n (v : Vec Poly) => Has u32 v.val n fun r i => ((t1.val[r]!).val[i]!).val) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · rintro r it it' v hr e ⟨h1, h2⟩
      have hr : r.val < P.k := ek ▸ hr
      simp only [fips.Public.from_parts_loop0.body, e, bind_tc_ok]
      unfold fips.Public.from_parts_loop0_loop0
      refine spec_bind (fill_loop _ (fun i (y : U32) => (y.val : ℤ) = ((t1.val[r.val]!).val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
      · intro i it it' y _ hi e _ _
        have hi : i.val < 256 := hi
        simp only [fips.Public.from_parts_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_read t1 r (hr.trans_le hk) as ⟨b, eb⟩
        step with Mldsa.read_spec b i hi as ⟨z, ez⟩
        have := lt _ hr _ hi
        rw [← eb, ← ez] at this ⊢
        step as ⟨y', ey⟩
        refine ⟨_, ?_, by rw [ey]⟩
        rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      · intro it it' y e; simp [fips.Public.from_parts_loop0_loop0.body, e]
      · rintro p ⟨hp, -⟩
        step as ⟨v', ev⟩
        refine ⟨_, rfl, by rw [ev]; simp [h1], fun x hx i hi => ?_⟩
        rw [ev]
        by_cases c : x = r.val
        · rw [c, getElem!_pos (v.val ++ [p]) _ (by simp [h1]), List.getElem_append_right (by omega)]
          simp only [h1, Nat.sub_self, List.getElem_cons_zero]
          exact hp i (Nat.zero_le _) hi
        · rw [getElem!_pos (v.val ++ [p]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val x (by omega)]
          exact h2 x (by omega) i hi
    · rintro it it' v e h
      simp only [fips.Public.from_parts_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ek ▸ h⟩
  have under (m : ℕ) (hm : 1024 ≤ m) : Mldsa.AllUnder m high.val P.k := ⟨hh.1.ge, fun r hr i hi => by
    have := hh.2 r hr i hi; have := lt r hr i hi; dsimp only [u32] at *; omega⟩
  have eV : vi high.val P.k = .ofFn fun r => ip t1.val[r.val]! := Vector.ext fun r hr => by
    rw [vi, Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact Mldsa.ri_ext fun i hi => (hh.2 r hr i hi).trans (ip_get _ _ hi).symm
  obtain ⟨back, pl⟩ := pk_back P (bytes rho.val) (by simp) (.ofFn fun r => ip t1.val[r.val]!) fun r i => by
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, ip_get]; exact lt _ r.2 _ i.2
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun pk ⟨_, lp⟩ => ?_
  simp only [alloc.vec.Vec.deref_mut]
  have lp' : pk.slice.val.length = P.pkLen := by rw [← en, ← lp]; rfl
  step with Mldsa.pk_encode_spec (setOf f) rho (alloc.vec.Vec.deref high) pk.slice (by rw [deref_val]; exact under _ le_rfl) lp'.ge as ⟨s5, w5⟩
  rw [deref_val, eV] at w5
  have e5 := w5.whole (by rw [pl, lp', len])
  step as ⟨tr, etr⟩
  step with alloc.slice.Slice.to_vec_spec _ t0 (fun x _ => clone_array core.clone.CloneI64 (fun _ => rfl) x) as ⟨v, ev⟩
  exact ⟨hh.1, eV⟩

end Refine.Glaze.Steer
