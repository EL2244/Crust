import Refine.SeedEngine.Proof.Rings.Sizes
/-! # The Verdict of a round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable (P : Plan)

@[step] theorem verdict_in_spec (r : Usize) : runs.Plan.verdict_in P r ⦃ c => c.map (·.val) = verdictIn P r.val ⦄ := by
  unfold runs.Plan.verdict_in runs.Plan.verdict_in_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) =
    ((List.range k).filter fun c => (checkOf P c).verdict.val = r.val).getLast?) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e I
    have hi : i.val < P.checks.val.length := by simpa using hi
    simp only [runs.Plan.verdict_in_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    have : checkOf P i.val = c := by rw [checkOf, getElem!_pos P.checks.val _ hi, hc]
    rw [List.range_succ, List.filter_append]
    split
    · rename_i h; exact (spec_ok _).2 ⟨_, rfl, by simp [this, h]⟩
    · rename_i h
      have h : ¬ c.verdict.val = r.val := fun x => h (UScalar.eq_of_val_eq x)
      exact (spec_ok _).2 ⟨_, rfl, by simpa [this, h] using I⟩
  · intro it it' o e I
    simp only [runs.Plan.verdict_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [verdictIn] using I⟩
@[step] theorem rings_in_spec (r : Usize) : runs.Plan.rings_in P r ⦃ l => l.val = ringsIn P r.val ⦄ := by
  unfold runs.Plan.rings_in
  step with verdict_in_spec P as ⟨o, ho⟩
  rw [ringsIn, ← ho]
  rcases o with _ | c
  · simp [alloc.vec.Vec.with_capacity]
  have hc : c.val < P.checks.val.length := verdictIn_lt ho.symm
  have at' : cell P.checks c ⦃ x => x = checkOf P c.val ⦄ := cell_spec _ _ hc
  dsimp only
  refine spec_bind at' ?_
  rintro _ rfl
  unfold runs.Plan.rings_in_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Ring) => v.val = ((checkOf P c.val).folds.val.map (·.ring)).take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < (checkOf P c.val).folds.val.length := by simpa using hj
    have := (checkOf P c.val).folds.property
    simp only [runs.Plan.rings_in_loop.body, e, bind_tc_ok]
    refine spec_bind at' ?_
    rintro _ rfl
    step as ⟨x, hx⟩
    have : v.val.length ≤ j.val := by rw [hv, List.length_take]; omega
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hv, List.take_succ_eq_append_getElem (by simpa)]; simp [hx]⟩
  · intro it it' v e hv
    simp only [runs.Plan.rings_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using hv⟩
theorem tail_of (W : Words64) (r : Usize) (h : ∀ ring ∈ ringsIn P r.val, CheckRing ring) (hl : (ringsIn P r.val).length < cap) :
    runs.Plan.tail P r ⦃ n => n.val = tailBytes P r.val ⦄ := by
  have M := umax W
  rw [cap_eq] at hl
  unfold runs.Plan.tail
  refine spec_bind (rings_in_spec P r) fun l e => ?_
  rw [tailBytes, ← e]
  rw [← e] at h hl
  have top := eachBytes_le fun x hx => (h x hx).ok
  unfold runs.Plan.tail_loop
  refine index_loop _ (fun k (x : Usize) => x.val = eachBytes (l.val.take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < l.val.length := by simpa using hi
    simp only [runs.Plan.tail_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with ringBytes_spec W x 1#usize (hx ▸ h _ (List.getElem_mem hi)).ok (by decide) as ⟨b, hb⟩
    have := eachBytes_take hi
    have := eachBytes_mono l.val (i.val + 1)
    rw [hx] at hb
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' s e hs
    simp only [runs.Plan.tail_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
@[step] theorem tail_spec (W : Words64) (r : Usize) (h : Regular P) : runs.Plan.tail P r ⦃ x => x.val = tailBytes P r.val ⦄ :=
  tail_of P W r (fun _ => h.ringsIn_check) ((h.ringsIn_le _).trans_lt (by rw [cap_eq]; norm_num))

end Refine.SeedEngine.Batch.Proof
