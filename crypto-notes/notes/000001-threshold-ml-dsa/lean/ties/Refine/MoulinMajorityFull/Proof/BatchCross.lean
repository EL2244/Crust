import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.GateBase
open moulin_majority_full.program
open moulin_majority_full.ntt moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

theorem mirror_inner_spec {c : program.Program} {m : Prog} (h : Is c m) {sl : program.Wires} {S : ℕ} (hs : IsW c sl (Wv.run S 2816))
    (hm : m.Made (Wv.run S 2816)) (k : Usize) (hk : k.val < 256) (mir : alloc.vec.Vec program.Wire)
    (hcap : mir.val.length + 11 ≤ Usize.max) :
    batch.Circuit.run_loop1_loop0 ⟨0#usize, POLYNOMIALS⟩ c sl mir k ⦃ r =>
      r.val.map (·.val) = mir.val.map (·.val) ++ (List.range 11).map fun b => S + 256 * b + (255 - k.val) ⦄ := by
  unfold batch.Circuit.run_loop1_loop0
  refine Fips.range_loop _ 11 (fun j (r : alloc.vec.Vec program.Wire) =>
      r.val.map (·.val) = mir.val.map (·.val) ++ (List.range j).map fun b => S + 256 * b + (255 - k.val)) _ _ _
    (by unfold POLYNOMIALS; rfl) (by simp) (by simp) ?_ ?_
  · intro b it it' r hb e hr
    unfold batch.Circuit.run_loop1_loop0.body
    simp only [e, bind_tc_ok]
    have hb' : b.val < 11 := hb
    unfold N
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with at_spec h hs hm i3 (by simp [Wv.run]; omega) as ⟨w, hw⟩
    have hlen : r.val.length + 1 ≤ Usize.max := by
      have := congrArg List.length hr; simp at this; omega
    refine spec_bind (alloc.vec.Vec.push_spec r w hlen) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr', List.map_append, hr, List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, hw, get_run]
    congr 3
    omega
  · intro it r e hr
    unfold batch.Circuit.run_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem mirror_spec {c : program.Program} {m : Prog} (h : Is c m) {sl : program.Wires} {S : ℕ} (hs : IsW c sl (Wv.run S 2816))
    (hm : m.Made (Wv.run S 2816)) (mir : alloc.vec.Vec program.Wire) (hcap : mir.val.length + 2816 ≤ Usize.max) :
    batch.Circuit.run_loop1 ⟨0#usize, 256#usize⟩ c sl mir ⦃ r => r.val.map (·.val) = mir.val.map (·.val) ++
      (List.range 256).flatMap fun k => (List.range 11).map fun b => S + 256 * b + (255 - k) ⦄ := by
  unfold batch.Circuit.run_loop1
  refine Fips.range_loop _ 256 (fun j (r : alloc.vec.Vec program.Wire) => r.val.map (·.val) = mir.val.map (·.val) ++
      (List.range j).flatMap fun k => (List.range 11).map fun b => S + 256 * b + (255 - k)) _ _ _
    rfl (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    unfold batch.Circuit.run_loop1.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < 256 := hk
    have hlen : r.val.length + 11 ≤ Usize.max := by
      have := congrArg List.length hr; simp [List.length_flatMap] at this; omega
    refine spec_bind (mirror_inner_spec h hs hm k hk' r hlen) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr', hr, show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
  · intro it r e hr
    unfold batch.Circuit.run_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem cross_inner_spec {c : program.Program} {m : Prog} (h : Is c m) {fw sw : program.Wires} {F G : ℕ} (hf : IsW c fw (Wv.run F 1280))
    (hg : IsW c sw (Wv.run G 1536)) (hmf : m.Made (Wv.run F 1280)) (hmg : m.Made (Wv.run G 1536)) (k : Usize) (hk : k.val < 256)
    (ws : alloc.vec.Vec program.Wire) (hcap : ws.val.length + 11 ≤ Usize.max) :
    batch.cross_loop0_loop0 ⟨0#usize, POLYNOMIALS⟩ c fw sw ws k ⦃ r =>
      r.val.map (·.val) = ws.val.map (·.val) ++ (List.range 11).map fun b => if b < 5 then F + 256 * b + k.val else G + 256 * (b - 5) + k.val ⦄ := by
  unfold batch.cross_loop0_loop0
  refine Fips.range_loop _ 11 (fun j (r : alloc.vec.Vec program.Wire) => r.val.map (·.val) = ws.val.map (·.val) ++
      (List.range j).map fun b => if b < 5 then F + 256 * b + k.val else G + 256 * (b - 5) + k.val) _ _ _
    (by unfold POLYNOMIALS; rfl) (by simp) (by simp) ?_ ?_
  · intro b it it' r hb e hr
    have eb : batch.cross_loop0_loop0.body c fw sw k it r = (do
        let wire1 ← if b < PART_1 then (do let i ← N * b; let i1 ← i + k; c.at fw i1)
          else (do let i ← b - PART_1; let i1 ← N * i; let i2 ← i1 + k; c.at sw i2)
        let wires1 ← r.push wire1
        ok (cont (it', wires1))) := by
      unfold batch.cross_loop0_loop0.body; simp only [e, bind_tc_ok]; rfl
    change batch.cross_loop0_loop0.body c fw sw k it r ⦃ _ ⦄
    rw [eb]
    have hb' : b.val < 11 := hb
    have hlen : r.val.length + 1 ≤ Usize.max := by
      have := congrArg List.length hr; simp at this; omega
    unfold N PART_1
    by_cases q : b.val < 5
    · simp only [if_pos (show b < 5#usize by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with at_spec h hf hmf i1 (by simp [Wv.run]; omega) as ⟨w, hw⟩
      refine spec_bind (alloc.vec.Vec.push_spec r w hlen) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr', List.map_append, hr, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, hw, get_run, if_pos q]
      congr 3
      omega
    · simp only [if_neg (show ¬ b < 5#usize by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with at_spec h hg hmg i2 (by simp [Wv.run]; omega) as ⟨w, hw⟩
      refine spec_bind (alloc.vec.Vec.push_spec r w hlen) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr', List.map_append, hr, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, hw, get_run, if_neg q]
      congr 3
      omega
  · intro it r e hr
    unfold batch.cross_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem cross_loop_spec {c : program.Program} {m : Prog} (h : Is c m) {fw sw : program.Wires} {F G : ℕ} (hf : IsW c fw (Wv.run F 1280))
    (hg : IsW c sw (Wv.run G 1536)) (hmf : m.Made (Wv.run F 1280)) (hmg : m.Made (Wv.run G 1536))
    (ws : alloc.vec.Vec program.Wire) (hcap : ws.val.length + 2816 ≤ Usize.max) :
    batch.cross_loop0 ⟨0#usize, 256#usize⟩ c fw sw ws ⦃ r => r.val.map (·.val) = ws.val.map (·.val) ++
      (List.range 256).flatMap fun k => (List.range 11).map fun b => if b < 5 then F + 256 * b + k else G + 256 * (b - 5) + k ⦄ := by
  unfold batch.cross_loop0
  refine Fips.range_loop _ 256 (fun j (r : alloc.vec.Vec program.Wire) => r.val.map (·.val) = ws.val.map (·.val) ++
      (List.range j).flatMap fun k => (List.range 11).map fun b => if b < 5 then F + 256 * b + k else G + 256 * (b - 5) + k) _ _ _
    rfl (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    unfold batch.cross_loop0.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < 256 := hk
    have hlen : r.val.length + 11 ≤ Usize.max := by
      have := congrArg List.length hr; simp [List.length_flatMap] at this; omega
    refine spec_bind (cross_inner_spec h hf hg hmf hmg k hk' r hlen) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr', hr, show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
  · intro it r e hr
    unfold batch.cross_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

end Refine.MoulinMajorityFull.Batch
