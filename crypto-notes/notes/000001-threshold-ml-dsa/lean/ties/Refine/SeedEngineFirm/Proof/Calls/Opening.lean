import Refine.SeedEngineFirm.Statement.Opening
import Refine.SeedEngineFirm.Proof.Party.Tally
import Refine.SeedEngineFirm.Proof.Dispute.Places
/-! # Firm parties: the opening of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem open_eq (d : store.Data) : run.dead.open d = ok () := by
  obtain ⟨_, e1, -⟩ := spec_imp_exists (words_spec d)
  obtain ⟨_, e2, -⟩ := spec_imp_exists (residues_spec d)
  obtain ⟨_, e3, -⟩ := spec_imp_exists (dataK_spec d)
  obtain ⟨_, e4, -⟩ := spec_imp_exists (dataF_spec d)
  obtain ⟨_, e5, -⟩ := spec_imp_exists (dataP_spec d)
  obtain ⟨_, e6, -⟩ := spec_imp_exists (wide_spec d)
  obtain ⟨_, e7, -⟩ := spec_imp_exists (dataL_spec d)
  simp only [run.dead.open, e1, e2, e3, e4, e5, e6, e7, ct.open_slice, bind_tc_ok]

theorem forget_spec (a b : alloc.vec.Vec store.Data) (h : b.val.length = a.val.length) :
    run.dead.Run.open_batch_loop ⟨0#usize, a.len⟩ a b ⦃ v => v.val = List.replicate a.val.length .None ⦄ := by
  unfold run.dead.Run.open_batch_loop
  refine spec_mono (set_loop (·.val) _ (fun _ d => d = .None) (fun _ => True) _ _ b (by simp) (by simp [h]) trivial ?_ ?_) ?_
  · intro i it it' y _ hi e ly _ _
    have hi : i.val < a.val.length := by simpa using hi
    simp only [run.dead.Run.open_batch_loop.body, e, bind_tc_ok, open_eq]
    step as ⟨d, hd⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨_, .None, rfl, by simp [hb], rfl⟩
  · intro it it' y e
    simp [run.dead.Run.open_batch_loop.body, e]
  · rintro v ⟨lv, -, k, -⟩
    refine List.ext_getElem (by simp [lv, h]) fun j h1 h2 => ?_
    simpa [h1] using k j (by simp) (by simpa using h2)

theorem opening : Opening := fun W r x F R => by
  obtain ⟨⟨s, e, T⟩, -⟩ := R.firm
  unfold run.dead.Run.open_batch firm.rule.LOCK Member.openBatch
  rw [if_neg (by simp [e])]
  split <;> rename_i b <;> rw [R.fixed.1] at b
  · rw [if_neg (by simp [b])]; exact (spec_ok _).2 ⟨rfl, R, nofun⟩
  simp only [phase_eq R, phaseEq_eq, bind_tc_ok]
  step as ⟨u, hu⟩
  simp only [holds_eq, bind_tc_ok]
  split <;> rename_i c
  swap
  · rw [if_neg (by simp_all)]; exact (spec_ok _).2 ⟨rfl, R, nofun⟩
  rw [if_pos (by simp_all)]
  simp only [state_mut_eq e, run.firm.State.kill, alloc.vec.Vec.clear, bind_tc_ok, bind_assoc_eq, Std.uncurry_apply_pair]
  step with wipe_key as ⟨z, hz⟩
  step with forget_spec r.store.points r.store.values (R.store.values.1.trans R.store.points.1.symm) as ⟨v, hv⟩
  obtain ⟨cache, ec, -⟩ := spec_imp_exists (Dispute.cache_new W F.toFramed fun L hL => ⟨fun a ha => (F.size.2.2.2.lines L hL).2.1 _
    (List.mem_map_of_mem (by simp [show L.wire = some a from ha])), (F.size.2.2.2.lines L hL).2.2⟩)
  rw [← R.fixed.1] at ec
  simp only [ec, bind_tc_ok, spec_ok]
  have S := R.store
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -⟩ := R.logs
  exact ⟨trivial, ⟨R.fixed, R.view, ⟨S.points, ⟨by simp [hv, S.points.1], fun w hw => by simp [hv]⟩, S.publics, S.handed, S.stars, S.held⟩, R.link,
    R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.seals, ⟨⟨_, rfl, ⟨T.fixed.1, rfl, hz, T.fixed.2.2.2⟩, T.logs, .none, .nil⟩, rfl⟩,
    R.crew, ⟨l1, l2, l3, l4, l5, l6, l7, by simp [cap_eq]⟩, nofun⟩, fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Refine.SeedEngineFirm.Proof
