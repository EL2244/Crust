import Refine.MoulinMajorityFull.Proof.PackedProgCheckTake
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open Refine.MoulinMajorityFull.Check (Is4 Is8)
variable {G : Setup} {t : MoulinMajority.Task G} {v : Dealt} {vq : ℕ → Fq} {l : List SlotRelation} {l' : List OpenedRelation}
  {seat keeps : Bool} {c c0 : packed.program.Packed}

theorem take_summed_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) (hr : ReadyCheck c0 t v vq l l' seat keeps) (ha : AfterClose c c0 t) :
    c.take_summed ⦃ r => r.1 = c.summed ∧ r.2 = { c with summed := r.2.summed, kept := r.2.kept } ∧
      program.Program.public 0#usize (Std.Array.repeat 2#usize 0#usize) 0#usize = ok r.2.summed ∧
      OkP r.2.kept ∧ wordsP r.2.kept = (if keeps then (List.range (count t true).1).map (keptAt t v) else []) ⦄ := by
  have hL := hr.layout
  obtain ⟨ms, hsI, hsf, hsv, hsd0, hsd1, hst0, hst1, hswait, hskeep⟩ := hr.summed
  have hs2 := ha.summed ms hsI
  have hsh := ha.shape
  have hcL : c.layout = c0.layout := by rw [hsh]
  have hLc : LayoutIs c.layout t := hcL ▸ hL
  have hz := sized ht
  have hcnt1 : (count t true).1 ≤ 2 ^ 21 := hz.counts.2.1
  obtain ⟨M, hM⟩ : ∃ M, M = ((ms.take true (ownCount t)).2.take true (8 + rest t true)).2 := ⟨_, rfl⟩
  rw [← hM] at hs2
  have hMf : M.follows = !keeps := by simp [hM, Prog.take, hsf]
  have hMone : M.one = (count t true).1 := by simp [hM, Prog.take, Prog.one, hsd0, hsd1]
  have hMw : M.one < M.wires := hs2.wires.2
  unfold packed.program.Packed.take_summed
  step with Prog.Vec.Wires.dealt_spec c.summed ⟨0#usize, c.layout.kept⟩ (by simp) (by rw [hLc.kept]; omega) as ⟨w, hw⟩
  have hmade : M.Made (Wv.run (0#usize).val (c.layout.kept.val - (0#usize).val)) := by
    intro j hj
    simp only [Wv.run, Wv.get, if_true] at hj ⊢
    have h00 : (0#usize).val = 0 := rfl
    rw [hLc.kept, h00] at hj; rw [h00]; omega
  step with Prog.points_at_spec hs2 hw hmade as ⟨s, hs1, hs3⟩
  obtain ⟨p, ep, -⟩ := spec_imp_exists (Prog.public_spec hw64 0#usize 0#usize (Std.Array.repeat 2#usize 0#usize)
    (by simp [Prog.PreStart, Prog.dealtOf]) (fun _ _ => 0))
  simp only [ep, bind_tc_ok, spec_ok]
  have hrun : Wv.run (0#usize).val (c.layout.kept.val - (0#usize).val) = Wv.run 0 (count t true).1 := by
    rw [hLc.kept]; rfl
  refine ⟨trivial, trivial, trivial, fun x hx => hs3 x hx, ?_⟩
  cases hk : keeps
  · have hf' : M.follows = true := by rw [hMf, hk]; rfl
    have := hs1 (fun _ => 0); simp only [Prog.pointsAt, hf', if_true] at this; simpa [wordsP] using this
  · obtain ⟨y, -, hval⟩ := hskeep hk
    have hf' : M.follows = false := by rw [hMf, hk]; rfl
    have := hs1 y
    have hrun2 : Wv.run 0 (c.layout.kept.val - 0) = Wv.run 0 (count t true).1 := by rw [hLc.kept, Nat.sub_zero]
    rw [hrun2, pointsAt_run y hf' _ _ (fun j hj => by simp only [hM, Prog.take]; exact hswait _ (by omega))] at this
    simp only [wordsP, this, if_true]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    simp only [hM, Prog.take, Prog.path, zero_add] at hval ⊢
    exact hval _ hj'

end Refine.MoulinMajorityFull.Packed
