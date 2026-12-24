import Refine.SeedEngine.Statement.ShortParts
import Refine.SeedEngine.Proof.Run.Blinded
import Refine.SeedEngine.Proof.Short
/-! # Pads, byte forms and Verdict modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

theorem move_short (x b : alloc.vec.Vec U32) (plus : Bool) (h : b.val.length = x.val.length) (rx : RedS x.val) (rb : RedS b.val) :
    run.pad_loop3 ⟨0#usize, x.len⟩ plus x b ⦃ y => nats y.val = moved 1021 plus (nats x.val) (nats b.val) ⦄ := by
  unfold run.pad_loop3
  refine spec_mono (Terms.write_loop (·.val) _ (fun j z => z.val = (if plus then (x.val[j]!).val + (b.val[j]!).val
    else (x.val[j]!).val + (1021 - (b.val[j]!).val)) % 1021) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [run.pad_loop3.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    apply spec_bind (Pₘ := fun z : U32 => z.val = (if plus then (x.val[i.val]!).val + (b.val[i.val]!).val
      else (x.val[i.val]!).val + (1021 - (b.val[i.val]!).val)) % 1021)
    · split
      all_goals
        refine spec_bind (cell_spec s i (by omega)) fun u hu => spec_bind (cell_spec b i (by omega)) fun w hw => ?_
        rw [hu, hw, p]
      · exact Pads.fp_add _ _ (redS_get rx _) (redS_get rb _)
      · exact Pads.fp_sub _ _ (redS_get rx _) (redS_get rb _)
    · intro z hz
      step as ⟨w, back, hw, hb⟩
      exact ⟨_, z, rfl, by simp [hb], hz⟩
  · rintro it it' s e
    simp [run.pad_loop3.body, e]
  · rintro r ⟨l, p, -⟩
    refine List.ext_getElem (by simp [moved, l, h]) fun j j1 j2 => ?_
    have hj : j < x.val.length := by simpa [l] using j1
    have := p j (by simpa using hj)
    rw [getElem!_pos r.val _ (by omega), getElem!_pos x.val _ hj, getElem!_pos b.val _ (by omega)] at this
    simpa only [moved, nats, List.getElem_map, List.getElem_zipWith] using this

theorem lt_ten {l : List U32} (h : RedS l) : ∀ x ∈ l, x.val < 2 ^ (10#usize).val := fun x hx => (h x hx).trans (by decide)

theorem putsShort_holds : PutsShort := fun W => by
  refine ⟨fun x st t i plus l j rx G e => ?_, fun out ho => ⟨fun x ring c rx hx => ?_, fun b => ?_⟩⟩
  · simp only [run.pad]
    refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
    have lz : z.val.length = x.val.length := by simp [hz]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (fp.residues_spec st _ G (lz ▸ e)) ?_
    rintro ⟨st', b⟩ ⟨h1, h2⟩
    obtain ⟨l1, l2, -⟩ := Pads.manyBelowP_facts e
    have h1 : nats b.val = l := h1
    refine spec_bind (move_short x ⟨b⟩ plus (by rw [← l1, ← h1]; simp) rx fun a ha => l2 _ (h1 ▸ List.mem_map_of_mem ha)) fun y e =>
      spec_bind (Parts.wipe_spec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
    exact (spec_ok _).2 ⟨h2, y, rfl, h1 ▸ e⟩
  · simp only [run.put]
    exact spec_mono (put_values_spec W out x.deref 10#usize (by omega) (by rwa [deref_val]) (by decide) (by rw [deref_val]; exact lt_ten rx))
      fun r hr => by rwa [deref_val] at hr
  · simp only [run.negate]
    refine spec_bind (fp.take_spec W b fp.DEGREE (by rw [degreeP_val]; norm_num)) fun r h => ?_
    rw [degreeP_val] at h
    rcases Take.cases h with ⟨rfl, e⟩ | ⟨a, l, rfl, e, rfl⟩
    · simp [e, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    · have g := Option.filter_eq_some_iff.1 e
      have ra : RedS a.val := fun x hx => of_decide_eq_true g.2 _ (List.mem_map_of_mem hx)
      have la : a.val.length = 26 := by rw [← nats_length]; exact Take.unpack_length g.1
      simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (fp.elements_spec a.deref (by rwa [deref_val])) fun v ⟨v1, v2⟩ => ?_
      rw [deref_val, la] at v2
      have lv : v.val.length = 1 := by simpa [elsP, pList] using congrArg List.length v2
      step as ⟨p, hp⟩
      have ep : elP p = pOf (nats a.val) := by
        have := congrArg (·[0]?) v2
        simpa [elsP, pList, lv, hp, List.take_of_length_le, la] using this
      refine spec_bind (fp.P.minus_spec _ p isP26_zero.1 (hp ▸ v1 _ (List.getElem_mem _))) fun y hy => ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (put_values_spec W out y.to_slice 10#usize (by omega) (by simp) (by decide) (lt_ten (by simpa using hy.1))) fun o h => (spec_ok _).2 ⟨rfl, ?_⟩
      rw [h, ← ep, ← zero_sub, ← isP26_zero.2, ← hy.2, faithfulP_holds y hy.1]
      simp

end Refine.SeedEngine.Batch.Proof.After
