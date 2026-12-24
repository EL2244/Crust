import Refine.MoulinBlock.Proof.BlockStart
import Refine.MoulinUnaided.Proof.Engine.Crs
/-! # The block, its tables, and the key sets that keep it apart from batches -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open Refine.MoulinUnaided hiding check_eq lifting settingOf ParamsAre LoadedIs
open Refine.MoulinUnaided.Wire
variable [X : moulin_unaided.Ext]

theorem blocks : Blocks := fun w _ _ _ _ _ _ _ _ _ _ hrun c =>
  ⟨⟨fun a b => party_loose (party_of ⟨a, b⟩ ((block_meets w hrun c).party w answers)),
      fun a => party_waits fun _ _ _ _ h hc hp => served_eq w hc hp h.1 h.2.2.1 (iff_of_false nofun a),
      coordinator_loose (coordinator_of ((block_meets w hrun c).coordinator w answers))⟩,
    fun _ _ _ _ y fresh hd hs seat => party_starts w hrun c y fresh hd hs seat,
    fun _ _ _ _ S hc hg seat => coordinator_starts w hrun c S hc hg seat⟩
theorem lends : Lends := by
  intro w t m C g G S hc hg ex few cts
  unfold tables.Tables.prepare
  refine spec_bind (serving_spec w hc hg S) fun r hr => ?_
  unfold check at hr
  split_ifs at hr ⊢ with good <;> rcases r with p | r <;> simp only [Ends] at hr <;>
    simp only [asks, bind_tc_ok, moulin_unaided.share.GroupKey.impl.crs_seed, placement.Placement.impl.layout]
  · have q := good.2.1
    have len : S.val.length ≤ 128 := by simpa [nats] using quorum_few hc.2 q
    unfold Wide at w
    refine spec_bind (((MoulinUnaided.Engine.strings calls rfl).2 _ ex).2.2 (some g.crs_seed) S _ _
      (fun i hi => by have := q.2.2 i.val (List.mem_map_of_mem hi); have := hc.2.2.2.2.1; omega) rfl cts (by omega))
      fun c' ⟨h1, h2⟩ => (spec_ok _).2 ⟨rfl, c', rfl, h1, ?_⟩
    have := holds_spec' w c' (some g.crs_seed) S t.placement.layout ⟨0, 0, [], _, [], []⟩ rfl
    rw [h2, Option.map_some, hg.2.2.1] at this; exact ((spec_ok _).1 this).1 rfl
  · exact (spec_ok _).2 (by rw [hr])
theorem batch_refuses (w : Wide) {c C g G} (hc : ComIs c C) (hg : GroupIs g G) (h : C.set ∈ [5, 6]) (t : task.Task) :
    moulin_unaided.batch.admit c g t ⦃ r => r = .Err .Task ⦄ := by
  unfold moulin_unaided.batch.admit
  refine spec_bind (Pₘ := fun _ => True) (by
    cases t.kind <;> simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, task.Kind.read_discriminant]) fun b _ => ?_
  refine spec_bind (Pₘ := fun _ => True) ?_ fun ⟨g', named⟩ _ => ?_
  · cases b
    · exact (spec_ok _).2 trivial
    rcases e : t.name with _ | nm <;> simp only [if_true, core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq, bind_tc_ok]
    · simp
    · by_cases c : nm = g.name <;> simp [c]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (com_quorum w hc _) fun b1 _ => spec_bind (Pₘ := fun _ => True) ?_ fun sized _ => ?_
  · cases b1
    · exact (spec_ok _).2 trivial
    simp only [if_true, Std.lift, bind_tc_ok]
    exact spec_mono (batch_size_spec _) fun _ _ => trivial
  refine spec_bind (Pₘ := fun _ => True) ?_ fun b2 _ => ?_
  · cases named
    · exact (spec_ok _).2 trivial
    cases sized
    · exact (spec_ok _).2 trivial
    refine spec_bind (com_numbers w hc).2.2.2.2.1 fun d hd => ?_
    rw [array_eq]; exact (spec_ok _).2 trivial
  cases b2 <;> simp only [check_eq, asks, bind_tc_ok, if_true, if_false]
  · exact (spec_ok _).2 rfl
  unfold moulin_unaided.committee.Committee.params
  refine spec_bind (com_numbers w hc).2.2.1 fun u hu => spec_bind (params_some u _) fun o ho => ?_
  cases o
  · exact (spec_ok _).2 rfl
  · have := ho.1 rfl
    rw [hu] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h this
    omega
theorem apart : Apart := by
  refine ⟨fun w E I => ⟨fun c id d s S y fresh hd hs h => ?_, fun m C g G S a hc hg h => ?_⟩, fun j C G h => ?_⟩
  · refine erased ?_ _
    unfold moulin_unaided.batch.Batch.start
    refine spec_bind (admit_spec w y) fun r hr => ?_
    rcases r with t | r <;> simp only [asks, bind_tc_ok, secret_deref]
    · refine spec_bind (coins_new _ _) fun co _ => spec_bind (batch_refuses w hs.2.1 hs.1 h t) ?_
      rintro _ rfl; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 rfl
    · unfold Job.admit at hr
      split_ifs at hr <;> simp only [Ends] at hr
      exact (spec_ok _).2 (by rw [hr])
  · unfold moulin_unaided.batch.Batch.coordinator
    refine spec_bind (to_vec_spec _) fun v hv => spec_bind (batch_refuses w hc hg h _) ?_
    rintro _ rfl; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rcases h.2.2.2.2.2 with e | e <;> simp [e.1]
end Refine.MoulinBlock
