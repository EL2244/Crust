import Refine.NunatakCores.Proof.Batch.Steps
import Refine.NunatakCores.Proof.Batch.Watch
import Refine.NunatakCores.Proof.Batch.Pass.Fit
import Refine.NunatakCores.Statement.BatchSafe
/-! # The claims on the coordinator and on what a pass leaves -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open Terms

theorem onWatch_holds : OnWatch := by
  intro W group hf
  refine ⟨fun terms request o names g ho hb hs hn hg hv => ?_, fun w y h =>
    ⟨watch_rid_spec h, watch_round_spec W h, fun e he => watch_seen_spec W hf h he⟩⟩
  obtain ⟨l, e, h⟩ := laid W group.profile terms request.preparers o ho
  exact spec_mono (watch_new_spec W group terms request o names g hb hs hn hg hv l e fun a P c => ⟨(h a P c).2.1, (h a P c).2.2.1⟩)
    fun r m => ⟨l, e, m⟩

theorem leaves_holds : Leaves := by
  intro W
  refine ⟨fun sh b y reply made e _ h he hm => ?_, fun group w y s e _ h he hs => seen_fits h he hs⟩
  obtain ⟨c, x, e1, e2⟩ := turn_bind he
  have e0 : y.x.finish reply = (c, x) := Except.ok.inj e1
  obtain c | c := c
  · cases e2
  have len : (unbytes reply).length ≤ Usize.max := by
    have k := b.run.kept.property
    rw [← bytes_length, h.run.1.view.2.2.2.1] at k
    by_contra n
    rw [unbytes_length] at n
    unfold Party.finish at e0
    split_ifs at e0 with a d
    · cases e0
    · cases e0
    · omega
  obtain ⟨⟨o, r⟩, -, -, R⟩ := spec_imp_exists ((finishes W _ _ h.run.2.1 h.run.1).2.2 (.from (unbytes reply) len))
  have h1 := h.turn R (finish_fixed _)
  rw [show bytes (Slice.from (unbytes reply) len).val = reply by simp, e0] at h1
  obtain ⟨made', e3, e4⟩ := lift_bind.1 e2
  obtain ⟨ready, e5, e6⟩ := lift_bind.1 e4
  rw [Except.ok.inj (work_pure.1 e6)] at hm
  exact made_fits h1 e3 e5 hm

end Refine.NunatakCores.Prep
