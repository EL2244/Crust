import Refine.GlazeSamples.Statement.Plan
import Refine.GlazeLasting.Proof.Setup.Staged
/-! # The program is that of glaze-lasting, on the shape with the same numbers -/
namespace Refine.GlazeSamples.Plan
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
section
variable [glaze_lasting_samples.Ext] (T N : Usize)

abbrev new : setup.shape.Shape := ⟨params.Form.SAMPLES, T, N⟩
abbrev old : glaze_lasting.setup.shape.Shape := ⟨glaze_lasting.params.Form.LATE, T, N⟩
def made : core.result.Result glaze_lasting.setup.program.Made glaze_lasting.error.Abort → core.result.Result setup.program.Made glaze_lasting.error.Abort
  | .Ok m => .Ok ⟨m.sk, m.squares, m.row⟩ | .Err e => .Err e

theorem layout_eq : (new T N).layout = (old T N).layout := by with_unfolding_all rfl
theorem keyed_eq : params.Form.keyed params.Form.SAMPLES = glaze_lasting.params.Form.keyed glaze_lasting.params.Form.LATE := by with_unfolding_all rfl
theorem rank_eq : params.Form.impl.rank params.Form.SAMPLES = glaze_lasting.params.Form.impl.rank glaze_lasting.params.Form.LATE := by with_unfolding_all rfl
theorem dealt_eq : params.Form.dealt params.Form.SAMPLES = glaze_lasting.params.Form.dealt glaze_lasting.params.Form.LATE := by with_unfolding_all rfl
theorem source_eq : (new T N).source = (old T N).source := by with_unfolding_all rfl
theorem masks_eq : (new T N).masks = (old T N).masks := by with_unfolding_all rfl
theorem sound_eq : setup.program.open_loop0 = glaze_lasting.setup.program.open_loop0 := by with_unfolding_all rfl
theorem places_eq : setup.program.open_loop1 = glaze_lasting.setup.program.open_loop1 := by with_unfolding_all rfl
theorem squares_eq (r) : setup.program.open_loop2 r params.Form.SAMPLES = glaze_lasting.setup.program.open_loop2 r glaze_lasting.params.Form.LATE := by
  with_unfolding_all rfl
theorem diagonal_eq : setup.program.Made.keep_loop0 = glaze_lasting.setup.program.Made.keep_loop0 := by with_unfolding_all rfl
theorem triangle_eq : setup.program.Made.keep_loop1 = glaze_lasting.setup.program.Made.keep_loop1 := by with_unfolding_all rfl
theorem handed_eq (r) : setup.program.Made.keep_loop2 r params.Form.SAMPLES = glaze_lasting.setup.program.Made.keep_loop2 r glaze_lasting.params.Form.LATE := by
  with_unfolding_all rfl

theorem open_eq (p) : setup.program.«open» (new T N) p = (do let r ← glaze_lasting.setup.program.«open» (old T N) p; ok (made r.1, r.2)) := by
  unfold setup.program.«open» glaze_lasting.setup.program.«open»
  simp only [keyed_eq, rank_eq, source_eq, masks_eq, sound_eq, places_eq, squares_eq, bind_assoc_eq]
  iterate 7 refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun cf => ?_)
  cases cf with
  | Continue _ => simp only [bind_assoc_eq, bind_tc_ok, made, Std.uncurry]; rfl
  | Break e =>
    rcases e with ⟨⟨⟩⟩ | e
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, made]
theorem keep_eq (m : glaze_lasting.setup.program.Made) (p) : setup.program.Made.keep ⟨m.sk, m.squares, m.row⟩ (new T N) p =
    (do let k ← m.keep (old T N) p; ok ⟨k.v, k.row, k.handed⟩) := by
  unfold setup.program.Made.keep glaze_lasting.setup.program.Made.keep
  simp only [rank_eq, dealt_eq, diagonal_eq, triangle_eq, handed_eq, bind_assoc_eq, bind_tc_ok]

end

theorem claim : Claim := by
  rintro _ w ⟨f, T, N⟩ a L ⟨rfl, h⟩ e E ε ω I En σ read B weighs
  obtain ⟨b, t, run⟩ := GlazeLasting.Setup.Prg.staged w (old T N) a L ⟨rfl, h⟩ (layout_eq T N ▸ e) E ε ω I En σ read B weighs
  refine ⟨b, t, fun p fresh products least y z o h1 h2 => spec_mono (run p fresh products least y z o h1 h2) fun q hq => ?_⟩
  rw [open_eq]
  refine spec_bind hq fun ⟨r, q'⟩ hr => spec_ok _ |>.2 ?_
  dsimp only at hr ⊢
  generalize a.plan read fresh products least o = x at hr ⊢
  cases r <;> cases x <;> try exact hr
  refine ⟨hr.1, hr.2.1, fun y v hy hv => spec_mono (hr.2.2 y v hy hv) fun p' hp => ⟨hp.1, ?_⟩⟩
  rw [keep_eq]
  exact spec_bind hp.2 fun k hk => spec_ok _ |>.2 hk
end Refine.GlazeSamples.Plan
