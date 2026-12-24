import Refine.StatelessKeygen.Proof.EngineBaseShares
import Refine.StatelessKeygen.Proof.EngineBaseWindows
import Refine.StatelessKeygen.Proof.WriteBase
/-! # The context of a check -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)
open Refine.Nunatak (Rule)

theorem gamma_spec [Outside] {C : Calls} (law : Laws C) (a : Std.Array U8 64#usize) (ws : Slice engine.Window)
    (hw : ws.val.length ≤ 128) : engine.gamma a ws ⦃ ctx g => bytes ctx.val = C.context (bytes a.val) (ws.val.map toWindow) ∧
      Low g.val ∧ elem g = C.challenge (bytes ctx.val) ⦄ := by
  have big := usize_big
  unfold engine.gamma
  step as ⟨c, e⟩
  step as ⟨s, es⟩
  have ls : s.val = a.val := by rw [es]; simp
  have la : a.val.length = 64 := a.property
  step with code_fixed_spec c s (by rw [e, ls, la]; simp; omega) as ⟨c1, e1, l1⟩
  have l1' : c1.bytes.val.length = 64 := by rw [l1, e, ls, la]; rfl
  step with put_windows_spec ws c1.bytes (by omega) as ⟨v, ev, lv⟩
  step as ⟨p, ep⟩
  have dv : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  step with view_spec law p v.deref (by simp [ep]) (by rw [dv]; omega) as ⟨ctx, hc⟩
  step with coin_spec law ctx as ⟨g, g1, g2⟩
  refine ⟨?_, g1, g2⟩
  rw [hc "check" (by rw [ep]; rfl), dv, ev, e1, e, ls]; rfl

end Refine.StatelessKeygen
