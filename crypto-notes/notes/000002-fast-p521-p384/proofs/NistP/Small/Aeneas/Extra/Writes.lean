import NistP.Small.Aeneas.Extra.Shadow
import NistP.Small.Aeneas.Extra.Contract
import NistP.Small.Aeneas.Writers.Check
/-! # write_extra makes the programs of the dumps -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} (K : Kit C)

def WritesExtra : Prop := ∀ (p : comb.Program) s (w : Slice U64), p.field = K.f → p.live = false → p.length.val = 0 → p.top.val = 0 → Shapes K.D s → 8200 ≤ w.length →
  curve.public.Program.write_extra p s w ⦃ y => y.2.2.length = w.length ∧ (y.1.val[34]!).val ≤ 8200 ∧
    ∀ j < 34, K.D.extras.getD j [] <+: (nl (y.2.2.val.take (y.1.val[34]!).val)).drop (y.1.val[j]!).val ⦄

namespace Shadow
def extraOk (f : Field) (D : Dump) : Bool :=
  match curve.public.Program.write_extra ⟨(), [], f, false, 0, 0⟩ [shapeOf D 0 2, shapeOf D 1 1, shapeOf D 2 1, shapeOf D 0 1] () ⟨[], [], 8200⟩ with
  | some ((start, _), s) => start.getD 34 0 == s.saved.length && s.saved.length ≤ 8200 && (List.range 34).all fun j => (D.extras.getD j []).isPrefixOf (s.saved.drop (start.getD j 0))
  | none => false

variable {K}
theorem extra (h : extraOk (abs K.f) K.D) : WritesExtra K := fun p P w f l n t ⟨a, b, c, d, e, sa, ⟨sb, _⟩, sc, sd⟩ r => by
  let E : Env := ⟨K.f, fun l _ _ => l = [], w.length, nofun, nofun⟩
  have S := curve.public.Program.write_extra.sim (E := E) (t₀ := []) (fun _ _ _ _ => id) p P w
  rw [abs_fresh f l n t, show abs P = [abs a, abs b, abs c, abs d] by simp [abs, e], abs_shape sa, abs_shape sb, abs_shape sc, abs_shape sd] at S
  unfold extraOk at h
  split at h; swap; cases h
  rename_i start _ s q
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.isPrefixOf_iff_prefix] at h
  obtain ⟨⟨h2, h3⟩, h5⟩ := h
  refine spec_mono (S _ _ _ ⟨f, rfl, rfl, r, by decide, List.nil_prefix⟩ q) fun y ⟨u, _, _, v, _, _, x⟩ => ?_
  obtain rfl : start = y.1.val.map (·.val) := congrArg (·.1) u
  have g (j) (hj : j < 35) : (y.1.val[j]!).val = (y.1.val.map (·.val)).getD j 0 := by simp [hj]
  refine ⟨v, by rwa [g 34 (by decide), h2], fun j hj => ?_⟩
  rw [g 34 (by decide), g j (by omega), h2, nl, List.map_take]
  exact (List.prefix_iff_eq_take.1 x) ▸ h5 j hj
end Shadow

end NistP.Small.Aeneas
