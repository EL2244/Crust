import Model.AM.Back
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open E2E.PP

theorem specP_of (fill : StFill) : SpecKB (fun R => R.pk) moveP := fun R i t x h ω' hR hR' o k S cons supp => by
  have X : Ctx R i := ⟨hR, hR', o, k⟩
  have S : Struct R t x.cs := by unfold StructKB at S; rwa [if_pos k] at S
  have F := fill R t x.cs _ hR k S supp
  have cw := (show _ ∧ _ by unfold ConsAll at cons; rwa [if_neg (not_reshare k), if_pos k] at cons).1
  have m := rnd X (t := t) (c0 := x.cs) (fillW R x.cs (x.mv.add h)) (fillQ R x.cs (x.mv.add h)) false ω' F.ret
  have kn := m.kn hR hR' (L_le X) (cs := x.cs) fun a ha => by
    have l := live_ok R x.cs
    have a' : a < R.task.K := (K_eq hR k).1 ▸ ha
    have := l.1.lt a a'
    simp only [Par.prs, k, if_true, un, decide_eq_true_eq]
    exact ⟨l.2 a a', by omega⟩
  refine ⟨_, mv_mv X F.ret ω', ⟨MK.wipe_mv (amt_quiet X _ _ _ _).1 (amt_quiet X _ _ _ _).2 (MK.swB_cor hR hR' _),
    fun j hj r hr => ?_, fun j hj => out_mv X F ω' hj, fun j _ => ?_, fun e => ?_, fun a => (kn a).1, fun a => (kn a).2,
    fun j hj J => ?_, fun _ y hy => late_mv _ _ _ _ y hy⟩⟩
  · rw [send_eq k, send_eq k]; exact send_mv X F false S cw hj (by rw [k_eq k] at hr; exact hr)
  · simp only [firstOf, conv_eq k, Vec.nil, List.zipIdx_nil, List.map_nil, ite_self]
  · rw [k.1] at e; cases e
  · rw [send_eq k, send_eq k]; exact peek_mv X _ _ _ _ (hon_sub hj) J

end E2E.AD.MP
