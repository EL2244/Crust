import MoulinUnaided.Proof.Box.KeyingCurve
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal

theorem pick_default {α : Type} [Fintype α] {p : α → Prop} {a : α} (h : p a) (d : α) : pick p d = pick p a := by
  have : Nonempty {b // p b} := ⟨⟨a, h⟩⟩
  rw [pick, pick, dif_pos this, dif_pos this]

theorem wideGives : WideGives := by
  intro G x h ρ hG
  have := Fact.mk prime_q
  have hF : Wide Fq := wide_zmod q (by norm_num)
  let ev : (Fin 127 → Mv Fq) →+ (Party G → Mv Fq) :=
    .mk' (fun v j => above (G.t ρ) 0 v (node Fq (some j))) fun v v' => funext fun j => above_add v v' _
  obtain ⟨M, hM⟩ := tsum_curve (ρ := ρ) hF hG ev (fun a => ⟨a, fun _ => rfl⟩) fun a => ⟨a, fun _ => rfl⟩
  simp only [WideInputs.redraw, bind, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun wm => congrArg _ (funext fun wb => ?_))
  set δ := Mv.modq (wm, wb) - (x.wide h).modq
  have new (v) (i : Party G) : WideInputs.«at» ⟨update x.wide h (wm, wb), update x.high h v⟩ (G.t ρ) h (some i) =
      x.at (G.t ρ) h (some i) + (δ + ev v i - ev (x.high h) i) := by
    simp only [WideInputs.«at», update_self]
    show _ + ev v i = _ + ev (x.high h) i + _
    simp only [δ]
    abel
  obtain ⟨v, hv⟩ := curve_low (F := Fq) (ρ := ρ) hG δ 0
  rw [pick_default (a := x.high h + v) fun c hc => by
    rw [new, map_add, Pi.add_apply, add_eq_left, add_comm (ev _ c), ← add_assoc, add_sub_cancel_right]
    exact (hv c).trans (curve_corrupt hF hG _ _ hc)]
  refine pick_law (fun c hc => ?_) _ (c := (Fintype.card (Fin 127 → Mv Fq) : ℝ≥0∞)⁻¹ * M *
    Fintype.card (Fin 127 → Mv Fq)) fun F => ?_
  · rw [new, map_add, Pi.add_apply, add_eq_left, add_comm (ev _ c), ← add_assoc, add_sub_cancel_right]
    exact (hv c).trans (curve_corrupt hF hG _ _ hc)
  let out (y : Party G → Mv Fq) := F (update x.wide h (wm, wb), fun j i => x.at (G.t ρ) j (some i) + if j = h then y i else 0)
  rw [mean_bind, mul_assoc, ← tsum_eq_avg, mul_assoc, mean_unif, ← tsum_fintype (L := .unconditional _)]
  refine congrArg _ (Eq.trans (tsum_congr fun v => ?_) ((hM δ (x.high h) out).trans (by simp only [out, mean_pure'])))
  refine ite_same (forall₂_congr fun c _ => by rw [new, add_eq_left, sub_eq_zero]) fun _ => ?_
  simp only [comp_apply, out]
  congr 2
  funext j i
  by_cases e : j = h
  · rw [if_pos e, e]
    exact new v i
  · simp only [WideInputs.«at», update_of_ne e, if_neg e, add_zero]
end MoulinUnaided.Box
