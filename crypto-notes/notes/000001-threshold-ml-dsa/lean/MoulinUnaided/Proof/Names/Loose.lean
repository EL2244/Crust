import Moulin.Proof.Engine.BaseEachLaw
import MoulinUnaided.Layout.Join
import MoulinUnaided.Proof.Box.KeyingLoose
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open scoped ENNReal
open Moulin.Engine (Low prior)
variable {G : Setup} {α β S : Type}

theorem given_law {μ : PMF α} {p : α → Prop} (hd : ∃ a, p a ∧ a ∈ μ.support) (f : α → β) {ν : PMF β} {c : ℝ≥0∞}
    (h : ∀ F : β → ℝ≥0∞, avg μ (fun a => if p a then F (f a) else 0) = c * avg ν F) : (given μ p).map f = ν := by
  have hx : ∃ x ∈ {x | p x}, x ∈ μ.support := hd
  have e (g : α → ℝ≥0∞) : avg (μ.filter _ hx) g = avg μ (fun a => if p a then g a else 0) * c⁻¹ := by
    have h1 := h fun _ => 1
    rw [mean_const, mul_one] at h1
    rw [← h1]
    unfold avg
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [PMF.filter_apply, show ∑' a, Set.indicator {x | p x} μ a = ∑' a, μ a * if p a then 1 else 0 from
      tsum_congr fun a => by by_cases ha : p a <;> simp [ha]]
    by_cases ha : p a <;> simp [ha, mul_right_comm]
  have e1 := e fun _ => 1
  rw [mean_const, h fun _ => 1, mean_const, mul_one] at e1
  refine ext_mean fun g => ?_
  rw [given, dif_pos hx, mean_map, e, h, mul_right_comm, ← e1, one_mul]
def mvEquiv (S : Type) : (Low → S) ≃ Mv S where
  toFun := upMv
  invFun w l := if h : l.val < 1280 then w.1 ⟨l, h⟩ else w.2 ⟨l - 1280, by omega⟩
  left_inv v := funext fun l => by
    dsimp only [upMv]
    split_ifs with h
    · rfl
    · exact congrArg v (Fin.ext (by simp only; omega))
  right_inv w := Prod.ext (funext fun i => dif_pos i.2) (funext fun l => (dif_neg (by simp)).trans
    (congrArg w.2 (Fin.ext (by simp))))
theorem map_equiv (μ : PMF α) (e : α ≃ β) (b : β) : μ.map e b = μ (e.symm b) := by
  rw [PMF.map_apply]
  exact (tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by rw [h, Equiv.symm_apply_apply])).trans
    (if_pos (e.apply_symm_apply b).symm)
theorem pair_apply (μ : PMF α) (ν : PMF β) (w : α × β) : (μ.bind fun a => ν.map fun b => (a, b)) w = μ w.1 * ν w.2 := by
  have e (a) : (ν.map fun b => (a, b)) w = if a = w.1 then ν w.2 else 0 := by
    rw [PMF.map_apply]
    refine (tsum_eq_single w.2 fun b hb => if_neg fun h => hb (by rw [h])).trans ?_
    by_cases h : a = w.1
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun h' => h (by rw [h'])]
  rw [PMF.bind_apply]
  exact (tsum_eq_single w.1 fun a ha => by rw [e, if_neg ha, mul_zero]).trans (by rw [e, if_pos rfl])
theorem each_at {n : ℕ} (p : Fin n → PMF α) (v : Fin n → α) : each n p v = ∏ i, p i (v i) := Moulin.Engine.Base.each_apply p v
theorem wide_law (p : PMF ℤ) : (each 1301 fun _ => p).map upMv =
    (each (5 * 256) fun _ => p).bind fun wm => (each 21 fun _ => p).map fun wb => (wm, wb) := PMF.ext fun w => by
  refine (map_equiv _ (mvEquiv ℤ) w).trans (Eq.trans ?_ (pair_apply _ _ w).symm)
  rw [each_at, each_at, each_at]
  refine (Fin.prod_univ_add (a := 1280) (b := 21) _).trans (congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_))
  · exact congrArg p (dif_pos i.2)
  · exact congrArg p ((dif_neg (by simp)).trans (congrArg w.2 (Fin.ext (by simp))))
theorem redraw_mean (hG : G.Ok) (x : WideInputs G) (h : Party G) (ρ : ℕ) : ∃ c : ℝ≥0∞, ∀ F : WideInputs G → ℝ≥0∞,
    avg (each 1301 fun _ => gauss Moulin.Proof.sW) (fun w => avg (unif (Fin 127 → Low → Fq)) fun v =>
      let y : WideInputs G := ⟨update x.wide h (upMv w), update x.high h fun e => upMv (v e)⟩
      if ∀ i ∈ G.on ρ ∩ G.C, y.at (G.t ρ) h i = x.at (G.t ρ) h i then F y else 0) = c * avg (x.redraw h ρ) F := by
  have := Fact.mk prime_q
  have hF : Wide Fq := wide_zmod q (by norm_num)
  let ev : (Fin 127 → Mv Fq) →+ (Party G → Mv Fq) :=
    .mk' (fun v j => above (G.t ρ) 0 v (node Fq (some j))) fun v v' => funext fun j => above_add v v' _
  refine ⟨avg (unif (Fin 127 → Mv Fq)) fun v => if ∀ i ∈ G.on ρ ∩ G.C, ev v i = 0 then 1 else 0, fun F => ?_⟩
  let put (w : Mv ℤ) (v : Fin 127 → Mv Fq) : WideInputs G := ⟨update x.wide h w, update x.high h v⟩
  let ok (w : Mv ℤ) (v : Fin 127 → Mv Fq) : Prop := ∀ i ∈ G.on ρ ∩ G.C, (put w v).at (G.t ρ) h i = x.at (G.t ρ) h i
  have one (w : Mv ℤ) : avg (unif (Fin 127 → Mv Fq)) (fun v => if ok w v then F (put w v) else 0) =
      (avg (unif (Fin 127 → Mv Fq)) fun v => if ∀ i ∈ G.on ρ ∩ G.C, ev v i = 0 then 1 else 0) *
        avg ((pick (ok w) (x.high h)).map (put w)) F := by
    obtain ⟨v₀, hv⟩ := curve_low (F := Fq) (ρ := ρ) hG (w.modq - (x.wide h).modq) 0
    have e (v) : ok w v ↔ ∀ i ∈ G.on ρ ∩ G.C, ev (v - (x.high h + v₀)) i = 0 := forall₂_congr fun i hi => by
      have h0 : w.modq - (x.wide h).modq + ev v₀ i = 0 := (hv i).trans (curve_corrupt hF hG _ _ hi)
      simp only [put, WideInputs.«at», update_self]
      show _ + ev v i = _ + ev (x.high h) i ↔ _
      rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, ← sub_eq_zero,
        show w.modq + ev v i - ((x.wide h).modq + ev (x.high h) i) =
          ev v i - (ev (x.high h) i + ev v₀ i) + (w.modq - (x.wide h).modq + ev v₀ i) by abel, h0, add_zero]
    have h1 : ok w (x.high h + v₀) := (e _).2 fun i _ => by rw [sub_self, map_zero, Pi.zero_apply]
    have h3 := mean_pick h1 fun a => F (put w a)
    rw [pick_default h1, mean_map]
    refine (mean_congr _ fun _ _ => ite_same .rfl fun _ => rfl).trans (h3.symm.trans ((mul_comm _ _).trans (congrArg (· * _) ?_)))
    exact (mean_congr _ fun v _ => ite_same (e v) fun _ => rfl).trans
      (mean_unif_sub' (x.high h + v₀) fun v => if ∀ i ∈ G.on ρ ∩ G.C, ev v i = 0 then 1 else 0)
  have two (w : Low → ℤ) : avg (unif (Fin 127 → Low → Fq)) (fun v => if ok (upMv w) (fun e => upMv (v e)) then
      F (put (upMv w) fun e => upMv (v e)) else 0) = _ :=
    (mean_unif_equiv (Equiv.piCongrRight fun _ => mvEquiv Fq) fun v => if ok (upMv w) v then F (put (upMv w) v) else 0).trans (one _)
  refine (congrArg _ (funext two)).trans ?_
  rw [mean_mul, ← mean_map _ upMv fun w => avg ((pick (ok w) (x.high h)).map (put w)) F, wide_law]
  simp only [WideInputs.redraw, mean_bind, mean_bind', mean_map]
  rfl
end MoulinUnaided.Join
