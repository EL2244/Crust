-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.ChainProd`.
import MoulinMajority.Adaptive.Static.Proof.Check.Affine
import MoulinMajority.Adaptive.Static.Proof.Findings.DealSum
import MoulinMajority.Adaptive.Static.Proof.FlowStageDefs
import MoulinMajority.Adaptive.Static.Proof.Soundness.ChainAlgBase
import MoulinMajority.Adaptive.Static.Proof.Soundness.Plan
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {ρ : Task G → Plan} {w : World G}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem Stop.dealers_old (t : Task G) {j : Party G} (hj : j ∈ t.dealers.toFinset) : j ∈ t.parties := by
  rw [List.mem_toFinset] at hj
  cases t with
  | keygen ρ' => exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj)
  | batch S k K => exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj)
  | reshare S k ρ' => exact (Finset.mem_sort _).1 hj
theorem Stop.through_fst_at (s : Finset (Party G)) (u : Party G → Vals) (e n : ℕ) :
    (through G.point s u e n).1 = ∑ a ∈ s, (weight G.point s a e).1 * (u a n).1 := by
  simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]

theorem Stop.prod_total (hG : G.Ok) {d : Transcript G} (ht : d.task.Ok) (hnew : d.task.receivers = ∅) (hP : w.FitP ρ d)
    {l : List OpenedRelation} {r₀ r₁ r₂ : Kp} {τ₂ τ₄ : Sums} {L : Party G → Vals} {v : ℕ → Vals}
    (hv : fit G.point d.task.dealers.toFinset d.task.f L = some v)
    (hp : (wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1)
    (hL : ∀ j ∈ d.task.dealers.toFinset \ G.corrupt, ∀ i : Fin 3, (wide (skip (8 * i.val, 0) (L j))).1 =
      (ρ d.task).ends ((ρ d.task).dealt d.task j (w.holds d j)) l r₀ τ₂ r₁ τ₄ r₂ i) :
    (ρ d.task).ends (w.dealtP ρ d) l r₀ τ₂ r₁ τ₄ r₂ 0 * (ρ d.task).ends (w.dealtP ρ d) l r₀ τ₂ r₁ τ₄ r₂ 1 =
      (ρ d.task).ends (w.dealtP ρ d) l r₀ τ₂ r₁ τ₄ r₂ 2 := by
  have hDon : d.task.dealers.toFinset ⊆ G.members d.task.committee := fun j hj => ht.1 (Stop.dealers_old d.task hj)
  have hKD : d.task.core false ⊆ d.task.dealers.toFinset \ G.corrupt := Stop.core_sub d.task false
  have hKc : #(d.task.core false) = d.task.f + 1 := Find.core_card hG ht hnew false
  have hinj : Set.InjOn G.point (d.task.core false) :=
    ((hG.2 d.task.committee).1.injOn).mono fun j hj => hDon (Finset.mem_sdiff.1 (hKD hj)).1
  have h128 : ∀ a ∈ d.task.core false, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hKne : (d.task.core false).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨-, hv0⟩ := Stop.interp hG hDon (fun j hj => (Finset.mem_sdiff.1 (hKD hj)).1) hKc (fit_spec hv) (X := L)
    (fun j _ => rfl)
  have hw1 : ∑ a ∈ d.task.core false, (weight G.point (d.task.core false) a 0).1 = 1 := by
    have := congrArg Prod.fst (weights_sum hKne hinj h128 0)
    simpa [Prod.fst_sum] using this
  have he : ∀ i : Fin 3, (wide (skip (8 * i.val, 0) (v 0))).1 = ∑ a ∈ d.task.core false,
      (weight G.point (d.task.core false) a 0).1 • (ρ d.task).ends ((ρ d.task).dealt d.task a (w.holds d a)) l r₀ τ₂ r₁ τ₄ r₂ i := by
    intro i
    rw [hv0, (Stop.wide_skip_through (d.task.core false) L (8 * i.val) 0).1]
    exact Finset.sum_congr rfl fun a ha => by rw [hL a (hKD ha) i]
  have hcomb := ((ρ d.task).ends_affine l r₀ τ₂ r₁ τ₄ r₂).comb (d.task.core false)
    (fun a => (weight G.point (d.task.core false) a 0).1) hw1 (fun a => (ρ d.task).dealt d.task a (w.holds d a))
  have hsum : ∑ a ∈ d.task.core false, (weight G.point (d.task.core false) a 0).1 • (ρ d.task).dealt d.task a (w.holds d a) =
      w.dealtP ρ d := by
    funext b n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Plan.dealt]
    cases b
    · show _ = (w.dealt ρ d false n).1
      rw [World.dealt, Stop.through_fst_at]
      rfl
    · have hcT : d.task.core true ⊆ G.members d.task.committee := fun j hj => ht.1 (by
          have := (Finset.mem_sdiff.1 (Stop.core_sub d.task true hj)).1
          simpa [Task.holders, hnew] using this)
      have hcTc : #(d.task.core true) = d.task.f + 1 := Find.core_card hG ht hnew true
      obtain ⟨c, hc⟩ := Stop.through_is_curve hG hcT hcTc (w.points ρ d true)
      have hpt : ∀ a ∈ d.task.core false, ((ρ d.task).points d.task a (w.holds d a) true n).1 = (curve d.task.f c (G.point a) n).1 := by
        intro a ha
        have haS : a ∈ d.task.holders true := by
          have := Stop.dealers_old d.task (Finset.mem_sdiff.1 (hKD ha)).1
          simpa [Task.holders, hnew] using this
        have haC : a ∉ G.corrupt := (Finset.mem_sdiff.1 (hKD ha)).2
        have herr := hP true a haS haC n
        simp only [World.err, Pi.sub_apply, Prod.fst_sub, sub_eq_zero] at herr
        rw [← hc]
        exact herr
      show _ = (w.dealt ρ d true n).1
      rw [World.dealt, hc 0, Finset.sum_congr rfl fun a ha => by rw [hpt a ha],
        (Stop.through_fst_at (d.task.core false) (fun a => curve d.task.f c (G.point a)) 0 n).symm,
        through_curve hinj h128 (by omega) c 0]
  have hE : ∀ i : Fin 3, (ρ d.task).ends (w.dealtP ρ d) l r₀ τ₂ r₁ τ₄ r₂ i = (wide (skip (8 * i.val, 0) (v 0))).1 := by
    intro i
    rw [he i, ← hsum, hcomb, Finset.sum_apply]
    rfl
  have hs0 : ∀ u : Vals, skip (0, 0) u = u := fun u => by funext n; simp [skip]
  have h0 := hE 0
  have h1 := hE 1
  have h2 := hE 2
  simp only [Fin.val_zero, mul_zero, hs0] at h0
  rw [h0, h1, h2]
  exact hp
end MoulinMajority.Adaptive
