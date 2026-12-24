-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamShift`.
import MoulinHelped.Adaptive.Static.Proof.AlgZero
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
import MoulinHelped.Adaptive.Static.Proof.PostPlan
import MoulinHelped.Adaptive.Static.Proof.Soundness.Plan
open Moulin.Engine MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup}

def Stop.spiked (P : Plan) (v : ℕ) (δ : Kp) (x : Dealt) : Dealt :=
  fun b n => x b n + if b then 0 else (Stop.spike P v (δ, 0) n).1
theorem Stop.spike_at (P : Plan) {v : ℕ} (hv : v < 3) (δ : Kp) (c : Fin 8) :
    (Stop.spike P v (δ, 0) (P.signs + P.masks + 8 * v + c)).1 = coords δ c := by
  simp [Stop.spike, hv, narrow, nth]
theorem Stop.coin_spiked (P : Plan) {v : ℕ} (hv : v < 3) (δ : Kp) (x : Dealt) :
    P.coin (Stop.spiked P v δ x) v = P.coin x v + δ := by
  have e : (fun c : Fin 8 => Stop.spiked P v δ x false (P.signs + P.masks + 8 * v + c)) =
      (fun c : Fin 8 => x false (P.signs + P.masks + 8 * v + c)) + coords δ := by
    funext c
    simp only [Stop.spiked, Bool.false_eq_true, if_false, Pi.add_apply, Stop.spike_at P hv δ c]
  show ofCoords (fun c : Fin 8 => Stop.spiked P v δ x false (P.signs + P.masks + 8 * v + c)) =
    ofCoords (fun c : Fin 8 => x false (P.signs + P.masks + 8 * v + c)) + δ
  rw [e, map_add]
  congr 1
  exact coords.symm_apply_apply δ

theorem Stop.spike_off (P : Plan) {v : ℕ} (hv : v < 3) (δ : Kp) {n : ℕ}
    (hn : n < P.signs + P.masks + 8 * v ∨ P.signs + P.masks + 8 * v + 8 ≤ n) : (Stop.spike P v (δ, 0) n).1 = 0 := by
  rcases hn with hn | hn
  · simp [Stop.spike, hv, not_le.2 hn]
  · simp [Stop.spike, hv, narrow, nth, show P.signs + P.masks + 8 * v ≤ n by omega,
      show ¬ (n - (P.signs + P.masks + 8 * v) < 8) by omega]
theorem Stop.alike_spiked (P : Plan) {v : ℕ} (hv : v < 3) (δ : Kp) (x : Dealt) : P.Alike x (Stop.spiked P v δ x) := by
  have hq : 3 ≤ P.quads := by simp only [Plan.quads]; omega
  refine ⟨fun b k hk => ?_, fun i hi hi' => ?_⟩
  · cases b
    · have hk' : k < P.signs + P.masks + 8 * v ∨ P.signs + P.masks + 8 * v + 8 ≤ k := by
        simp only [Plan.InCheck, true_and] at hk
        omega
      simp only [Stop.spiked, Bool.false_eq_true, if_false, Stop.spike_off P hv δ hk', add_zero]
    · simp only [Stop.spiked, if_true, add_zero]
  · show ofCoords (fun c : Fin 8 => Stop.spiked P v δ x false (P.signs + P.masks + 8 * i + c)) =
      ofCoords (fun c : Fin 8 => x false (P.signs + P.masks + 8 * i + c))
    congr 1
    funext c
    have hc := c.2
    have h0 := Stop.spike_off P hv δ (n := P.signs + P.masks + 8 * i + c) (.inr (by omega))
    simp only [Stop.spiked, Bool.false_eq_true, if_false, h0, add_zero]

theorem Stop.through_Z (hG : G.Ok) {ρ' : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ') (hcard : G.f ρ' + 1 ≤ #s)
    (x : Vals) (e : ℕ) : MoulinMajority.through G.point s (fun j => vanishing ρ' j • x) e = zAt G ρ' e • x := by
  have hg : Deg (G.f ρ') (fun e => zAt G ρ' e • x) := by
    simpa using (zAt_deg hG ρ').map (LinearMap.toSpanSingleton Twin Vals x)
  have hinj : Set.InjOn G.point (s : Set (Party G)) := (hG.2 ρ').1.injOn.mono (Finset.coe_subset.2 hs)
  have h128 : ∀ a ∈ s, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  simpa [Z_eq] using through_deg hinj h128 hcard hg e
theorem Stop.through_Z_zero (hG : G.Ok) {ρ' : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ') (hcard : G.f ρ' + 1 ≤ #s)
    (x : Vals) : MoulinMajority.through G.point s (fun j => vanishing ρ' j • x) 0 = x := by
  rw [Stop.through_Z hG hs hcard, zAt_zero, one_smul]
theorem Stop.through_Z_at (hG : G.Ok) {ρ' : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ') (hcard : G.f ρ' + 1 ≤ #s)
    (x : Vals) (j : Party G) : MoulinMajority.through G.point s (fun j => vanishing ρ' j • x) (G.point j) = vanishing ρ' j • x := by
  rw [Stop.through_Z hG hs hcard, Z_eq]
end MoulinHelped.Adaptive
