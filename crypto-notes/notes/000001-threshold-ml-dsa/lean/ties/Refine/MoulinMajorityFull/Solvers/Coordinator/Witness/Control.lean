import Refine.MoulinMajorityFull.Solvers.Coordinator.Main
import Refine.MoulinMajorityFull.Solvers.Coordinator.Witness.Play
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Chance
import Refine.MoulinMajorityFull.Witness.Top.Prem
import MoulinMajority.Proof.Combined.All
/-! # A control: the claims are false of a code that blames an honest party -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Blame
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level

theorem quiet_ok : quiet.Ok := ⟨Witness.kit_ok.1, Witness.kit_ok.2.1, fun _ => rfl, fun _ m => by
  show (List.ofFn m ++ List.replicate 1536 0).length = 1568
  rw [List.length_append, List.length_ofFn, List.length_replicate]⟩
theorem quiet_caps : Caps quiet 1 := by
  refine ⟨by simp [Witness.three], by simp [Witness.three], by simp [Witness.three], by simp [Witness.three], by norm_num, by simp [quiet],
    (card_le_univ _).trans ?_, ?_, TopWitness.kem2_clash⟩
  · show Fintype.card (Fin 3) ≤ _
    simp
  · show TopWitness.kem2.fail ≤ _
    rw [TopWitness.kem2_fail]; positivity
/-- At one oracle call, one message and no advantage, both forms of the bound are below 1. -/
theorem bound_lt : bound (G := Witness.three) 1 0 1 (Gains.counted 1) 0 0 1 0 0 < 1 ∧
    bound (G := Witness.three) 1 0 1 (Mix.mixed 0 0 1) 0 0 1 0 0 < 1 :=
  have v := values.rows Witness.three 1 0 1 0 0 1 0 (by norm_num) (by simp [Witness.three]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  ⟨(v.1 (by norm_num)).trans_lt (by norm_num), (v.2 (by norm_num)).trans_lt (by norm_num)⟩
theorem blamer_loses : BlamerLoses := by
  obtain ⟨A, c, s, w₃⟩ := loses
  have w (r) := (w₃ r).1
  let A' : CombinedAdversary Witness.three := fun i => (fun _ => noWin) <$> A i
  have c' (i) : Law.Calls Play.isOra (A' i) 1 := Law.calls_map.2 (c i)
  have s' : Sends Play.isOra A' 1 := fun i => Law.calls_map.2 (s i)
  have w' (r) : chanceOn quiet 1 0 (fun _ => blamer _ Witness.j1) r A' = 1 := (chance_blind quiet 1 0 _ r (fun _ => noWin) A).trans (w r)
  have z (D) : cca quiet.K (Hosts quiet) quiet.m D = 0 := Stock.Controls.cca_none _ _
  obtain ⟨B, hB, caps⟩ := lifts _ A' 1 c'
  refine ⟨quiet_ok, quiet_caps, ⟨A, c, s, w₃⟩, fun r => ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩⟩
  · obtain ⟨-, ⟨kem⟩, h⟩ := H B 0 0 1 caps (by norm_num) (by norm_num) (by norm_num) (hB ▸ s')
    have h := (h kem).2
    rw [hB, z] at h
    exact bound_lt.2.not_ge ((w' r).ge.trans h)
  · have h := (H A 1 c (by norm_num) s).2.2
    rw [z] at h
    exact bound_lt.1.not_ge ((w r).ge.trans h)
  · obtain ⟨-, ⟨⟨kem⟩, e⟩, h⟩ := H B 0 0 1 caps (by norm_num) (by norm_num) (by norm_num) (hB ▸ s')
    obtain ⟨-, u, h⟩ := h kem (fun κ => (e κ).1.some) fun κ => (e κ).2.some
    have l := Algorithms.light_in_front.2 _ quiet 0 quiet_ok
    obtain ⟨s₁, s₃, -⟩ := Algorithms.same_advantage
    have h := h 0 0 (z _).le fun κ _ => le_of_eq_of_le (congrArg₂ _
      (s₁ _ _ fun i σ g s v => ((l κ).1.1 B.shadow i σ g s).trans ((u κ).1.2 i σ g s v))
      (s₃ _ _ fun i σ g s v => ((l κ).2.1 B.shadow i σ g s).trans ((u κ).2.2 i σ g s v))).symm
      (by rw [hB]; exact (lattice_zero quiet 0 κ A).le)
    rw [hB] at h
    exact bound_lt.2.not_ge ((w' r).ge.trans h)
  · have h := H A' (Gains.counted 1) ((Hop.tools.meets _ _ _ _ _).1 A' 1 c') s'
    have C : MoulinMajority.OnBytes.Claims := MoulinMajority.OnBytes.claims
    have b := (C.1 1 _ quiet 0 1 quiet_ok quiet_caps).2 A' 1 c' (by norm_num) s' 0 0 (z _).le fun κ _ => (lattice_zero quiet 0 κ A).le
    exact bound_lt.1.not_ge ((w' r).ge.trans (h.trans (add_le_add b le_rfl)))
end Refine.MoulinMajorityFull.Blame
