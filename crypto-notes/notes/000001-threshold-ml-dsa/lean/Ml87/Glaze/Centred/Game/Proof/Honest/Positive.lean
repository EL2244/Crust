import Ml87.Glaze.Centred.Game.Proof.Honest.Choices
-- A copy of `Glaze.Centred.Game.Proof.Honest.Positive` at the constants of ML-DSA-87.
/-! # From one result of the plain experiment to a positive chance of a valid signature -/
noncomputable section
namespace Glaze.Game.Path
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
variable {Γ : Setting} {Qa Qs : ℕ} {J : Job Γ}

/-- A signature that the plain experiment can return under a fixed table comes, valid, with a positive chance. -/
theorem signs_pos (runs : Runs) (correct : Correct) (h : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (fits : J.Fits Qa Qs) (C : Finset (Party Γ.ρ))
    (g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z) {k : Public} {σ : Sig} (m : (k, some σ) ∈ (fixed g J.plain).support)
    {P : Public → Prop} (hP : P k) : 0 < J.signs Qa Qs C P := by
  have run := ((runs Γ Qa Qs C J h sized fits).2 g).trans (Env.law_fixed g J.plain)
  rw [← run, Env.law_map, Env.law_fixed] at m
  obtain ⟨⟨r, w⟩, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨rfl, rfl⟩ : w.log.pub.1 = k ∧ r = some σ := Prod.ext_iff.1 e
  obtain ⟨ok, hok⟩ := (fixed g ((scheme Γ).verify w.log.pub w.log.pub.1.pk J.M σ)).support_nonempty
  have mem (F : Prop → Public → Prop) (hF : F ok w.log.pub.1) :
      True ∈ (fixed g ((model Γ Qa Qs).game C (returns J.M F) J.network)).support := by
    rw [Model.game, fixed_seq]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, hr, ?_⟩
    change _ ∈ (fixed g ((F · w.log.pub.1) <$> _)).support
    rw [← Env.law_fixed, Env.law_map, Env.law_fixed]
    exact (PMF.mem_support_map_iff ..).2 ⟨ok, hok, eq_true hF⟩
  have good : ok := by
    by_contra c
    exact mem (fun ok _ => ¬ ok) c (Env.law_fixed g _ ▸
      ((ENNReal.toReal_eq_zero_iff _).1 ((correct Γ Qa Qs C J).2 g)).resolve_right (PMF.apply_ne_top _ _))
  exact ENNReal.toReal_pos (pos_of_fixed_world g _ _ (mem (fun ok k => ok ∧ P k) ⟨good, hP⟩)) (PMF.apply_ne_top _ _)

end Glaze.Game.Path
