import Common.Channels.Proof.KeysOrigin
/-! # Control: the session is needed in the input of the PRF

One pair runs two sessions of one committee or task, which `G` below may hold as a constant. If the input of the PRF names the receiver and both ciphertexts but no session, the network can cross them:
it hands one party in the first session what the peer sent in the second, and the peer in the second what this party sent in the first.
Both then derive one key, where the ideal game of `PairKeys` gives two. -/
noncomputable section
namespace Common.Channels.Witness
open Classical Function Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum

/-- Slots 0 and 1 make the first session, slots 2 and 3 the second. Slots 0 and 2 go to host 1. -/
abbrev twoSessions : Slots := ⟨2, 4, ![1, 0, 1, 0], ![1, 0, 3, 2], by decide, by decide⟩
variable {O K Y X : Type} {RO : O → Type} {κ : Capsule K}
/-- The PRF `G` on the receiver and both ciphertexts. -/
def unnamed (G : K → Fin 2 × κ.CT × κ.CT ⊕ X → Y) (k : K) (x : Half κ twoSessions X) : Y :=
  G k (x.map (Prod.map twoSessions.host id) id)
/-- The network crosses the sessions and wins if the two keys are equal. -/
def crossing : Network κ twoSessions O RO X Y := fun _ =>
  .ask (.inr (.send (1 : Fin 4))) fun c₁ => .ask (.inr (.send (2 : Fin 4))) fun c₂ =>
    .ask (.inr (.derive (1 : Fin 4) c₂)) fun k => .ask (.inr (.derive (2 : Fin 4) c₁)) fun k' => .ret (k = k')
/-- The keys are equal unless a decapsulation fails, and in the ideal game only by chance. So for every `G` the terms for the KEM
and the PRF add up to nearly 1. -/
def CrossedSessions : Prop := ∀ (O K Y X : Type) (RO : O → Type) [AddCommGroup Y] [Fintype Y] [Fintype K] [Inhabited K]
  (κ : Capsule K) (E : Env O RO) (G : K → Fin 2 × κ.CT × κ.CT ⊕ X → Y), let F := unnamed G
  1 - 2 * κ.failure ≤ E.Pr (realKeys F crossing) ∧ E.Pr (idealKeys F crossing) = 1 / Fintype.card Y ∧
  1 - 1 / Fintype.card Y - 6 * κ.failure ≤ ∑ m, κ.kem.cca E (toCca F crossing m) + prfMany E F (toPrfOfSlots F crossing)

theorem crossed_sessions : CrossedSessions := fun O K Y X RO _ _ _ _ κ E G => by
  intro F
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have real : 1 - 2 * κ.failure ≤ E.Pr (realKeys F crossing) := by
    let bad (s : Fin 4) (w : (Fin 2 → κ.EK × κ.DK) × (Fin 4 → κ.CT × K)) :=
      ind (κ.decaps (w.1 (twoSessions.host s)).2 (w.2 s).1 ≠ (w.2 s).2)
    have : (1 : ℝ≥0∞) ≤ E.law (realKeys F crossing) True + (.ofReal κ.failure + .ofReal κ.failure) := by
      rw [realKeys, law_sample]
      nth_rw 1 [← fails (σ := twoSessions) (1 : Fin 4)]
      rw [← fails (σ := twoSessions) (2 : Fin 4), ← mean_add, ← mean_add, ← mean_const (drawAll (κ := κ) (σ := twoSessions)) 1]
      refine mean_mono _ fun w _ => ?_
      obtain ⟨keys, cap⟩ := w
      by_cases a : κ.decaps (keys 0).2 (cap (1 : Fin 4)).1 = (cap (1 : Fin 4)).2
      · by_cases b : κ.decaps (keys 1).2 (cap (2 : Fin 4)).1 = (cap (2 : Fin 4)).2
        · refine le_trans (le_of_eq ?_) le_self_add
          let x := ((cap (2 : Fin 4)).1, (cap (1 : Fin 4)).1)
          change 1 = E.law (pure (G (cap (1 : Fin 4)).2 (.inl (0, x)) + G (κ.decaps (keys 1).2 (cap (2 : Fin 4)).1) (.inl (1, x)) =
            G (cap (2 : Fin 4)).2 (.inl (1, x)) + G (κ.decaps (keys 0).2 (cap (1 : Fin 4)).1) (.inl (0, x)))) True
          rw [a, b, eq_true (add_comm _ _), Env.law_true]
          exact ((mean_congr _ fun _ _ => (mean_lawWith_pure ..).trans (ind_pos trivial)).trans (mean_const ..)).symm
        · exact (ind_pos b).ge.trans (le_add_self.trans le_add_self)
      · exact (ind_pos a).ge.trans (le_self_add.trans le_add_self)
    have := ENNReal.toReal_mono (by simp [PMF.apply_ne_top]) this
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp), ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal f0] at this
    simp only [ENNReal.toReal_one] at this
    rw [Env.Pr]; linarith
  have ideal : E.Pr (idealKeys F crossing) = 1 / Fintype.card Y := by
    have : E.law (idealKeys F crossing) True = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
      rw [idealKeys, law_sample]
      refine (mean_congr _ fun w _ => ?_).trans (mean_const ..)
      obtain ⟨keys, cap⟩ := w
      rw [Env.law_true]
      refine (mean_congr _ fun e _ => ?_).trans (mean_const ..)
      simp only [crossing, Prog.serve, byOrigin, mean_lawWith_map, Prog.pure_eq, ← Prog.bind_eq, mean_lawWith_seq, lawWith_lookup,
        mean_map, mean_lawWith_ret]
      rw [peek_none rfl, mean_map]
      refine (mean_congr _ fun a _ => ?_).trans (mean_const ..)
      have ne : (min 2 (twoSessions.back (2 : Fin 4)) : Fin 4) ≠ min 1 (twoSessions.back (1 : Fin 4)) := by decide
      rw [peek_none ((update_of_ne (fun h => ne (Prod.ext_iff.1 (Sum.inl.inj h)).1) ..).trans rfl), mean_map]
      exact (mean_congr _ fun b _ => congrArg ind (propext eq_comm)).trans ((mean_ind_eq (unif Y) a).trans (unif_apply a))
    rw [Env.Pr, this]; simp
  refine ⟨real, ideal, ?_⟩
  have := pairKeys O K Y X RO κ twoSessions E F crossing
  push_cast at this
  linarith
end Common.Channels.Witness
