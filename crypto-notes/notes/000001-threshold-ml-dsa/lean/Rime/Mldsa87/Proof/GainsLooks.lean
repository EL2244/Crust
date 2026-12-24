import Rime.Mldsa87.Proof.GainsDeep
import Rime.Mldsa87.Proof.GainsLooksSpec
import Rime.Mldsa87.Proof.GainsMeets
import Rime.Mldsa87.Proof.ToolHop
open Common.SmallRange Quantum
noncomputable section
namespace Rime
open Common

theorem factor_min {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R Bool} {k n M : ℕ} {x x' e e' : ℝ} :
    (Resists o p k n M x 0 → Resists o p k n M x' 0 → Resists o p k n M (min x x') 0) ∧
    (Resists o p k n M 0 e → Resists o p k n M 0 e' → Resists o p k n M 0 (min e e')) ∧
    (0 ≤ x → Resists o p k n M x 0 → Resists o p k n M 0 (2 * x + x ^ 2)) := by
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun pos h X P Y Z _ _ _ _ s W l f => ?_⟩
  · rcases min_choice x x' with e | e <;> rw [e] <;> assumption
  · rcases min_choice e e' with e | e <;> rw [e] <;> assumption
  · have one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (near : Near a b x 0) : Near a b 0 (2 * x + x ^ 2) :=
      chains.1 _ _ _ (by linarith [((Kit.hops _ _ _ _ near).1 (by linarith)).2 ha pos])
    obtain ⟨u, v⟩ := h X P Y Z s W l f
    exact ⟨one (factor_chance_mem ..).2 (factor_chance_mem ..).1 u, one (factor_chance_mem ..).2 (factor_chance_mem ..).1 v⟩
theorem looks_nonneg (q d h k n M : ℕ) : 0 ≤ (More.looks q d h).partX k n M :=
  le_min (by unfold More.quantum; positivity) (by positivity)
theorem meetsLooks_of (rule : Quantum.FactorLooks) : MeetsLooks := by
  refine ⟨rule, fun I Q α R o A q d h c => ?_, fun q d h k n => ⟨fun M => le_min (by unfold Gains.quantum; positivity) ?_,
    fun μ hμ => le_min (by unfold Gains.quantum; positivity) (by unfold collisionBound; positivity)⟩⟩
  · have old := (More.meets I Q α R o).2 A q d h c
    have gains := (Hop.Pass.meets I Q α R o).2 A q d h c
    obtain ⟨e, caps⟩ := allClaims'''.1.2.2.2.2.1 _ _ _ _ A o 1 q d h
    have pair (k n M : ℕ) (hM : 0 < M) :
        Resists (Frame.mark o) (framed A.shadow) k n M ((More.looks q d h).partX k n M) 0 := by
      refine factor_min (e := 0) (e' := 0) |>.1 ((old.1 k n).1 M hM).2.2 ?_
      have := rule _ _ _ _ 1 q d h (caps c) k n M hM
      rw [e] at this
      convert this using 3
      push_cast; ring_nf
    have meet (k n : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) :
        Collide.Resists (Frame.mark o) (framed A.shadow) k n μ ((looks q d h).collide k n μ) := by
      rw [← e]
      simpa [looks, Gains.quantum, collisionBound] using allClaims'''.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ 1 q d h (caps c) k n μ hμ
    exact ⟨fun k n => ⟨fun μ hμ => let ⟨a, b, _, f⟩ := (gains k n).1 μ hμ; ⟨a, b, meet k n μ hμ, f⟩, fun M hM => (factor_min (x := 0) (x' := 0)).2.1 ((gains k n).2 M hM)
        ((factor_min (x' := 0) (e := 0) (e' := 0)).2.2 (looks_nonneg ..) (pair k n M hM))⟩,
      fun k n => ⟨fun M hM => ⟨looks_nonneg .., le_rfl, pair k n M hM⟩, (old.1 k n).2⟩, old.2⟩
  · have := looks_nonneg q d h k n M
    positivity
end Rime
