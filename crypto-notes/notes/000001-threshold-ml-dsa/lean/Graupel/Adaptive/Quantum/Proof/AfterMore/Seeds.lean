import Graupel.Adaptive.Quantum.Proof.AfterMore.Hash
import Graupel.Adaptive.Quantum.Proof.AfterMore.HashTied
/-! # After an altered dealer on seeds: the claim -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Common Common.Threshold Graupel.Falls Graupel.KeySeed Graupel.Proof
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls Dealt.table in
theorem plain_rises {E : Evaluator} (F : Primitives E) (T N : ℕ) {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) (A : Adversary dealer F T N)
    (rel) {ε : ℝ} (e : 0 ≤ ε) (q d h M) : Steady.limit F T N A dealt Dealt.table rel ε q d h M ≤ plain F T N x y A rel ε q d h M := by
  obtain ⟨m, -, k⟩ := (Steady.Solver.names E F T N rel).1 _ dealt A
  have asks : Asks ((Steady.Solver.generator dealt F T N rel).run A ()) (2 ^ 64) := by
    rw [Steady.Solver.run_generator]; exact asks_blocks rel dealt _
  have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
  unfold Steady.limit plain
  dsimp only
  rw [m, k]
  exact Adaptive.Steady.bound_rises (by unfold calls; positivity) e (mul_nonneg c ENNReal.toReal_nonneg)
    (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (Top.key_term v _) c)
attribute [local irreducible] Law.Calls Leaves limit Strong.limit Steady.limit plain in
theorem seeded : Seeded := fun x u y v k t m => by
  have t0 : 0 ≤ t.2 := by
    simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> norm_num
  obtain ⟨p, a, b⟩ := seeded_of tied hashed k t m
  refine ⟨fun E F T N B ε q d h M one l l' e ok caps s => ?_,
    fun E F T N B ε q d h M one l l' e ok caps s n short => (a E F T N B ε q d h M one l l' e ok caps s n short).trans (raised_mono ?_),
    fun E F T N B ε q d h M one l l' e ok caps s => (b E F T N B ε q d h M one l l' e ok caps s).trans (raised_mono ?_)⟩
  · obtain ⟨p1, p2, p3⟩ := p E F T N B ε q d h M one l l' e ok caps s
    exact ⟨p1.trans (raised_mono (plain_rises F T N u v _ _ e ..)), p2.trans (raised_mono (plain_rises F T N u v _ _ e ..)),
      p3.trans (raised_mono (plain_rises F T N u v _ _ (mul_nonneg t0 e) ..))⟩
  · exact Strong.Solver.rises F T N n _ u v (by unfold calls; positivity) (mul_nonneg t0 e)
  · have D0 : (0 : ℝ) ≤ d * q + calls (q + (h + 11)) M := by unfold calls; positivity
    exact (Hash.limit_eq F T N _ _ _ q d h M _).trans_le ((add_le_add le_rfl (Strong.Solver.rises F T N 1 _ u v D0 (mul_nonneg t0 e))).trans_eq
      (Hash.limit_eq F T N _ x y q d h M _).symm)
end Graupel.Adaptive.After.More
