import ExactSeeds.Joined.Proof.TurnsPlay
import ExactSeeds.Proof.GatedTurns
/-! # The outputs of runs in turn on a first batch have the law of loops in turn -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Turns
open Classical Finset Function Common Completes
open ExactSeeds.Proof ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop ExactSeeds.Proof.Gated
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

variable {E : Scene} {q : BatchReq E.Γ.N} {r : ℕ → RunReq E.Γ.N} {msg : Bytes} {k m g t : ℕ} {named : ℕ → Vec 6 ℤ} (M : Protocol.Marks)
  (h1 : size E.s.1 ≤ 4) (h2 : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) (range : ∀ g p, 0 ≤ named g p ∧ named g p ≤ E.Γ.f * 1023)
  (e : q.attempts = (List.range k).map fun i => ((0, i), (0, i))) (le : t * m ≤ k ∧ k ≤ q.kept ∧ k ≤ q.fresh)
  (er : ∀ n, (r n).msg = msg ∧ (r n).attempts = ((List.range m).map fun i => (0, n * m + i)) ∧
    (r n).gates = (List.range g).map fun i => (0, n * g + i))
include M h1 h2 small range e le er
theorem outputs_eq {kp f} (hk : kp ∈ (many q.kept (nonce 3) 0).support) (hf : f ∈ (many q.fresh (nonce 2) 0).support) (w ω ζ) :
    ∀ left n, n + left ≤ t → outputs E r (laid E q 0 named (Held.empty E.ρ) kp f w ω ζ) left n =
      blocks E.H E.Γ.σ E.a.2 E.s (E.mu msg) m g left fun i => join (kp (n * m + i)) (f (n * m + i))
  | 0, _, _ => rfl
  | left + 1, n, l => by
    have inside {i} (hi : i ∈ List.range m) : n * m + i < k := by
      have := List.mem_range.1 hi
      have : (n + 1) * m ≤ t * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at this
      omega
    have a := output_eq (E := E) (r := r n) (h := laid E q 0 named (Held.empty E.ρ) kp f w ω ζ) M h2 small
      (fun y hy => by
        rw [(er n).2.1] at hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        exact (wired_new e (inside hi)).1)
      (fun y hy => by
        rw [(er n).2.2] at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact gate_range (range _) (w _))
    have b : (List.range m).map ((laid E q 0 named (Held.empty E.ρ) kp f w ω ζ).nonce ∘ fun i => (0, n * m + i)) =
        (List.range m).map fun i => join (kp (n * m + i)) (f (n * m + i)) := List.map_congr_left fun i hi => (wired_new e (inside hi)).2
    rw [(er n).1, (er n).2.1, (er n).2.2, List.map_map, List.map_map, b, inTurn_turn h1 h2 _ _ (fun y hy => ?_) fun y hy => ?_,
      List.length_map, List.length_range] at a
    · rw [outputs, blocks, ← Prog.ret.inj a, outputs_eq hk hf w ω ζ left (n + 1) (by omega)]
      simp only [Nat.succ_mul, Nat.add_assoc]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have := inside hi
      exact join_range (mem_many hk _ (by omega)) (mem_many hf _ (by omega))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact gate_range (range _) (w _)
theorem mean_outputs (z : E.ρ.Z) (φ : Option Sig → ℝ≥0∞) :
    mean (law (E.vals.go 0 q z named (Held.empty E.ρ))) (fun h => φ (outputs E r h t 0)) =
      mean (law (firstSome (gated (fixedHash E.H) E.Γ.σ E.a.2 E.s (E.mu msg) m g) t)) φ := by
  rw [← ahead_blocks, ← mean_many_take _ _ (t * m) q.kept _ (by omega) fun v v' a =>
    mean_congr _ fun f _ => congrArg φ (blocks_congr t fun i hi => by rw [a i hi]), go_eq]
  simp only [law_bind, mean_bind, law_pure, mean_pure]
  refine mean_congr _ fun kp hk => ?_
  rw [← mean_many_take _ _ (t * m) q.fresh _ (by omega) fun v v' a => congrArg φ (blocks_congr t fun i hi => by rw [a i hi])]
  refine mean_congr _ fun f hf => ?_
  simp only [outputs_eq M h1 h2 small range e le er hk hf _ _ _ t 0 (by omega), mean_const, zero_mul, zero_add]
end ExactSeeds.Joined.Proof.Turns
