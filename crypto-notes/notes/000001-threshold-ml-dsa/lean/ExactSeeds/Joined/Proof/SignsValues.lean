import ExactSeeds.Proof.RunsClaims
import ExactSeeds.Proof.RunsFirst
/-! # The output of a run on the values of a first batch has the law of the standard's loop -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Completes
open ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

/-- A test that reads the first `k` draws only. -/
theorem mean_many_take {α : Type} (p : PMF α) (d : α) : ∀ (k n : ℕ) (g : (ℕ → α) → ℝ≥0∞), k ≤ n →
    (∀ v v', (∀ i < k, v i = v' i) → g v = g v') → mean (many n p d) g = mean (many k p d) g
  | 0, n, g, _, hg => by
    rw [many_zero, mean_pure, ← mean_const (many n p d) (g fun _ => d)]
    exact mean_congr _ fun v _ => hg _ _ fun _ h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _, h, _ => absurd h (by omega)
  | k + 1, n + 1, g, h, hg => by
    simp only [many_succ, mean_bind, mean_map]
    refine mean_congr _ fun a _ => mean_many_take p d k n (fun v => g (cons a v)) (by omega) fun v v' e => hg _ _ fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact e i (by omega)

variable {E : Scene} {q : BatchReq E.Γ.N} {r : RunReq E.Γ.N} {k : ℕ} {named : ℕ → Vec 6 ℤ}
theorem wired_new (e : q.attempts = (List.range k).map fun i => ((0, i), (0, i))) {kp f m ω ζ} {i : ℕ} (hi : i < k) :
    Wired E.Γ.σ E.a.2 (laid E q 0 named (Held.empty E.ρ) kp f m ω ζ) (0, i) ∧
      (laid E q 0 named (Held.empty E.ρ) kp f m ω ζ).nonce (0, i) = join (kp i) (f i) :=
  wired_laid (y := (0, i)) (j := i) (by simpa [e] using hi) (by simp [e, hi]) keptLaid_new

theorem mean_output (M : Protocol.Marks) (h1 : size E.s.1 ≤ 4) (h2 : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127)
    (range : ∀ g p, 0 ≤ named g p ∧ named g p ≤ E.Γ.f * 1023) (e : q.attempts = (List.range k).map fun i => ((0, i), (0, i)))
    (le : k ≤ q.kept ∧ k ≤ q.fresh ∧ k ≤ q.gates)
    (er : r.attempts = (List.range k).map (0, ·) ∧ r.gates = (List.range q.gates).map (0, ·)) (z : E.ρ.Z) (φ : Option Sig → ℝ≥0∞) :
    mean (law (E.vals.go 0 q z named (Held.empty E.ρ))) (fun h => φ (output r h)) =
      mean (law (firstSome (cappedPass (fixedHash E.H) E.Γ.σ E.a.2 E.s (E.mu r.msg)) k)) φ := by
  let c := capped E.H E.Γ.σ E.a.2 E.s (E.mu r.msg)
  let out (kp : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) := ((List.range k).map fun i => join (kp i) (f i)).findSome? c
  have one kp (hk : kp ∈ (many q.kept (nonce 3) 0).support) f (hf : f ∈ (many q.fresh (nonce 2) 0).support) m ω ζ :
      output r (laid E q 0 named (Held.empty E.ρ) kp f m ω ζ) = out kp f := by
    have a := output_eq (E := E) (r := r) (h := laid E q 0 named (Held.empty E.ρ) kp f m ω ζ) M h2 small
      (fun y hy => by
        rw [er.1] at hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        exact (wired_new e (List.mem_range.1 hi)).1)
      (fun y hy => by
        rw [er.2] at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact ExactSeeds.Proof.Loop.gate_range (range i) (m i))
    have b : (List.range k).map ((laid E q 0 named (Held.empty E.ρ) kp f m ω ζ).nonce ∘ (0, ·)) =
        (List.range k).map fun i => join (kp i) (f i) := List.map_congr_left fun i hi => (wired_new e (List.mem_range.1 hi)).2
    rw [er.1, er.2, List.map_map, List.map_map, b, inTurn_first h1 h2 _ _ (fun y hy => ?_) (fun y hy => ?_)
      (by simpa using le.2.2)] at a
    · exact (Prog.ret.inj a).symm
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have hi := List.mem_range.1 hi
      exact join_range (mem_many hk i (by omega)) (mem_many hf i (by omega))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact ExactSeeds.Proof.Loop.gate_range (range i) (m i)
  have same kp kp' f f' (a : ∀ i < k, kp i = kp' i) (b : ∀ i < k, f i = f' i) : out kp f = out kp' f' :=
    congrArg _ (List.map_congr_left fun i hi => by rw [a i (List.mem_range.1 hi), b i (List.mem_range.1 hi)])
  rw [cappedPass_eq, ← ahead_eq_loop, ← mean_many_take _ _ k q.kept _ le.1 fun v v' a =>
    mean_congr _ fun f _ => congrArg φ (same v v' f f a fun _ _ => rfl), go_eq]
  simp only [law_bind, mean_bind, law_pure, mean_pure]
  refine mean_congr _ fun kp hk => ?_
  rw [← mean_many_take _ _ k q.fresh _ le.2.1 fun v v' a => congrArg φ (same kp kp v v' (fun _ _ => rfl) a)]
  refine mean_congr _ fun f hf => ?_
  simp only [one kp hk f hf, mean_const]
end ExactSeeds.Joined.Proof
