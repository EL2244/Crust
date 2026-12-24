import Common.Hops.Proof.ToolsHold
import MoulinHelped.Strong.Proof.Simulated
import MoulinHelped.Strong.Proof.Clash
import MoulinHelped.Strong.Proof.Counts
import MoulinMajority.Strong.Proof.Top
import MoulinMajority.Strong.Proof.Hidden
import MoulinMajority.Strong.Proof.Ends
import MoulinMajority.Proof.Forms
import MoulinHelped.Proof.CleanBound
/-! # The claims -/
open Common Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Finset Real
open Moulin.Proof.Chain (eCell steps_below)
open Common.Hop (tools)
set_option exponentiation.threshold 6000
variable {G : Setup}

theorem fresh_small {n N : ℕ} {ε : ℝ} (hn : n ≤ 2 ^ 299) (hN : N ≤ 2 ^ 64) (h : ε ∈ [eCell, 2 * eCell]) :
    0 ≤ (n : ℝ) * N * ε ∧ (n : ℝ) * N * ε ≤ 1 / 2 ^ 4996 := by
  have a : (n : ℝ) ≤ 2 ^ 299 := by exact_mod_cast hn
  have b : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have e : 0 ≤ ε ∧ ε ≤ 1 / 2 ^ 5359 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> norm_num [eCell]
  exact ⟨mul_nonneg (by positivity) e.1, (mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) e.2 e.1 (by positivity)).trans (by norm_num)⟩
theorem forgery_le (ok : G.Ok) {M₀ M : ℕ} (hs : Clean.Sizes G M₀) (A : Adversary G (ℕ × Many)) (v : Gains) (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) {e : ℝ} (he : ∀ j ≤ 2 ^ 73 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 73 * (M + 2), ∀ ε ∈ [eCell, 2 * eCell], let E := v.freshE 1 j G.maxAttempts ε
      0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts ε ≤ √E) :
    forgery G A ≤ loss G A (fun κ => World.rom.nma65 true (MoulinMajority.Strong.forger G.caps (inner G κ A)) + e) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  obtain ⟨w, m⟩ := counted G
  have p := tools.passes _ _ _ _ _ _ _ _ (simulator G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_simulator).1
  have o := fun c => (tools.owns _ _ _ _ _ _ _ _ (simulator G) _ c A M hM).1 fun z => z.1.Oks ∧ z.2.Tame
  have v0 := p.1 ⟨GameState.init⟩ A v _ (o _ _ ⟨(steps_below w).first, (steps_below w).host, fun _ _ _ => trivial⟩) hv
  have s0 := p.2.1 A _ (o _ _ ⟨m.first, m.host, fun _ _ _ => trivial⟩)
  refine (clashes A v M hv hM).trans (add_le_add ((simulated G A ok).trans (add_le_add le_rfl ?_)) le_rfl)
  have hB := hs.2.1
  refine (MoulinMajority.Strong.ideal_le G.caps MoulinMajority.Strong.Spare.spares MoulinMajority.Strong.Spare.rate MoulinMajority.Strong.Spare.ends rfl (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hs.2.2.1 _ _ _ v0 s0 (exp_pos _).le
    (ratio_le hs.1 hB) (fun j hj => he (j + 1 * (1024 * (M + 2))) (by omega)) fun j hj => small (j + 1 * (1024 * (M + 2))) (by omega)).trans_eq ?_
  exact sum_congr rfl fun κ _ => congrArg (keyLoss · _) (congrArg (· + e) (MoulinMajority.Forms.nma_eq _))
theorem unforgeable_of : Unforgeable := fun G A n M ⟨ok, hs, hn, hA, hM⟩ => by
  have hM' := hs.2.2.2
  refine (forgery_le ok hs A _ ((tools.meets _ _ _ _ Move.isOra).1 A n hA) hM (e := fixedPoint n M) (fun j hj => ?_)
    fun j hj ε h => ?_).trans (add_le_add le_rfl ?_)
  · simp only [Gains.counted, fixedPoint]
    have : (j : ℝ) ≤ 2 ^ 73 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.1 h
    simp only [Gains.counted]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, sqrt_nonneg _⟩
  · simp only [Gains.counted, collision]
    push_cast
    have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
    rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    generalize (n + 1024 * (M + 2) : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
theorem quantum_of : UnforgeableQuantum := fun G A n d h M ok hs hn hA hM => by
  have hM' := hs.2.2.2
  refine forgery_le ok hs _ _ ((tools.meets _ _ _ _ Move.isOra).2 A n d h hA) hM (fun j hj => ?_) fun j hj ε e => ?_
  · simp only [Gains.quantum]
    have : (j : ℝ) ≤ (2 ^ 73 * (M + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    gcongr
  · have := fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1 e
    simp only [Gains.quantum]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, le_rfl⟩
theorem keyLoss_mono {x x' y : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') : keyLoss x y ≤ keyLoss x' y := by
  unfold keyLoss; gcongr
theorem fromLattices_of : UnforgeableFromLattices := fun G A n M h => (unforgeable_of G A n M h).trans (add_le_add
  (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (MoulinMajority.Forms.nma_eq _ ▸ MoulinMajority.KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity))
    (add_le_add ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl))) le_rfl)
theorem quantumLattices_of : UnforgeableQuantumFromLattices := fun G A n d h M ok hs hn hA hM => (quantum_of G A n d h M ok hs hn hA hM).trans
  (add_le_add (add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (MoulinMajority.Forms.nma_eq _ ▸ MoulinMajority.KeyOnly.nma_nonneg _) (sq_nonneg _))
    (add_le_add ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl))) le_rfl)
end MoulinHelped.Strong
