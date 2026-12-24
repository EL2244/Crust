-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstBatchLaw`.
import Moulin.Proof.Signer.Whole.GateBlocks
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
open Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.FirstBatch
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (boxTry addBlocks mean_succ)
open scoped ENNReal
variable {G : Setup} (g : Oracles) {l : List KeyState} {of : ℕ} {α : Type}

abbrev Drawn := Block × (Fin 4 → Coin × Fp)
def exact4 (r : Row) : PMF (Fin 4 → Pair) := each 4 fun _ => normal (dev r.d1) (dev r.d2)
theorem run_block (h : of < l.length) {k : KeyState} {no : ℕ} (hl : k.live.isSome) (h1 : k.tries.blocks.lookup no = none)
    (h2 : k.tries.blocks.length < 8 * G.maxBatches) (a : Fin 4 → Both Fp) (F : Bool × List KeyState → ℝ≥0∞) :
    avg (onBox G g ((·.isSome) <$> under of (.use (.block no a))) (l.set of k)) F = avg (unif Drawn) fun b =>
      avg (exact4 k.cls.row) fun d => F (true, l.set of (addBlocks k [(no, boxTry k.cls.row a b d)])) := by
  obtain ⟨⟨pk, T⟩, e⟩ := Option.isSome_iff_exists.1 hl
  rw [onBox_map, onBox_under g _ (List.getElem?_set_self h), MoulinMajority.IdealSigner.step]
  simp only [e]
  rw [Up.fixed_map, MoulinMajority.IdealSigner.use, if_pos ⟨h1, h2⟩]
  simp only [Up.fixed_bind, Up.fixed_sample, Up.fixed_pure, Up.mean_map, Up.mean_bind, Up.mean_pure, List.set_set]
  refine congrArg _ (funext fun b => congrArg _ (funext fun d => ?_))
  rw [addBlocks, e]
  rfl
theorem run_blocks (h : of < l.length) : ∀ (n : ℕ) (no : Fin n → ℕ) (a : Fin n → Fin 4 → Both Fp) (k : KeyState),
    k.live.isSome → Injective no → (∀ b, k.tries.blocks.lookup (no b) = none) → k.tries.blocks.length + n ≤ 8 * G.maxBatches →
    ∀ F : List KeyState → ℝ≥0∞,
    avg (onBox G g (each n fun b => (·.isSome) <$> under of (.use (.block (no b) (a b)))) (l.set of k)) (fun r => F r.2) =
      avg (each n fun _ => unif Drawn) fun b => avg (each n fun _ => exact4 k.cls.row) fun d =>
        F (l.set of (addBlocks k (List.ofFn fun j => (no j, boxTry k.cls.row (a j) (b j) (d j)))))
  | 0, no, a, k, _, _, _, _, F => by
    simp only [each, onBox_pure, Up.mean_pure, Up.mean_pure', List.ofFn_zero, addBlocks, List.append_nil]
  | n + 1, no, a, k, hl, hi, h1, h2, F => by
    have hi' : Injective fun i : Fin n => no i.succ := hi.comp (Fin.succ_injective n)
    simp only [mean_succ, Up.mean_comm (each n fun _ => unif Drawn) (exact4 _), List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [each]
    simp only [onBox_bind, onBox_pure, Up.mean_bind, Up.mean_pure]
    rw [run_block g h hl (h1 0) (by omega)]
    refine congrArg _ (funext fun b => congrArg _ (funext fun d => ?_))
    rw [run_blocks h n _ _ (addBlocks k _) hl hi' (fun i => by
      have : (no i.succ == no 0) = false := beq_eq_false_iff_ne.2 fun e => Fin.succ_ne_zero i (hi e)
      simp only [addBlocks, List.lookup_append, h1, List.lookup_cons, this, List.lookup_nil, Option.or_self])
      (by simp only [addBlocks, List.length_append, List.length_singleton]; omega)]
    simp only [addBlocks, List.append_assoc, List.singleton_append]

theorem mean_first (μ : PMF α) : ∀ (n N : ℕ) (h : n ≤ N) (F : (Fin n → α) → ℝ≥0∞),
    avg (each N fun _ => μ) (fun x => F fun b => x (b.castLE h)) = avg (each n fun _ => μ) F
  | 0, N, _, F => by
    rw [Up.mean_congr _ fun x _ => congrArg F (Subsingleton.elim _ Fin.elim0), Up.mean_const, each, Up.mean_pure']
  | n + 1, N + 1, h, F => by
    rw [mean_succ, mean_succ]
    refine congrArg _ (funext fun a => ?_)
    rw [← mean_first μ n N (by omega)]
    exact congrArg _ (funext fun v => congrArg F (funext fun b => Fin.cases rfl (fun _ => rfl) b))
theorem nth_cons [Zero α] {n : ℕ} (a : α) (v : Fin n → α) (k : ℕ) : nth (Fin.cons a v : Fin (n + 1) → α) (k + 1) = nth v k := by
  simp only [MoulinMajority.nth_eq, Nat.add_lt_add_iff_right]
  split_ifs <;> rfl
theorem mean_rows [Zero α] (μ : PMF α) : ∀ (n N : ℕ), 4 * n ≤ N → ∀ F : (Fin n → Fin 4 → α) → ℝ≥0∞,
    avg (each N fun _ => μ) (fun x => F fun b i => nth x (4 * b + i)) = avg (each n fun _ => each 4 fun _ => μ) F
  | 0, N, _, F => by
    rw [Up.mean_congr _ fun x _ => congrArg F (Subsingleton.elim _ Fin.elim0), Up.mean_const, each, Up.mean_pure']
  | n + 1, N + 4, h, F => by
    rw [mean_succ (n := n)]
    simp only [mean_succ (n := N + 3), mean_succ (n := N + 2), mean_succ (n := N + 1), mean_succ (n := N), mean_succ (n := 3),
      mean_succ (n := 2), mean_succ (n := 1), mean_succ (n := 0)]
    refine congrArg _ (funext fun a₀ => congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ => congrArg _ (funext fun a₃ => ?_))))
    rw [each, Up.mean_pure', ← mean_rows μ n N (by omega)]
    refine congrArg _ (funext fun v => congrArg F (funext fun b => Fin.cases ?_ (fun b => funext fun i => ?_) b))
    · funext i; fin_cases i <;> rfl
    · rw [show 4 * (b.succ : ℕ) + i = 4 * b + i + 1 + 1 + 1 + 1 by simp; ring, nth_cons, nth_cons, nth_cons, nth_cons]
      rfl
  | n + 1, 0, h, _ | n + 1, 1, h, _ | n + 1, 2, h, _ | n + 1, 3, h, _ => by omega
end MoulinHelped.Adaptive.FirstBatch
