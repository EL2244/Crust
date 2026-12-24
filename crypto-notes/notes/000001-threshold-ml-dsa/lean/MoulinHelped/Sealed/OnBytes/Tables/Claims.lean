import MoulinHelped.Sealed.OnBytes.Statement
import Common.Hops.Proof.ToolsHold
/-! # The claims on bytes, from the step to the process and the claims on the process -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Common Common.Threshold Common.Hop Finset
open MoulinHelped.Sessions (types Room)
variable {G : Setup} {V : Type}

theorem near_add {p p' y x e ε : ℝ} (h : p ≤ p' + ε) (n : Near p' y x e) (u : 0 ≤ y + e) (x0 : 0 ≤ x) (ε0 : 0 ≤ ε) : Near p y x (e + ε) := by
  have s := Real.sqrt_nonneg (y + e); have q := Real.sq_sqrt u
  have s' : √(y + e) ≤ √(y + (e + ε)) := Real.sqrt_le_sqrt (by linarith)
  have q' := Real.sq_sqrt (show 0 ≤ y + (e + ε) by linarith)
  have hb : p' ≤ (√(y + e) + x) ^ 2 := (Real.sqrt_le_iff.1 n).2
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
theorem loss_nonneg {adv : ℕ → ℝ} (h : ∀ κ, 0 ≤ adv κ) : 0 ≤ loss G adv :=
  add_nonneg (by positivity) (sum_nonneg fun κ _ => by have := h κ; positivity)
theorem nma_nonneg (F) : 0 ≤ World.rom.nma65 true F := ENNReal.toReal_nonneg
section Terms
variable (n d h m c : ℕ) (G) (M : ℕ)
theorem root_nonneg : 0 ≤ rootTerm ((Gains.quantum n d h).under (· + 1) m) G c M := by
  simp only [rootTerm, Gains.under, Gains.quantum]; positivity
theorem added_nonneg' (M₀ : ℕ) : 0 ≤ addedTerm ((Gains.quantum n d h).under (· + 1) m) G c M₀ M := by
  simp only [addedTerm, Gains.under, Gains.quantum]; positivity
theorem search_nonneg {μ : ℝ} : 0 ≤ ((Gains.quantum n d h).under (· + 1) m).search 1 c μ := sq_nonneg _
theorem collide_nonneg : 0 ≤ ((Gains.quantum n d h).under (· + 1) m).collide 1 c (1 / 2 ^ 512) := by
  simp only [Gains.under, Gains.quantum]; positivity
end Terms
theorem relay_gains (r : Relays) {N : Setting G V} {α M} {B : Threshold.Adversary (onBytes N) α} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle B)
    (hM : Sends Threshold.Move.isOracle B M) : (v.under (· + 1) (4 * M)).Bounds Threshold.Move.isOracle ((relay N α).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (relay N α) _ _ _ (r G V N α).2.1).1 ⟨([] : List KeyInfo)⟩ B v _ ((r G V N α).2.2 0 M B hM).1 hv

theorem unforgeable_of (t : ToProcess) (r : Relays) (u : Unforgeable) : BytesUnforgeable := fun G V N n₀ M₀ S₀ n M level A f a c m => by
  intro _
  have k := (r G V N _).2.2 n M A m
  exact ((t G V N f.1 a).1 level A).trans (add_le_add (u G V N.form n₀ M₀ S₀ _ M level _ f (k.2.2 c) k.2.1) le_rfl)
theorem secret_of (t : ToProcess) (r : Relays) (u : Secret) : BytesSecret := fun G V N n₀ M₀ S₀ n M pre A f a c m => by
  intro _
  have k := (r G V N _).2.2 n M A m
  exact ((t G V N f.1 a).2 A).trans (add_le_add (u G V N.form n₀ M₀ S₀ _ M pre _ f (k.2.2 c) k.2.1) le_rfl)
theorem unforgeableBy_of (t : ToProcess) (r : Relays) (u : UnforgeableUnder) : BytesUnforgeableBy := fun G V N n₀ M₀ S₀ n d h M level B f a hv m => by
  intro K v c
  refine near_add ((t G V N f.1 a).1 level B) (u G V N.form n₀ M₀ S₀ n d h _ M level _ f (relay_gains r hv m) ((r G V N _).2.2 0 M B m).2.1) ?_
    (root_nonneg ..) (by positivity)
  exact add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..)) (added_nonneg' ..)
theorem secretBy_of (t : ToProcess) (r : Relays) (u : SecretUnder) : BytesSecretBy := fun G V N n₀ M₀ S₀ n d h M pre B f a hv m => by
  intro K v c
  refine near_add ((t G V N f.1 a).2 B) (u G V N.form n₀ M₀ S₀ n d h _ M pre _ f (relay_gains r hv m) ((r G V N _).2.2 0 M B m).2.1) ?_
    (root_nonneg ..) (by positivity)
  exact add_nonneg (loss_nonneg fun _ => add_nonneg (add_nonneg (nma_nonneg _) (by positivity)) (search_nonneg ..)) (added_nonneg' ..)
theorem byFinder_of (t : ToProcess) (r : Relays) (u : SecretUnderByFinder) : BytesSecretByFinder := fun G V N n₀ M₀ S₀ n d h M B f a hv m => by
  intro K v c
  refine near_add ((t G V N f.1 a).2 B) (u G V N.form n₀ M₀ S₀ n d h _ M _ f (relay_gains r hv m) ((r G V N _).2.2 0 M B m).2.1) ?_
    (root_nonneg ..) (by positivity)
  exact add_nonneg (loss_nonneg fun _ => add_nonneg ENNReal.toReal_nonneg (search_nonneg ..)) (added_nonneg' ..)
theorem quantumByFinder_of (u : BytesSecretByFinder) : BytesSecretQuantumByFinder := fun G V N n₀ M₀ S₀ n d h M A f a caps m =>
  u G V N n₀ M₀ S₀ n d h M _ f a ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) m
theorem quantum_of (u : BytesUnforgeableBy) : BytesUnforgeableQuantum := fun G V N n₀ M₀ S₀ n d h M level A f a caps m =>
  u G V N n₀ M₀ S₀ n d h M level _ f a ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) m
theorem secretQuantum_of (u : BytesSecretBy) : BytesSecretQuantum := fun G V N n₀ M₀ S₀ n d h M pre A f a caps m =>
  u G V N n₀ M₀ S₀ n d h M pre _ f a ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) m
end MoulinHelped.Sealed.OnBytes
