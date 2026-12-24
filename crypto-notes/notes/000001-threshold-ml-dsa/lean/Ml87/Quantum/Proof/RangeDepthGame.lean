import Common.OracleGames.Proof.Chains
import Quantum.Proof.RangeDepthGameTree
import Ml87.Quantum.Proof.HideRulesMean
import Quantum.Proof.HideCore
import Quantum.Proof.BridgeTop
import Quantum.Proof.BaseTop
import Quantum.Proof.Finite
import Quantum.Proof.RangeTables
import Common.Prog
import Common.Oracle
import Common.Laws
-- A copy of `Quantum.Proof.RangeDepthGame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The game SmallRange with depth, and the rule -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep
open Classical Common Finset MeasureTheory
open scoped ENNReal
namespace Gaming
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P)
  (C : Finset X)
theorem avg_inst {Ω : Type} (i i' : Fintype Ω) (f : Ω → ℝ) : @Range.avg Ω i f = @Range.avg Ω i' f := by rw [Subsingleton.elim i i']
/-- In world false each cell has an address of its own. -/
theorem cells_false (F : ((x : C) → Y × Z (s x)) → ℝ) :
    (Range.avg fun w : (C → Y) × (C × Y → All s C Z) => F (part s C (answers (fun x y => (x, y)) w))) = Range.avg F := by
  let e0 : (C → Y × All s C Z) ≃ ((x : C) → Y × Z (s x)) × ((x : C) → (p : {p // p ≠ Range.stemIn s C x}) → Z p.1.1) :=
    (Equiv.piCongrRight fun x => ((Equiv.refl Y).prodCongr (Equiv.piSplitAt (Range.stemIn s C x) fun p : C.image s => Z p.1)).trans
      (Equiv.prodAssoc _ _ _).symm).trans (Equiv.arrowProdEquivProdArrow C _ _)
  have step (f : C → Y) := Range.avg_fun_ker univ (fun x : C => (x, f x)) id (fun x _ y _ => ⟨fun h => (Prod.mk.inj h).1,
    fun h => by cases h; rfl⟩) (fun u : C → All s C Z => F (part s C fun x => (f x, u x)))
    fun u u' e => by rw [funext fun c => e c (mem_univ c)]
  have h1 := Range.avg_prod fun w : (C → Y) × (C × Y → All s C Z) => F (part s C (answers (fun x y => (x, y)) w))
  have h2 := Range.avg_prod fun w : (C → Y) × (C → All s C Z) => F (part s C fun x => (w.1 x, w.2 x))
  have h3 := Range.avg_equiv (Equiv.arrowProdEquivProdArrow C (fun _ => Y) fun _ => All s C Z)
    fun w : (C → Y) × (C → All s C Z) => F (part s C fun x => (w.1 x, w.2 x))
  have h4 : (Range.avg fun H : C → Y × All s C Z => F (part s C H)) = Range.avg F := Range.avg_fst e0 F
  refine h1.trans (.trans (congrArg Range.avg (funext fun f => ?_)) (h2.symm.trans (h3.symm.trans h4)))
  exact (avg_inst _ _ _).trans ((step f).trans (avg_inst _ _ _))
/-- In world true the address is the first part. -/
theorem cells_true (F : ((x : C) → Y × Z (s x)) → ℝ) :
    (Range.avg fun w : (C → Y) × (Y → All s C Z) => F (part s C (answers (fun _ y => y) w))) =
      Range.avg fun w : (C → Y) × ((c : C.image s × Y) → Z c.1.1) => F fun x => (w.1 x, w.2 (Range.stemIn s C x, w.1 x)) := by
  let e1 : (Y → All s C Z) ≃ ((c : C.image s × Y) → Z c.1.1) :=
    ⟨fun G c => G c.2 c.1, fun G y p => G (p, y), fun _ => rfl, fun _ => rfl⟩
  rw [← Range.avg_equiv ((Equiv.refl (C → Y)).prodCongr e1)]
  rfl
theorem near_limit {a b x : ℝ} (h : ∀ η > 0, ∃ a' b', a ≤ a' + η ∧ 0 ≤ a' ∧ b' ≤ b ∧ Near a' b' x 0) : Near a b x 0 := by
  unfold Near at *
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a', b', h1, h0, h2, h3⟩ := h (ε ^ 2) (by positivity)
  have k1 : √a ≤ √a' + ε := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg a']⟩
  have k2 : √(b' + 0) ≤ √(b + 0) := Real.sqrt_le_sqrt (by linarith)
  linarith
theorem linear_of_near {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Near a b x 0) :
    Hiding.Linear a b (x ^ 2) 0 := fun t ht => by
  have k := chains.2.2.2 a b x 0 ha h
  rw [add_zero] at k ⊢
  have u := Real.sq_sqrt hb
  have w : 2 * √b * x ≤ t * b + 1 / t * x ^ 2 := by
    have : t * (t * b + 1 / t * x ^ 2 - 2 * √b * x) = (t * √b - x) ^ 2 := by
      field_simp; nlinarith
    nlinarith [sq_nonneg (t * √b - x), le_of_mul_le_mul_left (a := t) (b := 0)
      (c := t * b + 1 / t * x ^ 2 - 2 * √b * x) (by rw [this, mul_zero]; positivity) ht]
  nlinarith
end Gaming
open Gaming Range in
theorem game (hC : Core) : Game := by
  intro X P Y Z _ _ _ _ s S t a J q d N ψ b ht hψ
  refine near_limit fun η hη => ?_
  obtain ⟨t', F, hW, hcaps, -, hm⟩ := finitePart _ Bool _ S t (fun _ => Set.univ) (.ofReal η) ψ (fun _ => Set.toFinite _)
    (ENNReal.ofReal_pos.2 hη) ⟨_, _, q, d, N, ht, fun f hf => plain_noDraw hf⟩
  let C : Finset X := F.image Probe.point
  have hF : ∀ c ∈ F, c.point ∈ C := fun c hc => Finset.mem_image_of_mem _ hc
  have hw := within_shadow hW ψ
  have cut {σ : Type} : (fun y : Option Bool × σ => y.1.elim 0 fun a => yes (a, y.2)) = fun y => won y.1 := by
    funext y; rcases y with ⟨_ | _ | _, _⟩ <;> simp [yes, won]
  have near {σ : Type} (host : (c : Probe X) → σ → PMF ((Y × Z (s c.point)) × σ)) (u : σ) :=
    toReal_near hη.le (Range.mean_le_one host (t.shadow ψ) u yes yes_le)
      ((hm σ host u yes fun _ _ _ _ => trivial).imp id fun h => h yes_le)
  have n0 := near (lazyHost (fun _ => unif _) (plainCall s)) fun _ => none
  have n1 := near (lazyHost cellLaw (factoredCall s)) fun _ => none
  have p0 := (ENNReal.toReal_nonneg : 0 ≤ (mean (lazyHost (fun _ => unif _) (plainCall s)) (t'.shadow ψ)
    (fun _ => none) fun y => won y.1).toReal)
  have p1 := (ENNReal.toReal_nonneg : 0 ≤ (mean (lazyHost cellLaw (factoredCall s)) (t'.shadow ψ)
    (fun _ => none) fun y => won y.1).toReal)
  rw [cut] at n0 n1
  have a0 : Addr fun (x : C) (y : Y) => (x, y) := fun _ _ _ _ h => (Prod.mk.inj h).2
  have a1 : Addr fun (_ : C) (y : Y) => y := fun _ _ _ _ h => h
  have k0 := near_cells s C hC _ _ a0 a1 t' a J q d N ψ (hcaps _ _ _ _ _ ht) hψ
  have k1 := near_cells s C hC _ _ a1 a0 t' a J q d N ψ (hcaps _ _ _ _ _ ht) hψ
  have e0 := (cells_false s C fun u => (value s C (t'.shadow ψ) u).toReal).trans
    ((avg_inst _ _ _).trans (world_false tables hF hw).symm)
  have e1 := (cells_true s C fun u => (value s C (t'.shadow ψ) u).toReal).trans
    ((avg_inst _ _ _).trans (world_true tables hF hw).symm)
  have move {a a' b b' x : ℝ} (h : Near a b x 0) (ea : a = a') (eb : b = b') : Near a' b' x 0 := ea ▸ eb ▸ h
  replace k0 := move k0 ((avg_inst _ _ _).trans e0) ((avg_inst _ _ _).trans e1)
  replace k1 := move k1 ((avg_inst _ _ _).trans e1) ((avg_inst _ _ _).trans e0)
  cases b
  · exact ⟨_, _, by rw [chance_false]; exact n0.2, p0, by rw [Bool.not_false, chance_true]; exact n1.1, k0⟩
  · exact ⟨_, _, by rw [chance_true]; exact n1.2, p1, by rw [Bool.not_true, chance_false]; exact n0.1, k1⟩
open Gaming Range in
theorem factorDeep_of (hG : Game) : SmallRangeDepthRule := by
  intro Q R A o j q d h hA k n M hM N X P Y Z _ _ _ _ s W hY fit
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := bridge Q (Probe X) Bool R _ A W o (· matches .ask _) (Law.Plain o · j) k q d h fit.1 hA
    fun f hf => ⟨j, hf⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set x := 2 * Real.pi * √(3 * (2 * j * k * q + N) / M) * (2 * j * k * √(d * q) + N) with hx
  have x0 : 0 ≤ x := by simp only [hx, N]; positivity
  have each (g : Ω) (b : Bool) : Near (SmallRange.chance s b ((T g).shadow A.start)) (SmallRange.chance s (!b) ((T g).shadow A.start)) x 0 := by
    have c := bridgeCounts.2 _ _ _ _ (T g) (fun _ => true) _ q d (n + k * h)
      (caps_ok (ok' := (Law.Plain (· matches .ask _) · (j * k))) (by
        rintro _ ⟨f, t, v, hf, rfl⟩; exact bridgeCounts.1 _ _ _ _ _ W o _ j k f t v fit.1 hf) (hT g).1) ((hT g).2.2 _ n fit)
    refine chains.2.2.1 _ _ _ _ _ _ _ le_rfl ?_ (hG X P Y Z s _ (T g) _ (j * k) q d (n + k * h) A.start b c hA.1)
    have r : √(2 * ((j * k : ℕ) : ℝ) * d * (2 * (j * k : ℕ) * q)) = 2 * j * k * √(d * q) := by
      rw [show 2 * ((j * k : ℕ) : ℝ) * d * (2 * (j * k : ℕ) * q) = (2 * j * k) ^ 2 * (d * q) by push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hY' : (M : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
    rw [deep, r, hx]
    simp only [N]
    push_cast
    rw [← mul_assoc (2 : ℝ) j k]
    gcongr
  have fin (F F' : Ω → ℝ≥0∞) (h1 : ∀ g, F g ≤ 1) (h2 : ∀ g, F' g ≤ 1) (h3 : ∀ g, Near (F g).toReal (F' g).toReal x 0) :
      Near (∫⁻ g, F g ∂μ).toReal (∫⁻ g, F' g ∂μ).toReal x 0 := by
    have := Hiding.linearNear _ _ _ _ (by simp) (sq_nonneg x) (Hiding.linear_integral (μΩ := μ) F F' h1 h2 (sq_nonneg x) le_rfl
      fun g => linear_of_near ENNReal.toReal_nonneg ENNReal.toReal_nonneg (h3 g))
    rwa [Real.sqrt_sq x0] at this
  have t1 := fun g => each g true
  have t0 := fun g => each g false
  simp only [Bool.not_true, Bool.not_false, chance_true, chance_false] at t1 t0
  rw [chance_true, chance_false, (hm _ _ _ _).2, (hm _ _ _ _).2]
  exact ⟨fin _ _ (fun g => Range.mean_le_one _ _ _ _ yes_le) (fun g => Range.mean_le_one _ _ _ _ yes_le) t1,
    fin _ _ (fun g => Range.mean_le_one _ _ _ _ yes_le) (fun g => Range.mean_le_one _ _ _ _ yes_le) t0⟩
end Quantum.Deep
