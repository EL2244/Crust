import Quantum.Proof.RangeDepthGame
import Rime.Mldsa87.Proof.GainsLooksSpec
import Rime.Mldsa87.Proof.ToolLookPlan
open Common.SmallRange Quantum.Range
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Finset MeasureTheory Quantum.Deep.Gaming
open scoped ENNReal
section
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P)
  (C : Finset X) {S : Regs}
theorem near_looks (hC : Looks.Core) {A A' : Type} [Fintype A] [Fintype A'] (a : C → Y → A) (a' : C → Y → A') (ha : Addr a)
    (ha' : Addr a') (t : Tree S (Probe X) (fun c => Y × Z (s c.point)) (Option Bool)) (o : Probe X → Bool) (J q d N : ℕ) (ψ)
    (ht : t.Caps (fun _ => true) (Law.Plain o · J) q d N) (hψ : mass ψ = 1) :
    Near (Range.avg fun w : (C → Y) × (A → All s C Z) => (value s C (t.shadow ψ) (part s C (answers a w))).toReal)
      (Range.avg fun w : (C → Y) × (A' → All s C Z) => (value s C (t.shadow ψ) (part s C (answers a' w))).toReal)
      (look (2 * J * q) (2 * J * d) N (Fintype.card Y)) 0 := by
  let n := Fintype.card (Y × All s C Z)
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let enc : Y × All s C Z ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  let t' := t.serve (host s C) (fun a _ => .ret a) ()
  have c' : t'.Caps (fun _ => true) (Law.Plain (fun _ => true) · J) q d N := caps_one _ (host_calls s C) ht fun f hf => by
    simpa using plain_served (host_point s C) (plain_all hf) ()
  obtain ⟨B, e, hB, cB, -, lB⟩ := unroll Unit C (Option Bool) (ZMod n) (fun _ => Y × All s C Z) ⟨S, ψ, fun _ => t'⟩
    (fun _ => true) (fun _ => true) J q d N (fun _ r => enc r) (fun _ _ => enc.injective) hψ fun _ => c'
  have key := hC C Y (All s C Z) A A' (Option Bool) a a' B.S (B.tree ()) _ _ _ N B.start (· = some true) ha ha' (cB ()) hB
  have same (g : C → Y × All s C Z) : mean (table g) ((B.tree ()).shadow B.start) ()
      (fun y => if y.1 = some true then 1 else 0) = value s C (t.shadow ψ) (part s C g) := by
    have l1 := lB () Unit (table g) () fun x _ _ => ⟨g x, rfl⟩
    have l2 := (shadow_serve (h := host s C) (fun a _ => .ret a) ht (fun f _ => stays_unit f) ψ ()).lawWith_eq (table g) ()
    unfold mean value mean
    rw [show (B.tree ()).shadow B.start = B.shadow () from rfl, l1]
    rw [show Attacker.shadow ⟨S, ψ, fun _ => t'⟩ () = t'.shadow ψ from rfl, ← l2, table_serve _ g _ (host_law s C g)]
    refine tsum_congr fun y => congrArg _ ?_
    simp only [won]; split <;> rfl
  unfold chance at key
  simp only [← same]
  push_cast at key
  convert key
end
theorem game (hC : Looks.Core) : Looks.Game := by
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
  have k0 := near_looks s C hC _ _ a0 a1 t' a J q d N ψ (hcaps _ _ _ _ _ ht) hψ
  have k1 := near_looks s C hC _ _ a1 a0 t' a J q d N ψ (hcaps _ _ _ _ _ ht) hψ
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
theorem factorLooks_of (hG : Looks.Game) : FactorLooks := by
  intro Q R A o j q d h hA k n M hM N J X P Y Z _ _ _ _ s W hY fit
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := bridge Q (Probe X) Bool R _ A W o (· matches .ask _) (Law.Plain o · j) k q d h fit.1 hA
    fun f hf => ⟨j, hf⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set x := (37 * J * √((J * q + N) * d * q) + 7 * √(J * q * N) + 6 * N) / √M with hx
  have x0 : 0 ≤ x := by simp only [hx, N, J]; positivity
  have each (g : Ω) (b : Bool) : Near (SmallRange.chance s b ((T g).shadow A.start)) (SmallRange.chance s (!b) ((T g).shadow A.start)) x 0 := by
    have c := bridgeCounts.2 _ _ _ _ (T g) (fun _ => true) _ q d (n + k * h)
      (caps_ok (ok' := (Law.Plain (· matches .ask _) · (j * k))) (by
        rintro _ ⟨f, t, v, hf, rfl⟩; exact bridgeCounts.1 _ _ _ _ _ W o _ j k f t v fit.1 hf) (hT g).1) ((hT g).2.2 _ n fit)
    refine chains.2.2.1 _ _ _ _ _ _ _ le_rfl ?_ (hG X P Y Z s _ (T g) _ (j * k) q d (n + k * h) A.start b c hA.1)
    have eJ : 2 * ((j * k : ℕ) : ℝ) = J := by simp only [J]; push_cast; ring
    have eN : ((n + k * h : ℕ) : ℝ) = N := by simp only [N]; push_cast; ring
    have J0 : 0 ≤ J := by simp only [J]; positivity
    have N0 : 0 ≤ N := by simp only [N]; positivity
    have r : √((J * q + N) * (J * d) * (J * q)) = J * √((J * q + N) * d * q) := by
      rw [show (J * q + N) * (J * d) * (J * q) = J ^ 2 * ((J * q + N) * d * q) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq J0]
    have hY' : (M : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
    rw [look, eJ, eN, r, hx, ← mul_assoc]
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
end Quantum.Deep.Looks
