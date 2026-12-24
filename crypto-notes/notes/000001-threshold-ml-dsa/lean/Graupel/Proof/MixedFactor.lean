import Graupel.Proof.MixedSpec
import Graupel.Proof.MixedWalk
import Quantum.Proof.RangeDepthGame
import Quantum.Proof.RangeDepthRotStart
import Quantum.Proof.RangeDepthWalkCore
open Common.SmallRange Quantum Quantum.Range
noncomputable section
set_option linter.unusedSectionVars false
namespace Graupel.Proof.Mixed
open Classical Finset Matrix Common Quantum Quantum.Deep MeasureTheory
open Quantum.Deep.Gaming
open Compressed (nrm pot rho angle start_rho Loose)
open scoped ENNReal

theorem core {C Y U A A' α : Type} [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] [Fintype A']
    {a : C → Y → A} {a' : C → Y → A'} {S : Regs} {t : Quantum.Tree S C (fun _ => Y × U) α} {enc q d N} {ψ} (E : α → Prop) (ha : Addr a)
    (ha' : Addr a') (c : t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N) (h : mass ψ = 1) :
    Near (Deep.chance a (t.shadow ψ) E) (Deep.chance a' (t.shadow ψ) E) (factor q d N (Fintype.card Y)) 0 := by
  have start {A : Type} [Fintype A] {a : C → Y → A} (ha : Addr a) : Fine (fun _ => none) (st (Walk.flat (C := C) (Y := Y) (U := U) (A := A) ψ)) 0 0 ∧
      2 * reach (q + N) a (fun _ => none) (Walk.flat (U := U) ψ) (Walk.first ψ) q d N ≤ factor q d N (Fintype.card Y) := by
    have empty (D) (hD : rho (angle fun _ => (none : Option Y)) (st (Walk.flat (C := C) (Y := Y) (U := U) (A := A) ψ)) D ≠ 0) : D = fun _ => none :=
      start_rho _ D hD
    have clear {p p'} : pot (Walk.ind (Twin own p p')) (fun _ => none) (st (Walk.flat (C := C) (Y := Y) (U := U) (A := A) ψ)) = 0 :=
      sum_eq_zero fun D _ => by
        by_cases hD : rho (angle fun _ => (none : Option Y)) (st (Walk.flat (C := C) (Y := Y) (U := U) (A := A) ψ)) D = 0
        · rw [hD, mul_zero]
        · rw [empty D hD, Walk.ind, if_neg fun ⟨_, k, _⟩ => by simp [Walk.entries] at k, zero_mul]
    have near : gap a (fun _ => none) (Walk.flat (U := U) ψ) (Walk.first ψ) = 0 := by
      rw [gap, ← held_eq, show free (fun _ : C => (none : Option Y)) = univ by simp [free]]
      exact Walk.dist_first a ψ rotBasic rotStart
    have one : len (Walk.first (C := C) (Y := Y) (U := U) ψ) = 1 := by rw [Walk.len_first, h, Real.sqrt_one]
    have all : nrm (st (Walk.flat (C := C) (Y := Y) (U := U) (A := A) ψ)) = 1 := by
      rw [← Real.sqrt_eq_one, ← len_held fun _ => none, sub_eq_zero.1 (Rot.len_zero near.le),
        iotaNorm _ C Y U A a _ ha fun j hj => (Walk.thin_first ψ j hj).1, one]
    refine ⟨⟨fun _ _ _ _ _ k => by simp at k, fun D hD => by rw [empty D hD]; simp [Loose], by simp [Compressed.DB.AtMost]⟩, ?_⟩
    simp only [reach, pull, size, near, clear, one, all, factor, Nat.cast_add]
    have r1 : √(3 * Real.pi ^ 2 * 1 ^ 2 + 48 * 1) ≤ 9 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_lt_d2, Real.pi_pos]⟩
    have r2 : √(0 ^ 2 + 2 * 0 + 4 * 0 + 6 * ((q + N) / Fintype.card Y) * N * 1 : ℝ) ≤ 2.5 * √(N * (q + N) / Fintype.card Y) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc]
      nlinarith [show (0 : ℝ) ≤ N * ((q + N) / Fintype.card Y) by positivity]
    have r3 : N * √(Fintype.card Y : ℝ)⁻¹ ≤ √(N * (q + N) / Fintype.card Y) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, sq]; gcongr; simp
    have r4 : √((q + N) / Fintype.card Y : ℝ) * √(d * q) = √(d * q * (q + N) / Fintype.card Y) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [r4]
    nlinarith [mul_le_mul_of_nonneg_left r1 (Real.sqrt_nonneg (d * q * (q + N) / Fintype.card Y))]
  have := walk E enc ha ha' t c (s := q + N) (by omega) _ _ _ (start ha).1 (start ha').1 (Walk.thin_first ψ)
  rw [← Walk.chance_eq a ψ E c h, ← Walk.chance_eq a' ψ E c h] at this
  rw [Near, add_zero]
  linarith [(start ha).2, (start ha').2]
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P) {S : Regs}
theorem near_on (C : Finset X) {A A' : Type} [Fintype A] [Fintype A'] {a : C → Y → A} {a' : C → Y → A'} (ha : Addr a)
    (ha' : Addr a') (t : Quantum.Tree S (Probe X) (fun c => Y × Z (s c.point)) (Option Bool)) {o : Probe X → Bool} {J q d N : ℕ} {ψ}
    (ht : t.Caps (fun _ => true) (Law.Plain o · J) q d N) (hψ : mass ψ = 1) :
    Near (Range.avg fun w : (C → Y) × (A → All s C Z) => (value s C (t.shadow ψ) (Gaming.part s C (Deep.answers a w))).toReal)
      (Range.avg fun w : (C → Y) × (A' → All s C Z) => (value s C (t.shadow ψ) (Gaming.part s C (Deep.answers a' w))).toReal)
      (factor (2 * J * q) (2 * J * d) N (Fintype.card Y)) 0 := by
  let n := Fintype.card (Y × All s C Z)
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let enc : Y × All s C Z ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  let t' := t.serve (host s C) (fun a _ => .ret a) ()
  have c' : t'.Caps (fun _ => true) (Law.Plain (fun _ => true) · J) q d N := caps_one _ (host_calls s C) ht fun f hf => by
    simpa using plain_served (host_point s C) (plain_all hf) ()
  obtain ⟨B, e, hB, cB, -, lB⟩ := unroll Unit C (Option Bool) (ZMod n) (fun _ => Y × All s C Z) ⟨S, ψ, fun _ => t'⟩
    (fun _ => true) (fun _ => true) J q d N (fun _ r => enc r) (fun _ _ => enc.injective) hψ fun _ => c'
  have key := core (· = some true) ha ha' (cB ()) hB
  have same (g : C → Y × All s C Z) : Quantum.mean (table g) ((B.tree ()).shadow B.start) ()
      (fun y => if y.1 = some true then 1 else 0) = value s C (t.shadow ψ) (Gaming.part s C g) := by
    have l1 := lB () Unit (table g) () fun x _ _ => ⟨g x, rfl⟩
    have l2 := (shadow_serve (h := host s C) (fun a _ => .ret a) ht (fun f _ => stays_unit f) ψ ()).lawWith_eq (table g) ()
    unfold Quantum.mean value Quantum.mean
    rw [show (B.tree ()).shadow B.start = B.shadow () from rfl, l1]
    rw [show Attacker.shadow ⟨S, ψ, fun _ => t'⟩ () = t'.shadow ψ from rfl, ← l2, table_serve _ g _ (host_law s C g)]
    refine tsum_congr fun y => congrArg _ ?_
    simp only [won]; split <;> rfl
  unfold Deep.chance at key
  simp only [← same]
  push_cast at key
  convert key
theorem game (t : Quantum.Tree S (Probe X) (fun c => Y × Z (s c.point)) Bool) {a : Probe X → Bool} {J q d N : ℕ} {ψ}
    (ht : t.Caps (fun _ => true) (Law.Plain a · J) q d N) (hψ : mass ψ = 1) (b) : Near (SmallRange.chance s b (t.shadow ψ))
      (SmallRange.chance s (!b) (t.shadow ψ)) (factor (2 * J * q) (2 * J * d) N (Fintype.card Y)) 0 := by
  refine near_limit fun η hη => ?_
  obtain ⟨t', F, hW, hcaps, -, hm⟩ := finitePart _ Bool _ S t (fun _ => Set.univ) (.ofReal η) ψ (fun _ => Set.toFinite _)
    (ENNReal.ofReal_pos.2 hη) ⟨_, _, q, d, N, ht, fun f hf => plain_noDraw hf⟩
  let C : Finset X := F.image Probe.point
  have hF : ∀ c ∈ F, c.point ∈ C := fun c hc => Finset.mem_image_of_mem _ hc
  have hw := within_shadow hW ψ
  have cut {σ : Type} : (fun y : Option Bool × σ => y.1.elim 0 fun a => yes (a, y.2)) = fun y => won y.1 := by
    funext y; rcases y with ⟨_ | _ | _, _⟩ <;> simp [yes, won]
  have near {σ : Type} (host : (c : Probe X) → σ → PMF ((Y × Z (s c.point)) × σ)) (u : σ) :=
    toReal_near hη.le (Range.mean_le_one host (t.shadow ψ) u yes yes_le) ((hm σ host u yes fun _ _ _ _ => trivial).imp id fun h => h yes_le)
  have n0 := near (Range.lazyHost (fun _ => unif _) (plainCall s)) fun _ => none
  have n1 := near (Range.lazyHost cellLaw (factoredCall s)) fun _ => none
  rw [cut] at n0 n1
  have a0 : Addr fun (x : C) (y : Y) => (x, y) := fun _ _ _ _ h => (Prod.mk.inj h).2
  have a1 : Addr fun (_ : C) (y : Y) => y := fun _ _ _ _ h => h
  have e0 := (cells_false s C fun u => (value s C (t'.shadow ψ) u).toReal).trans ((avg_inst _ _ _).trans (world_false tables hF hw).symm)
  have e1 := (cells_true s C fun u => (value s C (t'.shadow ψ) u).toReal).trans ((avg_inst _ _ _).trans (world_true tables hF hw).symm)
  have move {a a' b b' x : ℝ} (h : Near a b x 0) (ea : a = a') (eb : b = b') : Near a' b' x 0 := ea ▸ eb ▸ h
  have k0 := move (near_on s C a0 a1 t' (hcaps _ _ _ _ _ ht) hψ) ((avg_inst _ _ _).trans e0) ((avg_inst _ _ _).trans e1)
  have k1 := move (near_on s C a1 a0 t' (hcaps _ _ _ _ _ ht) hψ) ((avg_inst _ _ _).trans e1) ((avg_inst _ _ _).trans e0)
  cases b
  · exact ⟨_, _, by rw [chance_false]; exact n0.2, ENNReal.toReal_nonneg, by rw [Bool.not_false, chance_true]; exact n1.1, k0⟩
  · exact ⟨_, _, by rw [chance_true]; exact n1.2, ENNReal.toReal_nonneg, by rw [Bool.not_true, chance_false]; exact n0.1, k1⟩
theorem factorMixed : FactorMixed := by
  intro Q R A o j q d h hA k n M hM X P Y Z _ _ _ _ s W hY fit
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := bridge Q (Probe X) Bool R _ A W o (· matches .ask _) (Law.Plain o · j) k q d h fit.1 hA
    fun f hf => ⟨j, hf⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set x := factor (2 * j * k * q) (2 * j * k * d) (n + k * h) M with hx
  have x0 : 0 ≤ x := by simp only [hx, factor]; positivity
  have each (g : Ω) (b : Bool) : Near (SmallRange.chance s b ((T g).shadow A.start)) (SmallRange.chance s (!b) ((T g).shadow A.start)) x 0 := by
    have c := bridgeCounts.2 _ _ _ _ (T g) (fun _ => true) _ q d (n + k * h)
      (caps_ok (ok' := (Law.Plain (· matches .ask _) · (j * k))) (by
        rintro _ ⟨f, t, v, hf, rfl⟩; exact bridgeCounts.1 _ _ _ _ _ W o _ j k f t v fit.1 hf) (hT g).1) ((hT g).2.2 _ n fit)
    refine chains.2.2.1 _ _ _ _ _ _ _ le_rfl ?_ (game s (T g) c hA.1 b)
    have hY' : (M : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
    rw [hx, factor, factor]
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
end Graupel.Proof.Mixed
