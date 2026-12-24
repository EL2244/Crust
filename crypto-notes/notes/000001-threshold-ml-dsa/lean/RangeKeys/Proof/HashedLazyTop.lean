import RangeKeys.Proof.HashedLazySame
/-! # The terms of the bounds with digests, at the forger that reads on demand -/
noncomputable section
namespace RangeKeys.Hashed.Lazy
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators
variable {G : Setting} {B : Book G} {X : Full.Dealing G} (c : Cut G) {E : Fin G.f ↪ Party G} {w : ℕ}

theorem msis_congr {S S' : Rho × Mat → World.rom.Prog (Vec 5 Fq × Vec 6 Fq)} (h : ∀ a, (S a).Same (S' a)) :
    World.rom.msis65 S = World.rom.msis65 S' := Prog.Same.pr (.right _ fun a => (h a).left _) _
theorem mlwe_congr (χ : PMF Pair) {D D' : World.rom.Distinguisher (Vec 6 Fq)} (h : ∀ a b, (D a b).Same (D' a b)) :
    World.rom.mlwe χ D = World.rom.mlwe χ D' :=
  congrArg₂ (· - ·) (Prog.Same.pr (.right _ fun a => .right _ fun _ => h a _) _) (Prog.Same.pr (.right _ fun a => .right _ (h a)) _)
theorem stmsis_congr {S S' : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target} (h : ∀ a b, (S a b).Same (S' a b)) :
    World.rom.stmsis65 S = World.rom.stmsis65 S' := Prog.Same.pr (.right _ fun a => .right _ fun b => (h a b).left _) _
theorem start_same (h : B.Fit E w) (𝒜 : Adversary B X) (i) :
    (start c E 𝒜 i).Same (sample (unif (Pads c)) >>= fun F => toStart c F E 𝒜 i) := by
  have e (A : Full.Adversary (bare (bare G)) (bareDealing (bareDealing X))) := Full.toBase_relay (G := bare (bare G)) E A
  refine (Prog.Same.of_eq (congrFun (e _) i)).trans ((run_draw _ _ (late_same c h 𝒜) i).trans (.of_eq ?_))
  exact congrArg (Prog.draw _) (funext fun F => (congrFun (e _) i).symm)
theorem solver_same (h : B.Fit E w) (𝒜 : Adversary B X) {Z I' α' T : Type} {V : Z → Type}
    {S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) x.Reply} {k n s}
    (p : Solver.Prepared (fun _ => true) S fits ans k n s) (i : I') :
    (drawn c fun F => S (toStart c F E 𝒜) i).Same (S (start c E 𝒜) i) := by
  obtain ⟨σ, ν, first, host, last, data, rfl, -⟩ := p
  exact (run_draw _ _ (start_same c h 𝒜) i).symm
section
variable (h : B.Fit E w) {𝒜 : Adversary B X} {n m : ℕ} (hA : Asks 𝒜 n m) (W : Widths)
include h hA
theorem short (F : Pads c) (i) : Leaves (·.sigs.length ≤ m) (toStart c F E 𝒜 i) :=
  (Full.toBase_asks (G := bare (bare G)) E (n := sent G (n + 2)) (m := m)
    (toFull_asks (pool_fit h (places c F B)) (counts G B X c F E w h 𝒜 n m hA).1)).2 i
theorem msis_eq : msisTerm c E 𝒜 m = if m ≤ 1 then 0 else World.rom.msis65 (toMsis (start c E 𝒜)) := by
  unfold msisTerm; split
  · rfl
  refine msis_congr fun a => ?_
  have := solver_same c h 𝒜 (Solver.prepared_msis (bare_fit (pool_fit h fun _ => ∅).base) m) a
  simp only [(Solver.cuts (G := bare (bare G)) (E := E) _ (short c h hA _)).1,
    (Solver.cuts (G := bare (bare G)) (E := E) _ (start_short c hA.2)).1] at this
  exact this
theorem key_eq (j : ℕ) : World.rom.mlwe65 (fun a b => drawn c fun F => toKey W (toRank (G := bare (bare G)) E (toStart c F E 𝒜) j) a b) =
    World.rom.mlwe65 (toKey W (toRank (G := bare (bare G)) E (start c E 𝒜) j)) := by
  refine mlwe_congr _ fun a b => ?_
  have := solver_same c h 𝒜 (rank_key (bare_fit (pool_fit h fun _ => ∅).base) W m j) (a, b)
  simp only [rank_cut (G := bare (bare G)) (E := E) (short c h hA _), rank_cut (G := bare (bare G)) (E := E) (start_short c hA.2)] at this
  exact this
theorem sis_eq (j : ℕ) : World.rom.stmsis65 (fun a b => drawn c fun F => toSis W (toRank (G := bare (bare G)) E (toStart c F E 𝒜) j) a b) =
    World.rom.stmsis65 (toSis W (toRank (G := bare (bare G)) E (start c E 𝒜) j)) := by
  refine stmsis_congr fun a b => ?_
  have := solver_same c h 𝒜 (rank_sis (bare_fit (pool_fit h fun _ => ∅).base) W m j) (a, b)
  simp only [rank_cut (G := bare (bare G)) (E := E) (short c h hA _), rank_cut (G := bare (bare G)) (E := E) (start_short c hA.2)] at this
  exact this
theorem keyG_eq (j : ℕ) : Many.mlweG Many.sigma0 (fun a b => drawn c fun F =>
      Many.toKeyG W Many.sigma0 B.most j (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜)) a b) =
    Many.mlweG Many.sigma0 (Many.toKeyG W Many.sigma0 B.most j (Tight.toMany (G := bare (bare G)) E (start c E 𝒜))) := by
  refine mlwe_congr _ fun a b => ?_
  have := solver_same c h 𝒜 (Tight.many_key (bare_fit (pool_fit h fun _ => ∅).base) W Many.sigma0 B.most m j) (a, b)
  simp only [Tight.keySolver, Tight.many_cut (G := bare (bare G)) E _ m (short c h hA _),
    Tight.many_cut (G := bare (bare G)) E _ m (start_short c hA.2)] at this
  exact this
theorem sisMany_eq : World.rom.stmsis65 (fun a b => drawn c fun F =>
      Many.toSisMany W B.most (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜)) a b) =
    World.rom.stmsis65 (Many.toSisMany W B.most (Tight.toMany (G := bare (bare G)) E (start c E 𝒜))) := by
  refine stmsis_congr fun a b => ?_
  have := solver_same c h 𝒜 (Tight.many_sis (bare_fit (pool_fit h fun _ => ∅).base) W B.most m) (a, b)
  simp only [Tight.sisSolver, Tight.many_cut (G := bare (bare G)) E _ m (short c h hA _),
    Tight.many_cut (G := bare (bare G)) E _ m (start_short c hA.2)] at this
  exact this
end
theorem draws : Draws := fun _ _ _ c _ _ h 𝒜 => ⟨late_same c h 𝒜, fun _ _ hA W _ _ =>
  ⟨by simp only [lattice, stockFew, msis_eq c h hA, key_eq c h hA, sis_eq c h hA],
    by simp only [target, Tight.oneTarget, msis_eq c h hA, keyG_eq c h hA, sisMany_eq c h hA]⟩⟩

/-! ## The bound under the rules -/
theorem mean_sqrt {T : Type} [Fintype T] [Nonempty T] (g : T → ℝ) (h : ∀ t, 0 ≤ g t) : 𝔼 t, √(g t) ≤ √(𝔼 t, g t) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := expect_mul_sq_le_sq_mul_sq (univ : Finset T) (fun t => √(g t)) fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, expect_const univ_nonempty, Real.sq_sqrt (h _)] at this
  exact this
theorem mean_lift {T : Type} [Fintype T] [Nonempty T] (v : Rules) (c : ℕ) (y : ℝ) (f : T → ℝ)
    (h : ∀ t, 0 ≤ f t + y + v.hideE 1 c (1 / q ^ 17)) (hx : 0 ≤ v.hideX 1 c (1 / q ^ 17)) :
    𝔼 t, liftFew v c y (f t) ≤ liftFew v c y (𝔼 t, f t) := by
  simp only [liftFew]
  generalize v.hideX 1 c (1 / q ^ 17) = e at hx
  generalize v.hideE 1 c (1 / q ^ 17) = u at h
  have m : (𝔼 t, f t) + y + u = 𝔼 t, (f t + y + u) := by simp only [expect_add_distrib, expect_const univ_nonempty]
  have j := mean_sqrt (fun t => f t + y + u) h
  have n : 0 ≤ 𝔼 t, (f t + y + u) := expect_nonneg fun t _ => h t
  rw [m, add_sq, Real.sq_sqrt n]
  have : ∀ t, (√(f t + y + u) + e) ^ 2 = (f t + y + u) + 2 * e * √(f t + y + u) + e ^ 2 := fun t => by
    rw [add_sq, Real.sq_sqrt (h t)]; ring
  simp only [this]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
  nlinarith
theorem lift_mono (v : Rules) (c : ℕ) (y : ℝ) {a b : ℝ} (h : a ≤ b) (hx : 0 ≤ v.hideX 1 c (1 / q ^ 17)) :
    liftFew v c y a ≤ liftFew v c y b := by
  simp only [liftFew]; gcongr
theorem pairs_nonneg (x : ℕ) : (0 : ℝ) ≤ x * (x - 1) := by
  rcases x with _ | x
  · simp
  · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) x]
theorem unforgeable_of (H : Hops) (rc : RankCounts) (hR : Hashed.Reduces) (hU : Hashed.Unforgeable) : Unforgeable := by
  refine ⟨fun k j n => ?_, fun k d h j n => ?_, ?_⟩
  · have := pairs_nonneg (j * k + n)
    push_cast at this
    simp only [Rules.counted, Gains.counted]
    exact ⟨le_rfl, by positivity, by positivity, by positivity⟩
  · simp only [Rules.quantum, Gains.quantum]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  intro G B X c E w hB hX W eS μ fit 𝒜 n m v hA hv hp v'
  refine (hU G B X c E w hB hX W eS μ fit 𝒜 n m v hA hv).trans (add_le_add le_rfl ?_)
  have side (F) : 0 ≤ B.most * v'.set 2 (4 * G.L + 8 * m + 4 + (bare (bare G)).extra 0 (sent G (n + 2)) m) G.L (G.L * μ) +
      latticeFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most W eS := by
    obtain ⟨f, as, u⟩ := (hR G B X c E w hB _ n m _ hA hv).2 F
    obtain ⟨p₁, p₂⟩ := Lists.counts (bare G) _ (bareDealing X) E 0 f _ _ m _ as u
    exact side_nonneg (G := bare (bare G)) (X := bareDealing (bareDealing X)) H rc (bare_fit f.base) fit B.most p₁ p₂
  have hp' : NotNegative v' := fun _ _ => hp _ _
  have e (F) : rest c F E 𝒜 W eS μ w n m v =
    liftFew v' 0 0 (innerFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most W eS μ 0 (sent G (n + 2)) m v') := rfl
  simp only [e, innerFew]
  clear_value v'
  refine (mean_lift v' 0 0 _ (fun F => ?_) (hp' _ _).1).trans (lift_mono v' 0 0 ?_ (hp' _ _).1)
  · refine add_nonneg (add_nonneg (add_nonneg ?_ (sq_nonneg _)) le_rfl) (hp' _ _).2.1
    split; exacts [le_rfl, ENNReal.toReal_nonneg]
  rw [expect_add_distrib, msisTerm_eq, msis_eq c hB hA]
  refine add_le_add le_rfl ((mean_lift v' _ _ _ (fun F => add_nonneg (add_nonneg (side F) (add_nonneg (hp' _ _).2.2.1 (hp' _ _).2.2.2))
    (hp' _ _).2.1) (hp' _ _).1).trans (le_of_eq ?_))
  congr 1
  simp only [latticeFew, expect_add_distrib, expect_const univ_nonempty, expect_sum_comm, ← mul_expect, ← mlwe_drawn, ← stmsis_drawn,
    key_eq c hB hA, sis_eq c hB hA]
end RangeKeys.Hashed.Lazy
