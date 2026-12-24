import Common.Channels.Quantum.Proof.CoreTools
import Graupel.Witness.Release.Records
import Graupel.Witness.Tamper.Correct
/-! # Graupel after a tampered key generation: the dealer's keys against keys that are moved by one unit -/
noncomputable section
namespace Graupel.Tamper.Shift
open Classical Finset Function Common
open scoped ENNReal
variable {α β : Type}

/-- One of the two signs. -/
def sign (b : Bool) : ℤ := if b then 1 else -1
/-- The distribution p lies below 8 / 7 times the sum of its moves by u and by -u. -/
def Below [AddCommGroup α] (p : PMF α) (u : α) : Prop :=
  ∀ F : α → ℝ≥0∞, mean p F ≤ 8 / 7 * ∑ b, mean p fun x => F (x + sign b • u)
theorem through (p : PMF β) {F : β → ℝ≥0∞} {G : Bool → β → ℝ≥0∞} (h : ∀ x, F x ≤ 8 / 7 * ∑ b, G b x) :
    mean p F ≤ 8 / 7 * ∑ b, mean p (G b) := (mean_mono p fun x _ => h x).trans_eq ((mean_mul ..).trans (congrArg _ (mean_sum ..)))
theorem of_point {p : PMF ℤ} (h : ∀ x, p x ≤ 8 / 7 * p (x - 1) ∨ p x ≤ 8 / 7 * p (x + 1)) : Below p 1 := fun F => by
  have move (c : ℤ) : mean p (fun x => F (x + c)) = ∑' x, p (x - c) * F x :=
    Eq.trans (by simp [mean]) ((Equiv.addRight c).tsum_eq fun x => p (x - c) * F x)
  simp only [Fintype.sum_bool, sign, if_true, Bool.false_eq_true, if_false, smul_eq_mul, mul_one, move, sub_neg_eq_add]
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← add_mul, ← mul_assoc, mul_add]
  exact mul_le_mul_left ((h x).elim le_add_right le_add_left) _
theorem gauss_step {s : ℝ} (hs : 2 ≤ s) (u : ℝ) (x y : ℤ) (h : (y - u) ^ 2 ≤ (x - u) ^ 2 + 1) : gauss s u x ≤ 8 / 7 * gauss s u y := by
  have pos : 0 < s := by linarith
  rw [Gauss.gauss_apply pos.ne', Gauss.gauss_apply pos.ne', show (8 / 7 : ℝ≥0∞) = .ofReal (8 / 7) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num), ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Gauss.theta_pos pos u).le)
  have e : Real.exp (1 / 8) ≤ 8 / 7 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)
  rw [Gauss.rho, Gauss.rho, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem gauss_sides {s : ℝ} (hs : 2 ≤ s) (u : ℝ) (x : ℤ) :
    (u ≤ x → gauss s u x ≤ 8 / 7 * gauss s u (x - 1)) ∧ (x ≤ u → gauss s u x ≤ 8 / 7 * gauss s u (x + 1)) :=
  ⟨fun h => gauss_step hs u _ _ (by push_cast; nlinarith), fun h => gauss_step hs u _ _ (by push_cast; nlinarith)⟩
theorem below_gauss {s : ℝ} (hs : 2 ≤ s) : Below (gauss s) 1 :=
  of_point fun x => (le_total 0 (x : ℝ)).imp (gauss_sides hs 0 x).1 (gauss_sides hs 0 x).2
theorem below_round (a : ℝ) : Below (noisyRound a) 1 := of_point fun x => by
  have sides := gauss_sides le_rfl a x
  unfold noisyRound Common.given
  split_ifs
  swap; · exact (le_total a x).imp sides.1 sides.2
  simp only [PMF.filter_apply, Set.indicator, Set.mem_ofPred_eq]
  by_cases u : |x - a| ≤ 27
  swap; · simp [u]
  rw [abs_le] at u
  refine (le_total a x).imp (fun h => ?_) fun h => ?_ <;> rw [if_pos (abs_le.2 u), if_pos (by
    push_cast; rw [abs_le]; constructor <;> linarith), ← mul_assoc]
  exacts [mul_le_mul_left (sides.1 h) _, mul_le_mul_left (sides.2 h) _]
theorem Below.each [AddCommGroup α] {n : ℕ} {p : Fin n → PMF α} {i : Fin n} {u : α} (h : Below (p i) u) :
    Below (each n p) (Pi.single i u) := fun F => by
  refine (mean_each_update p i _).trans_le ((h _).trans_eq (congrArg _ (sum_congr rfl fun b _ => Eq.trans
    (congrArg _ (funext fun x => congrArg _ (funext fun v => congrArg F (funext fun j => ?_))))
    (mean_each_update p i fun x => F (x + sign b • Pi.single i u)).symm)))
  by_cases e : j = i
  · subst e; simp
  · simp [e]

/-- The keys with Γ, the seed values and the error of the key row moved by g, m and u. -/
def moved (g : Gamma) (m : Fin 3 → Parts) (u : Coefficients) (κ : Keys) : Keys :=
  { κ with table := { κ.table with bodiesSk := κ.table.bodiesSk + payloadSk (0, m) 0 g
                                   bodiesOk := κ.table.bodiesOk + (0, ringElement u, 0, 0) }
           Γ := κ.Γ + g, sk := (κ.sk.1, κ.sk.2 + m) }
def g₀ : Gamma := Pi.single 0 1
def m₀ : Fin 3 → Parts := Pi.single 0 (Pi.single 0 (Pi.single 0 1))
def u₀ : Coefficients := Pi.single 0 1
/-- A function of the dealer's draws. -/
abbrev Draws := Key → Key → Pair → Gamma → (Fin 5 → LockSecret) → Parts → (Fin 3 → Parts) → Coefficients → rowsSk.R →
  RowValues rowsUnderOk → Coefficients → (Fin 3 → RQ) → (Fin 20 → LockRing) → ℝ≥0∞
/-- Its mean. -/
def spread (f : Draws) : ℝ≥0∞ := mean (unif Key) fun ρ => mean (unif Key) fun seed => mean testedKey fun s =>
  mean (roundedGamma (gammaCentre s)) fun Γ => mean (each 5 fun _ => lockSecret) fun l => mean (partsOf sparseTernary) fun S =>
  mean (each 3 fun _ => partsOf (gauss 284.3)) fun w => mean rowsOk.secret fun ok => mean rowsSk.noise fun e =>
  mean (rowErrors rowsUnderOk) fun e₁ => mean (coefficientsOf (gauss 4.53)) fun v =>
  mean (each 3 fun _ => (coefficientsOf (gauss 4.53)).map ringElement) fun e₃ =>
  mean (each 20 fun _ => (coefficientsOf (gauss 4.53)).map LockRing.element) fun e₄ => f ρ seed s Γ l S w ok e e₁ v e₃ e₄
section
attribute [local irreducible] mean
variable (f : Draws)
theorem one : spread f ≤ 8 / 7 * ∑ b, spread fun ρ seed s Γ => f ρ seed s (Γ + sign b • g₀) := by
  unfold spread
  iterate 3 refine through _ fun _ => ?_
  exact Below.each (i := 0) (below_round _) _
theorem two : spread f ≤ 8 / 7 * ∑ b, spread fun ρ seed s Γ l S w => f ρ seed s Γ l S (w + sign b • m₀) := by
  unfold spread
  iterate 6 refine through _ fun _ => ?_
  exact Below.each (i := 0) (Below.each (i := 0) (Below.each (i := 0) (below_gauss (by norm_num)))) _
theorem three : spread f ≤ 8 / 7 * ∑ b, spread fun ρ seed s Γ l S w ok e e₁ v => f ρ seed s Γ l S w ok e e₁ (v + sign b • u₀) := by
  unfold spread
  iterate 10 refine through _ fun _ => ?_
  exact Below.each (i := 0) (below_gauss (by norm_num)) _
end
variable (G : (z : Oracle) → z.Ans) (H : Keys → ℝ≥0∞)
/-- The value of H on the keys that the draws give. -/
def onKeys : Draws := fun ρ seed s Γ l S w ok e e₁ v e₃ e₄ =>
  let A := G (.expandA ρ); let a := G (.halvesSk seed); let a' := G (.halvesOk seed)
  H ⟨⟨⟨ρ, image A s, seed, -(a * rowsSk.into (S, w)) + e + payloadSk (S, w) s Γ,
    -(a' * rowsOk.into ok) + (e₁, ringElement v, e₃, e₄) + payloadOk (S, w) s.1 l ok⟩, A, a, a'⟩, s, Γ, l, (S, w), ok⟩
theorem mean_keys : mean (fixed G keyGen) H = spread (onKeys G H) := by
  show mean (PMF.bind _ fun ρ => PMF.bind _ fun seed => PMF.bind _ fun s => PMF.bind _ fun Γ => PMF.bind _ fun l =>
    PMF.bind _ fun sk => PMF.bind _ fun ok => PMF.bind _ fun b => PMF.bind _ fun b' => PMF.pure _) _ = _
  simp only [spread, onKeys, mean_bind, mean_bind', Rows.body, mean_map, skSecrets, okErrors, mean_pure, mean_pure']
theorem onKeys_moved (g m u) : onKeys G (fun κ => H (moved g m u κ)) =
    fun ρ seed s Γ l S w ok e e₁ v => onKeys G H ρ seed s (Γ + g) l S (w + m) ok e e₁ (v + u) := by
  funext ρ seed s Γ l S w ok e e₁ v e₃ e₄
  have a := Premise.payload_moved (S, w) m s Γ g
  have b := Premise.payload_kept (S, w) m s.1 l ok
  have c : ((e₁, ringElement (v + u), e₃, e₄) : rowsOk.R) = (e₁, ringElement v, e₃, e₄) + (0, ringElement u, 0, 0) := by
    simp only [Prod.mk_add_mk, add_zero, Proof.Bind.red_add]
  unfold onKeys moved
  dsimp only at a b ⊢
  rw [a, b, c, ← add_assoc, ← add_assoc, add_right_comm _ (payloadOk ..)]
theorem keys_below : mean (fixed G keyGen) H ≤
    8 / 7 * ∑ a, 8 / 7 * ∑ b, 8 / 7 * ∑ c, mean (fixed G keyGen) fun κ => H (moved (sign a • g₀) (sign b • m₀) (sign c • u₀) κ) := by
  simp only [mean_keys, onKeys_moved]
  exact (one _).trans (mul_le_mul_right (sum_le_sum fun a _ => (two _).trans
    (mul_le_mul_right (sum_le_sum fun b _ => three _) _)) _)
omit G H
attribute [local irreducible] keyGen mean in
/-- For some signs, a game on the moved keys is lost with at least 1 / 12 of the chance on the dealer's keys. -/
theorem some_signs (f : Keys → Prog Oracle Oracle.Ans Prop) : ∃ a b c, 1 - (Env.random Oracle.dist).Pr (keyGen >>= f) ≤
    12 * (1 - (Env.random Oracle.dist).Pr (keyGen >>= fun κ => f (moved (sign a • g₀) (sign b • m₀) (sign c • u₀) κ))) := by
  let q (s : Bool × Bool × Bool) := keyGen >>= fun κ => f (moved (sign s.1 • g₀) (sign s.2.1 • m₀) (sign s.2.2 • u₀) κ)
  have miss (p : Prog Oracle Oracle.Ans Prop) : 1 - (Env.random Oracle.dist).Pr p =
      (mean (lazy Oracle.dist p fun _ => none) fun b => ind (¬ b)).toReal := by
    rw [← Control.pr_not, Env.Pr, Out.law_random, lazy_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, mean_ind]
    simp [Set.preimage]
  have top (p : PMF Prop) : (mean p fun b => ind (¬ b)) ≠ ⊤ := by
    rw [mean_ind]; exact ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))).trans_lt ENNReal.one_lt_top |>.ne
  obtain ⟨s, most⟩ := Finite.exists_max fun s => mean (lazy Oracle.dist (q s) fun _ => none) fun b => ind (¬ b)
  refine ⟨s.1, s.2.1, s.2.2, ?_⟩
  rw [miss, miss, ← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (top _)) ?_
  have : ∀ z : Oracle, Countable z.Ans := fun z => by cases z <;> infer_instance
  refine (Channels.Fixed.lazy_le_of_fixed Oracle.dist _ (sample (unif _) >>= q) _ (fun b => 12 * ind (¬ b)) 0 fun g => ?_).trans ?_
  swap
  · rw [add_zero]
    refine (mean_bind ..).trans_le ((mean_mono _ fun s' _ => (mean_mul ..).trans_le (mul_le_mul_right (most s') _)).trans_eq (mean_const ..))
  have flat (X : Bool × Bool × Bool → ℝ≥0∞) : mean (unif _) X = 8⁻¹ * ∑ s, X s := by
    simp [mean, tsum_fintype, PMF.uniformOfFintype_apply, mul_sum]
  rw [add_zero, Hop.fixed_bind, mean_bind, show fixed g (sample (unif _) >>= q) = (unif _).bind fun s => fixed g (q s) from rfl, mean_bind]
  refine (keys_below g _).trans ?_
  simp only [flat, q, Hop.fixed_bind, mean_bind, mean_mul, Fintype.sum_prod_type, ← mul_sum, ← mul_assoc]
  refine mul_le_mul_left ((ENNReal.toReal_le_toReal ?_ ?_).1 ?_) _
  · finiteness
  · finiteness
  · norm_num
end Graupel.Tamper.Shift
