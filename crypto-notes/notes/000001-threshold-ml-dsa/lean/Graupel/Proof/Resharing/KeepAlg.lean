import Graupel.Proof.Top.NumRanged
import Graupel.Proof.TwoBindAll
import Graupel.Proof.TwoWeightsAll
import Graupel.Proof.TwoWholeEchoWeighRare
import Graupel.Witness.Resharing.Alg
open Graupel.Proof Graupel.Proof.Two.Weights Graupel.Reshare.Range Graupel.Reshare.ZeroRows
/-! # Graupel across resharing: lists that pass on shares that are not true, and odd keys -/
noncomputable section
namespace Graupel.Reshare.Keep
open Classical Finset Function Common Polynomial
open Graupel.Proof.Two.Weights (Drawn decode eps)
open Graupel.Proof.Bind (Shares coefs)
open Graupel.Reshare.Range (chance)
variable {T N : ℕ}

/-- The phases of the encryptions of zero under x are short, and the halves are not bad. -/
def Good (table : Table) (x : RQ) : Prop := (∃ e : Fin 3 → Coefficients, ∀ z, Bind.norm (e z) ≤ 42200 ∧
  (zeroRow table z).1 = -(zeroRow table z).2 * x + ringElement (e z)) ∧ ¬ Bad (2 ^ 92 + 2 ^ 22) fun z => (zeroRow table z).2
/-- The weights y let the lists of the parties H pass, while some T of their shares open another value than x. -/
def Far (table : Table) (x : RQ) (T N : ℕ) (H : Finset Party) (p : Party → Point) (y : Two.Weights.Drawn) : Prop :=
  Good table x ∧ Spread (fun z => (zeroRow table z).2) ∧ 0 < T ∧ (∀ i ∈ H, i.val < N) ∧
    (∃ l, Passes T N l ∧ ∀ i ∈ H, l i = listOf table (decode y) (p i)) ∧
    ∃ P ⊆ H, T ≤ #P ∧ ∑ i ∈ P, lagrange P i • (p i).1 ≠ x
def across : ZQ ≃+* ZMod Graupel.Q := ZMod.ringEquivCongr Actual.same_modulus
theorem across_coef (x : RQ) (k) : across (coefficients x k) = coefs x k :=
  ZMod.val_injective _ ((ZMod.ringEquivCongr_val ..).trans (Actual.coef_val x k))
theorem across_small {a : ZQ} (h : |a.valMinAbs| < 2 ^ 85) : Range.Under (2 ^ 85) (across a) := by
  have e : (((across a).valMinAbs : ℤ) : ZMod Graupel.Q) = ((a.valMinAbs : ℤ) : ZMod Graupel.Q) := by
    rw [ZMod.coe_valMinAbs, ← map_intCast across, ZMod.coe_valMinAbs]
  have := ZMod.natAbs_min_of_le_div_two _ _ _ e (ZMod.natAbs_valMinAbs_le _)
  rw [Int.abs_eq_natAbs] at h
  unfold Range.Under; omega
theorem sum_split {R : Type} [AddCommMonoid R] {m n N : ℕ} (h : m * n = N) (f : Fin N → R) : ∑ k, f k =
    ∑ z : Fin m, ∑ k : Fin n, f (Fin.cast h (finProdFinEquiv (z, k))) := by
  subst h; exact (finProdFinEquiv.sum_comp f).symm.trans (Fintype.sum_prod_type _)
theorem across_sum {m n : ℕ} (a : ZQ) (w : Fin m → Fin n → ℤ) (c : Fin m → Fin n → ZQ) :
    across (a + ∑ z, ∑ k, w z k * c z k) = ∑ z, ∑ k, w z k * across (c z k) + across a := by
  simp only [map_add, map_sum, map_mul, map_intCast, add_comm]
theorem inner_split {Q m n N : ℕ} (h : m * n = N) (w : Fin N → ℤ) (x : Fin N → ZMod Q) : Range.inner w x =
    ∑ z : Fin m, ∑ k : Fin n, w (Fin.cast h (finProdFinEquiv (z, k))) * x (Fin.cast h (finProdFinEquiv (z, k))) := sum_split h _
theorem across_list (table : Table) (w : Weights) (p : Point) (v) : across (listOf table w p v) =
    Range.inner (n := 46080) (w v) (joined fun z => (zeroRow table z).1 + (zeroRow table z).2 * p.1) + across (p.2 v) := by
  refine (across_sum (m := 3) (n := 60 * 256) ..).trans ?_
  rw [inner_split (m := 3) (n := 60 * 256) (by norm_num), add_left_inj]
  with_reducible refine sum_congr rfl fun z _ => sum_congr rfl fun k _ => ?_
  rw [across_coef]
  have a : (k.val + 60 * 256 * z.val) / 15360 = z := by omega
  have b : (k.val + 60 * 256 * z.val) % 15360 = k := by omega
  simp only [joined, Fin.val_cast, finProdFinEquiv_apply_val, a, b]
  exact congrArg (fun i => ((w v i : ℤ) : ZMod Graupel.Q) * _) (Fin.ext (add_comm (15360 * z.val) k.val))
/-- The party at the point i. -/
def seatAt (i : ℕ) : Party := .ofNat 128 (i - 1)
theorem seatAt_succ (i : Party) : seatAt (i.val + 1) = i := Fin.ext (by simp [seatAt])
/-- Lists that pass lie on polynomials. -/
theorem passes_poly (pos : 0 < T) {l : Party → Values} (h : Passes T N l) (v) : ∃ q : ZQ[X], q.natDegree < T ∧
    |(q.eval 0).valMinAbs| < 2 ^ 85 ∧ ∀ i : Party, i.val < N → q.eval (point i) = l i v := by
  let S : Finset Party := {j | j.val < T}
  let q : ZQ[X] := ∑ j ∈ S, (∏ k ∈ S.erase j, (X - C (point k)) * C (Ring.inverse (point j - point k))) * C (l j v)
  have ev (a) : q.eval a = (∑ j ∈ S, basis point S a j • l j) v := by
    simp only [q, basis, eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨q, (natDegree_sum_le_of_forall_le (n := T - 1) _ _ fun j hj => ?_).trans_lt (by omega), ev 0 ▸ h.2 v,
    fun i m => (ev _).trans (congrFun (h.1 i m) v).symm⟩
  refine (natDegree_mul_C_le ..).trans ((natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun k _ =>
    (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)).trans ?_))
  rw [card_erase_of_mem hj, smul_eq_mul, Fin.card_filter_val_lt]; omega
/-- Values on a polynomial open its value at 0. -/
theorem opens_poly {P : Finset Party} {q : RQ[X]} (h : q.natDegree < T) (room : T ≤ #P) :
    ∑ i ∈ P, lagrange P i • q.eval ((i.val + 1 : ℕ) : RQ) = q.eval 0 := by
  have low : Low T fun a : ZQ => ∑ k ∈ range T, a ^ k • q.coeff k := low_sum fun k m => by
    simpa using low_poly (X ^ k) ((natDegree_X_pow_le _).trans_lt (mem_range.1 m)) (q.coeff k)
  have ev (n : ℕ) : q.eval (n : RQ) = ∑ k ∈ range T, (n : ZQ) ^ k • q.coeff k := by
    rw [eval_eq_sum_range' h]
    exact sum_congr rfl fun k _ => by rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  have := low P room ((0 : ℕ) : ZQ)
  simp only [point, ← ev] at this
  rwa [Nat.cast_zero, Nat.cast_zero] at this
theorem far_rare (table x T N H p) : Range.chance (unif Two.Weights.Drawn) (Far table x T N H p) ≤ .ofReal eps := by
  by_cases g : Good table x ∧ Spread (fun z => (zeroRow table z).2) ∧ T ≤ #H
  swap
  · exact Bind.chance_never _ (fun y ⟨a, b, _, _, _, P, s, c, _⟩ => g ⟨a, b, c.trans (card_le_card s)⟩) _
  obtain ⟨⟨⟨e, he⟩, good⟩, spread, many⟩ := g
  have inj : Injective fun i : Party => i.val + 1 := fun _ _ c => Fin.ext (Nat.succ_injective c)
  refine le_trans (Range.chance_mono _ ?_) (Two.Weights.held.1.1.2 _ (claims.2.2.2.1.1 T
    (H.image fun i => i.val + 1) x _ e (fun i => (p (seatAt i)).1) (fun i v => across ((p (seatAt i)).2 v))
    ⟨⟨fun i m => ?_, (card_image_of_injective _ inj).symm ▸ many⟩, spread, good, fun z => (he z).1⟩))
  · rintro y - ⟨-, -, pos, inside, ⟨l, ok, lists⟩, P, sub, room, ne⟩
    refine ⟨fun v => ?_, fun ⟨q, deg, zero, hit⟩ => ne ?_⟩
    · obtain ⟨q, deg, small, hit⟩ := passes_poly pos ok v
      refine ⟨_, across_small small, q.map (across : ZQ →+* _), natDegree_map_le.trans_lt deg, ?_, fun i m => ?_⟩
      · simpa using eval_map_apply (across : ZQ →+* _) (p := q) 0
      · obtain ⟨j, mj, rfl⟩ := mem_image.1 m
        rw [← map_natCast (across : ZQ →+* _), eval_map_apply]
        simp only [seatAt_succ, ← (he _).2]
        exact (congrArg across ((hit j (inside j mj)).trans (congrFun (lists j mj) v))).trans (across_list ..)
    · rw [← zero, ← opens_poly deg room]
      exact sum_congr rfl fun i m => by rw [hit _ (mem_image_of_mem _ (sub m))]; simp only [seatAt_succ]
  · obtain ⟨j, -, rfl⟩ := mem_image.1 m
    exact mem_Icc.2 (by omega)

/-! ## Odd keys -/
theorem short_of {x : RQ} (h : Within (coefficients x) 0 (42200 / realQ)) :
    ∃ e, Bind.norm e ≤ 42200 ∧ x = ringElement e := by
  obtain ⟨e, l, a⟩ := h
  have Q : (0 : ℝ) < realQ := by unfold realQ; norm_num
  have q : ((Graupel.Q : ℕ) : ℝ) = realQ := by norm_num [Graupel.Q, realQ, primes, Fin.prod_univ_succ]
  choose z hz using fun i => (Up.aims_val (coefficients x i)).differ (a i)
  refine ⟨fun i => (coefficients x i).val - Graupel.Q * z i, Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩,
    coefficients.injective (Eq.trans (funext fun i => ?_) (Actual.coef_red _).symm)⟩
  · have m (i) : ((((coefficients x i).val - Graupel.Q * z i : ℤ)) : ℝ) = realQ * e i := by
      have := hz i
      rw [div_eq_iff Q.ne', Pi.zero_apply] at this
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, q, this]; ring
    simp only [m, mul_pow, ← mul_sum]
    rw [div_pow, le_div_iff₀' (by positivity)] at l
    exact l
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val]
theorem odd_le (E : Evaluator) : Range.chance keyGenDist (fun κ => ¬ Good κ.table (ringElement κ.ok)) ≤
    .ofReal (2 ^ (-1248 : ℝ)) + 2 ^ (-480000 : ℝ) := by
  have a := Two.Actual.sizes _ _ _ E.host 0 0 ∅ (Graupel.rosters E 0 0 ∅) rfl
  have b : Range.chance (Two.Actual.keys engine) (fun κ => Bad (2 ^ 92 + 2 ^ 22) (zeroRows κ.table.a')) ≤
      2 ^ (-480000 : ℝ) := by
    rw [Range.chance_eq]
    refine (Two.Whole.start_half (E := engine) fun a => ind (Bad (2 ^ 92 + 2 ^ 22) (zeroRows a))).trans_le ?_
    rw [← Range.chance_eq]
    refine (Bind.chance_onto zeroRows.toAddMonoidHom (fun y => ⟨(0, 0, y, 0), rfl⟩) _).trans_le
      (le_of_eq_of_le ?_ (claims.2.2.1 _ claims.2.2.2.1.2))
    rw [halves, Bind.half_eq, Weights.each_unif]
  rw [← keyGenLaw_below, chance, PMF.toOuterMeasure_map_apply] at a
  rw [← keyGenLaw_below, Range.chance, PMF.toOuterMeasure_map_apply] at b
  refine (MeasureTheory.measure_mono fun κ bad => ?_).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add a b))
  by_contra no
  obtain ⟨x, y⟩ := not_or.1 no
  choose e he using fun z => short_of ((not_not.1 x).1 z)
  exact bad ⟨⟨e, fun z => ⟨(he z).1, by rw [← (he z).2]; exact (by ring : (zeroRow κ.table z).1 =
    -(zeroRow κ.table z).2 * ringElement κ.ok + ((zeroRow κ.table z).1 + (zeroRow κ.table z).2 * ringElement κ.ok))⟩⟩, y⟩
end Graupel.Reshare.Keep
