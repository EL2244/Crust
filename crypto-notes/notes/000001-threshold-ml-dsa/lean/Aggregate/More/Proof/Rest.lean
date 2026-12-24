import Aggregate.Inner.Proof.Machine.C3
import Aggregate.Inner.Proof.Opening.Rounds
import Aggregate.More.Statement.Scalar
import Aggregate.Outer.Proof.Constraints.Batch
import Aggregate.Outer.Proof.Keccak.Lin
open Aggregate.Iop.Inner Aggregate.Iop.Keccak Compressed

/-! # Rows, statement and batching with coins from the large field -/

noncomputable section
namespace Aggregate.More
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E] {κ : ℚ}
attribute [local irreducible] chance
set_option linter.unusedSectionVars false
variable (X : System K E)

theorem lam_eq (ρ e : E) : X.sys.lam ρ e = e := by simp [Sys.lam, System.sys]

theorem rows_doomed (h3 : 3 / (Fintype.card E : ℚ) ≤ κ) (W : ℕ → K) (τ : ℕ → E) :
    ∀ (k : ℕ) (st : E × (ℕ → E)), RowBad X.sys W τ 0 k st →
      Doomed (ENNReal.ofReal κ) (fun st' => ¬ RowBad X.sys W τ 0 0 st') (rows τ k st)
  | 0, st, h => by simpa [rows] using h
  | k + 1, st, h => by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have hT := isPoly_rowSum X.sys W τ 0 k st.2
    have hs := rowSum_succ X.sys W τ 0 k st.2
    unfold rows
    split_ifs at hT hs ⊢ with hk
    · intro c
      refine doomed_draw_of _ ((round_bad X.sys (by norm_num) h (isPoly_hi st.1 c.1 c.2 (τ k)) hT fun e => ?_).trans
        (le_trans (by gcongr; norm_num) h3)) fun r hr => rows_doomed h3 W τ k _ (not_not.1 hr)
      rw [hs, ← e, ← e]
      linear_combination (-(τ k * st.1 + τ k * c.2 + τ k * (1 + τ k) * c.1)) * h2
    · intro c
      refine doomed_draw_of _ ((round_bad X.sys (by norm_num) h (isPoly_lo c.1 (st.1 + c.2.1 + c.2.2) c.2.1 c.2.2) hT
        fun e => ?_).trans (by exact_mod_cast h3)) fun r hr => rows_doomed h3 W τ k _ (not_not.1 hr)
      rw [hs, ← e, ← e]
      linear_combination (-(c.1 + c.2.1 + c.2.2)) * h2

/-- The gap of the statement's claim. -/
def stPoly (W : ℕ → K) (t : E) : E := ∑ j ∈ range (2 ^ (X.ly.sl - 3)), eqv (X.ly.sl - 3) (drop 2 (powers t)) j *
  ∑ i ∈ range 8, low X t i * stGap X.sys W (8 * j + i)

theorem block_value (hS : Lay X.sys) (W : ℕ → K) {i : ℕ} (hi : i < 2 ^ X.ly.sl) :
    X.sys.valueOf W (fun p => X.sys.stWeight (bitsOf i) (logicalPt X.ly p)) =
      algebraMap K E (W (X.ly.phys (X.ly.top - 2 ^ X.ly.sl + i))) := by
  have h := st_gap X.sys hS W (bitsOf i)
  have e : X.sys.stClaim (bitsOf i) = algebraMap K E (X.stmt.getD i 0) := by
    rw [← sum_eqv_bits (E := E) hi fun j => algebraMap K E (X.stmt.getD j 0)]
    refine sum_subset (range_subset_range.2 hS.2.2.2.2.2.2.2.1) fun j _ hj => ?_
    rw [List.getD_eq_default _ _ (by simpa [System.sys] using hj)]; simp
  rw [e] at h
  exact add_left_cancel (h.trans (sum_eqv_bits hi _))

theorem stWeight_sum (h3 : 3 ≤ X.ly.sl) (t : E) (q : ℕ → E) : stWeight X t q =
    ∑ j ∈ range (2 ^ (X.ly.sl - 3)), ∑ i ∈ range 8, eqv (X.ly.sl - 3) (drop 2 (powers t)) j * low X t i *
      X.sys.stWeight (bitsOf (8 * j + i)) q := by
  have e : ∀ j i, i < 8 → eqPt X.ly.sl (bitsOf (8 * j + i)) q = eqv 3 q i * eqv (X.ly.sl - 3) (drop 3 q) j := by
    intro j i hi
    have := eqv_split 3 (X.ly.sl - 3) q (l := i) hi j
    rw [Nat.add_sub_cancel' h3] at this
    rw [← this, ← eqPt_bits]
    exact prod_congr rfl fun _ _ => by ring
  rw [stWeight, (AffOn.eqPt_right (X.ly.sl - 3) (drop 2 (powers t))).extends (drop 3 q), mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  show _ = _ * (eqPt X.ly.sl _ q * _)
  rw [e j i (mem_range.1 hi), eqPt_bits]
  simp only [System.sys]
  ring

theorem lt_block (h3 : 3 ≤ X.ly.sl) {j i : ℕ} (hj : j < 2 ^ (X.ly.sl - 3)) (hi : i < 8) : 8 * j + i < 2 ^ X.ly.sl := by
  have : 2 ^ X.ly.sl = 8 * 2 ^ (X.ly.sl - 3) := by rw [← Nat.add_sub_cancel' h3, pow_add]; simp
  omega

theorem st_gap' (hS : Lay X.sys) (h3 : 3 ≤ X.ly.sl) (W : ℕ → K) (t : E) :
    stClaim X t + X.sys.valueOf W (fun p => stWeight X t (logicalPt X.ly p)) = stPoly X W t := by
  have : X.sys.valueOf W (fun p => stWeight X t (logicalPt X.ly p)) = ∑ j ∈ range (2 ^ (X.ly.sl - 3)), ∑ i ∈ range 8,
      eqv (X.ly.sl - 3) (drop 2 (powers t)) j * low X t i *
        X.sys.valueOf W (fun p => X.sys.stWeight (bitsOf (8 * j + i)) (logicalPt X.ly p)) := by
    simp only [Sys.valueOf, stWeight_sum X h3, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [this, stClaim, stPoly, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [block_value X hS W (lt_block X h3 (mem_range.1 hj) (mem_range.1 hi))]
  simp only [stGap, System.sys]
  ring

theorem aff_stWeight' (hS : Lay X.sys) (h3 : 3 ≤ X.ly.sl) (t : E) : AffOn (Set.Iio X.ly.mu) (stWeight X t) := by
  rw [funext (stWeight_sum X h3 t)]
  exact AffOn.sum _ fun _ _ => AffOn.sum _ fun _ _ => (aff_stWeight X.sys hS _).const_mul _

theorem chance_stPoly (hY : LinearIndependent K fun i : Fin 4 => X.Y ^ (i : ℕ)) (h3 : 3 ≤ X.ly.sl) {W : ℕ → K}
    (h : ∃ i < 2 ^ X.ly.sl, stGap X.sys W i ≠ 0) :
    chance {t : E | stPoly X W t = 0} ≤ ((2 ^ X.ly.sl : ℕ) : ℚ) / Fintype.card E := by
  let half (a j : ℕ) : E := ∑ i ∈ range 4, X.Y ^ i * stGap X.sys W (8 * j + (4 * a + i))
  obtain ⟨A, hA, eA, zA⟩ := pow_point (X.ly.sl - 3) (half 0)
  obtain ⟨B, hB, eB, zB⟩ := pow_point (X.ly.sl - 3) (half 1)
  have two : 2 ^ X.ly.sl = 8 * 2 ^ (X.ly.sl - 3) := by rw [← Nat.add_sub_cancel' h3, pow_add]; simp
  have zero : ∀ a j, half a j = 0 → ∀ i < 4, stGap X.sys W (8 * j + (4 * a + i)) = 0 := fun a j h0 i hi => by
    have := Fintype.linearIndependent_iff.1 hY (fun i => X.stmt.getD (8 * j + (4 * a + i)) 0 +
      W (X.ly.phys (X.ly.top - 2 ^ X.ly.sl + (8 * j + (4 * a + i))))) (by
        rw [← h0, Fin.sum_univ_eq_sum_range fun i => (X.stmt.getD (8 * j + (4 * a + i)) 0 +
          W (X.ly.phys (X.ly.top - 2 ^ X.ly.sl + (8 * j + (4 * a + i))))) • X.Y ^ i]
        exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_add, mul_comm]; rfl) ⟨i, hi⟩
    have e := congrArg (algebraMap K E) this
    rwa [map_add, map_zero] at e
  have hne : expand E 4 A + Polynomial.X * expand E 4 B ≠ 0 := fun h0 => by
    have a0 : A = 0 := Polynomial.ext fun n => by
      have := congrArg (coeff · (4 * n)) h0
      rcases n with _ | n
      · simpa [coeff_expand] using this
      · simp only [coeff_add, show 4 * (n + 1) = 4 * n + 3 + 1 by ring, coeff_X_mul, coeff_expand (show 0 < 4 by norm_num),
          coeff_zero] at this
        rw [if_pos (by omega), if_neg (by omega), add_zero, show (4 * n + 3 + 1) / 4 = n + 1 by omega] at this
        exact this
    have b0 : B = 0 := by
      rw [a0, map_zero, zero_add, mul_eq_zero] at h0
      exact (expand_eq_zero (by norm_num)).1 (h0.resolve_left X_ne_zero)
    obtain ⟨i, hi, hg⟩ := h
    have hj : i / 8 < 2 ^ (X.ly.sl - 3) := by omega
    by_cases h4 : i % 8 < 4
    · exact hg (by simpa [Nat.div_add_mod] using zero 0 _ (zA a0 _ hj) _ h4)
    · have := zero 1 _ (zB b0 _ hj) (i % 8 - 4) (by omega)
      rw [show 8 * (i / 8) + (4 * 1 + (i % 8 - 4)) = i by omega] at this
      exact hg this
  have dA : A.natDegree ≤ 2 ^ (X.ly.sl - 3) := natDegree_le_iff_degree_le.2 hA.le
  have dB : B.natDegree ≤ 2 ^ (X.ly.sl - 3) := natDegree_le_iff_degree_le.2 hB.le
  have hpos : 0 < 2 ^ (X.ly.sl - 3) := by positivity
  refine le_trans (chance_mono fun t ht => ?_) (Front.chance_roots _ hne (d := 2 ^ X.ly.sl)
    ((natDegree_add_le _ _).trans (max_le (by rw [natDegree_expand]; omega)
      (natDegree_mul_le.trans (by rw [natDegree_expand, natDegree_X]; omega)))))
  have ht' : stPoly X W t = 0 := ht
  show eval t _ = 0
  have pw : (fun k => (t ^ 4) ^ 2 ^ k) = drop 2 (powers t) := funext fun k => by
    simp only [drop, powers, ← pow_mul, pow_add]; norm_num
  rw [eval_add, eval_mul, eval_X, expand_eval, expand_eval, eA, eB, pw, ← ht', stPoly, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [half, low, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- The value of a table under a claim's weight differs from the claim. -/
def Off (W : ℕ → K) (c : Linear E) : Prop := X.sys.valueOf W c.2 ≠ c.1

theorem rest_doomed (hS : Lay X.sys) (h3 : 3 ≤ X.ly.sl) (hY : LinearIndependent K fun i : Fin 4 => X.Y ^ (i : ℕ))
    (hκ : ((2 ^ X.ly.sl + 5 : ℕ) : ℚ) / Fintype.card E ≤ κ) (W : ℕ → K) (bits sample : Linear E) (τ : ℕ → E)
    (h : Off X W bits ∨ Off X W sample ∨ (∃ i < 2 ^ X.ly.sl, stGap X.sys W i ≠ 0) ∨ RowBad X.sys W τ 0 X.ly.m (0, τ)) :
    Doomed (ENNReal.ofReal κ) (fun c => ¬ Off X W c) (rest X bits sample τ) := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have tail : ∀ st : E × (ℕ → E), (Off X W bits ∨ Off X W sample ∨ (∃ i < 2 ^ X.ly.sl, stGap X.sys W i ≠ 0) ∨
      RowBad X.sys W τ 0 0 st) → ∀ v : E × E × E, wl τ st.2 * (v.1 * v.2.1 + v.2.2) = st.1 →
      chance {d : (Fin 2 → E) × E × (Fin 3 → E) | X.sys.valueOf W bits.2 + bits.1 +
        d.2.2 0 * (∑ j : Fin 4, eqv 2 (pt0 d.1) j * X.sys.gaps W st.2 v j) + d.2.2 1 * stPoly X W d.2.1 +
        d.2.2 2 * (X.sys.valueOf W sample.2 + sample.1) = 0} ≤ κ := by
    intro st h v hc
    have hG : (∃ j, X.sys.gaps W st.2 v j ≠ 0) → chance {r : Fin 2 → E |
        ∑ j : Fin 4, eqv 2 (pt0 r) j * X.sys.gaps W st.2 v j = 0} ≤ (2 : ℕ) / (Fintype.card E : ℚ) := fun ⟨j, hj⟩ =>
      chance_zero (f := fun p => ∑ j : Fin 4, eqv 2 p j * X.sys.gaps W st.2 v j)
        (AffOn.sum _ fun _ _ => (AffOn.eqv _ _).mul_const _) ⟨bitsOf j, by
          rw [sum_eq_single j (fun i _ hi => by
            rw [eqv_bits (n := 2) j.2 i.2, if_neg fun e => hi (Fin.ext e.symm), zero_mul]) (by simp),
            eqv_bits (n := 2) j.2 j.2, if_pos rfl, one_mul]
          exact hj⟩
    refine le_trans (chance_pair {r | (∃ j, X.sys.gaps W st.2 v j ≠ 0) ∧
      ∑ j : Fin 4, eqv 2 (pt0 r) j * X.sys.gaps W st.2 v j = 0} (fun r (x : E × (Fin 3 → E)) =>
        X.sys.valueOf W bits.2 + bits.1 + x.2 0 * (∑ j : Fin 4, eqv 2 (pt0 r) j * X.sys.gaps W st.2 v j) +
          x.2 1 * stPoly X W x.1 + x.2 2 * (X.sys.valueOf W sample.2 + sample.1) = 0)
      (a := (2 : ℕ) / (Fintype.card E : ℚ)) (ε := ((2 ^ X.ly.sl : ℕ) : ℚ) / Fintype.card E + (3 : ℕ) / Fintype.card E)
      ?_ (by positivity) fun r hr => chance_pair {t | (∃ i < 2 ^ X.ly.sl, stGap X.sys W i ≠ 0) ∧ stPoly X W t = 0}
        (fun t (m : Fin 3 → E) => X.sys.valueOf W bits.2 + bits.1 +
          m 0 * (∑ j : Fin 4, eqv 2 (pt0 r) j * X.sys.gaps W st.2 v j) + m 1 * stPoly X W t +
          m 2 * (X.sys.valueOf W sample.2 + sample.1) = 0) ?_ (by positivity) fun t ht => ?_)
      (le_trans (le_of_eq (by push_cast; ring)) hκ)
    · by_cases hg : ∃ j, X.sys.gaps W st.2 v j ≠ 0
      · exact le_trans (chance_mono fun _ h => h.2) (hG hg)
      · exact le_trans (chance_mono (B := ∅) fun _ h => hg h.1) (by rw [chance_empty]; positivity)
    · by_cases hg : ∃ i < 2 ^ X.ly.sl, stGap X.sys W i ≠ 0
      · exact le_trans (chance_mono fun _ h => h.2) (chance_stPoly X hY h3 hg)
      · exact le_trans (chance_mono (B := ∅) fun _ h => hg h.1) (by rw [chance_empty]; positivity)
    · generalize hg0 : X.sys.valueOf W bits.2 + bits.1 = a
      generalize hg1 : ∑ j : Fin 4, eqv 2 (pt0 r) j * X.sys.gaps W st.2 v j = b at hr
      generalize hg2 : stPoly X W t = c
      generalize hg3 : X.sys.valueOf W sample.2 + sample.1 = e
      have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0 := by
        rcases h with h | h | h | h
        · exact .inl fun e => h (CharTwo.add_eq_zero.1 (hg0.trans e))
        · exact .inr (.inr (.inr fun e => h (CharTwo.add_eq_zero.1 (hg3.trans e))))
        · exact .inr (.inr (.inl fun e => ht ⟨h, hg2.trans e⟩))
        · refine .inr (.inl fun e => hr ⟨?_, hg1.trans e⟩)
          by_contra hg
          push Not at hg
          have h0 : v.1 = X.sys.ext W 0 st.2 := CharTwo.add_eq_zero.1 (hg 0)
          have h1 : v.2.1 = X.sys.ext W 1 st.2 := CharTwo.add_eq_zero.1 (hg 1)
          have h2 : v.2.2 = X.sys.ext W 2 st.2 := CharTwo.add_eq_zero.1 (hg 2)
          have h3 : X.sys.ext W 3 st.2 = 0 := by simpa [Sys.gaps] using hg 3
          rcases h with h | ⟨u, -, h⟩
          · exact h (by rw [rowSum_zero, ← h0, ← h1, ← h2, lam_eq, hc])
          · exact h (by rw [mixPt_zero, h3])
      have aff : AffOn (Set.Iio 3) fun p : ℕ → E => a + p 0 * b + p 1 * c + p 2 * e :=
        (((AffOn.const _ a).add (((AffOn.coord 0).mul_const b).mono (by simp))).add
          (((AffOn.coord 1).mul_const c).mono (by simp))).add (((AffOn.coord 2).mul_const e).mono (by simp))
      refine le_trans (chance_mono fun m hm => ?_) (chance_zero aff ?_)
      · simpa [pt0] using hm
      · by_cases ha : a = 0
        · rcases hne.resolve_left (not_not.2 ha) with h | h | h
          · exact ⟨Pi.single 0 1, by simpa [ha] using h⟩
          · exact ⟨Pi.single 1 1, by simpa [ha] using h⟩
          · exact ⟨Pi.single 2 1, by simpa [ha] using h⟩
        · exact ⟨0, by simpa using ha⟩
  have first : Doomed (ENNReal.ofReal κ) (fun st => ¬ (Off X W bits ∨ Off X W sample ∨
      (∃ i < 2 ^ X.ly.sl, stGap X.sys W i ≠ 0) ∨ RowBad X.sys W τ 0 0 st)) (rows τ X.ly.m (0, τ)) := by
    rcases h with h | h | h | h
    · exact (doomed_of_false _ _).mono le_rfl fun _ hn => hn (.inl h)
    · exact (doomed_of_false _ _).mono le_rfl fun _ hn => hn (.inr (.inl h))
    · exact (doomed_of_false _ _).mono le_rfl fun _ hn => hn (.inr (.inr (.inl h)))
    · refine (rows_doomed X (le_trans ?_ hκ) W τ _ _ h).mono le_rfl fun _ hn hb => hn (.inr (.inr (.inr hb)))
      gcongr
      exact_mod_cast le_add_left (by norm_num)
  refine Doomed.bind (fun st hst => ?_) first
  intro v
  refine doomed_check.2 fun hc => doomed_draw_of _ (tail st (not_not.1 hst) v hc) fun d hd => ?_
  refine doomed_ret.2 (not_not.2 fun e => hd ?_)
  have r := row_gap X.sys hS W st.2 (pt0 d.1) 0 v
  simp only [lam_eq, show X.sys.ly = X.ly from rfl] at r
  show _ = (0 : E)
  rw [← r, ← st_gap' X hS h3]
  simp only [Sys.valueOf, add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at e ⊢
  linear_combination e + (bits.1 + d.2.2 0 * X.sys.rowClaim (pt0 d.1) 0 v + d.2.2 1 * stClaim X d.2.1 +
    d.2.2 2 * sample.1) * two

/-- The weight that the rest hands on is multilinear. -/
theorem rest_aff (hS : Lay X.sys) (h3 : 3 ≤ X.ly.sl) {bits sample : Linear E} (hb : AffOn (Set.Iio X.ly.mu) bits.2)
    (hs : AffOn (Set.Iio X.ly.mu) sample.2) (τ : ℕ → E) :
    Always (fun c : Linear E => AffOn (Set.Iio X.ly.mu) c.2) (rest X bits sample τ) :=
  always_bind _ fun _ _ => always_check fun _ =>
    ((hb.add (((aff_tabLam X.sys hS _ _ _).logical hS.2.2.2.2.2.1).const_mul _)).add
      (((aff_stWeight' X hS h3 _).logical hS.2.2.2.2.2.1).const_mul _)).add (hs.const_mul _)

end Aggregate.More
