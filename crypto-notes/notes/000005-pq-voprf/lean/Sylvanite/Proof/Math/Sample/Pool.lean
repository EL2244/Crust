import Sylvanite.Spec.Lemmas.Math.Sample.Pool
import Sylvanite.Proof.Math.Sample.Defs
import Sylvanite.Spec.Lemmas.Math.Sample.Small
/-!
From coin words to independent base samples: the only loss is the chance that the pool runs out.
-/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample PMF

variable {α β : Type}

theorem uniform_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    uniformOfFintype (α × β) =
      (uniformOfFintype α).bind fun a => (uniformOfFintype β).map (a, ·) := by
  ext x
  rw [bind_map_prod_apply]
  simp [uniformOfFintype_apply, ENNReal.mul_inv]

/-- A uniform natural number below `n`. -/
noncomputable def natLaw (n : ℕ) [NeZero n] : PMF ℕ := (uniformOfFintype (Fin n)).map (·.val)

theorem natLaw_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) : natLaw a = natLaw b := by
  subst h; rfl

theorem lt_of_mem_natLaw {n x : ℕ} [NeZero n] (h : x ∈ (natLaw n).support) : x < n := by
  obtain ⟨i, -, rfl⟩ := (mem_support_map_iff _ _ _).1 h
  exact i.isLt

theorem natLaw_mul (a b : ℕ) [NeZero a] [NeZero b] :
    natLaw (a * b) = (natLaw a).bind fun x => (natLaw b).map fun y => y + b * x := by
  rw [natLaw, ← uniform_map_equiv (finProdFinEquiv (m := a) (n := b)), uniform_prod]
  simp [natLaw, map_bind, bind_map, map_comp, Function.comp_def]

theorem natLaw_map_div (a b : ℕ) [NeZero a] [NeZero b] :
    (natLaw (a * b)).map (· / b) = natLaw a := by
  rw [natLaw_mul, map_bind]
  conv_rhs => rw [← PMF.bind_pure (natLaw a)]
  congr 1; funext x
  rw [map_comp, map_congr_support _ (g := fun _ => x)]
  · exact map_const _ _
  · intro y hy
    have := lt_of_mem_natLaw hy
    simp [Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt this]

/-- Remainder and quotient of a uniform value are independent and uniform. -/
theorem natLaw_bind_mod_div (a b : ℕ) [NeZero a] [NeZero b] (f : ℕ → ℕ → PMF α) :
    ((natLaw (a * b)).bind fun w => f (w % b) (w / b)) =
      (natLaw b).bind fun y => (natLaw a).bind fun x => f y x := by
  rw [natLaw_mul, bind_bind, bind_comm]
  congr 1; funext x
  rw [bind_map]
  refine bind_congr_support _ fun y hy => ?_
  have := lt_of_mem_natLaw hy
  simp [Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem Pr_natLaw_ge (n t : ℕ) [NeZero n] : Pr (natLaw n) (fun x => t ≤ x) = (n - t : ℕ) / n := by
  classical
  rw [natLaw, Pr_map, Pr, toOuterMeasure_uniformOfFintype_apply, Fintype.card_fin]
  congr 2
  rw [← Nat.card_Ico, ← Fintype.card_coe]
  refine Fintype.card_congr ⟨fun x => ⟨x.1.1, Finset.mem_Ico.2 ⟨x.2, x.1.2⟩⟩,
    fun y => ⟨⟨y.1, (Finset.mem_Ico.1 y.2).2⟩, (Finset.mem_Ico.1 y.2).1⟩, fun _ => rfl, fun _ => rfl⟩

/-- The value of a uniform bit vector is uniform. -/
theorem uniform_map_toNat (n : ℕ) :
    (uniformOfFintype (BitVec n)).map BitVec.toNat = natLaw (2 ^ n) := by
  rw [natLaw, ← uniform_map_equiv (BitVec.equivFin (m := n)).toEquiv, map_comp]; rfl

theorem uniform_bind_toNat (n : ℕ) (f : ℕ → PMF α) :
    ((uniformOfFintype (BitVec n)).bind fun w => f w.toNat) = (natLaw (2 ^ n)).bind f := by
  rw [← uniform_map_toNat, bind_map]; rfl

theorem halfLaw_eq : halfLaw = natLaw (2 ^ 32) := rfl

theorem poolLaw_eq : poolLaw = (natLaw (2 ^ 127)).map slowMag := by
  rw [natLaw, map_comp]; rfl

theorem words_add (a b : ℕ) :
    words (a + b) = (words a).bind fun x => (words b).map (x ++ ·) := by
  simp only [words_eq, iid_add]

theorem length_of_mem_words {n : ℕ} {c : List (BitVec 64)} (h : c ∈ (words n).support) :
    c.length = n := length_of_mem_iid (words_eq n ▸ h)

/-- The first `a` words and the rest are independent and uniform. -/
theorem words_bind_take_drop (a b : ℕ) (f : List (BitVec 64) → List (BitVec 64) → PMF α) :
    ((words (a + b)).bind fun c => f (c.take a) (c.drop a)) =
      (words a).bind fun x => (words b).bind fun y => f x y := by
  rw [words_add, bind_bind]
  refine bind_congr_support _ fun x hx => ?_
  rw [bind_map, ← length_of_mem_words hx]
  simp [Function.comp_def]

theorem words_map_take_drop (a b : ℕ) (f : List (BitVec 64) → List (BitVec 64) → α) :
    ((words (a + b)).map fun c => f (c.take a) (c.drop a)) =
      (words a).bind fun x => (words b).map (f x) :=
  words_bind_take_drop a b fun x y => PMF.pure (f x y)

theorem words_map_take (a b : ℕ) : (words (a + b)).map (List.take a) = words a := by
  refine (words_map_take_drop a b fun x _ => x).trans ?_
  conv_rhs => rw [← PMF.bind_pure (words a)]
  congr 1; funext x; exact map_const _ _

theorem words_map_take_of_le {a W : ℕ} (h : a ≤ W) : (words W).map (List.take a) = words a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  exact words_map_take a b

theorem words_map_halves (k : ℕ) : (words k).map halves = iid halfLaw (2 * k) := by
  induction k with
  | zero => simp [pure_map, halves]
  | succ k ih =>
    rw [words_succ, show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, iid_succ, iid_succ, ← ih, map_bind]
    simp only [map_comp, Function.comp_def, halves, map_bind]
    rw [uniform_bind_toNat 64 fun w =>
        (words k).map fun r => w % 2 ^ 32 :: w / 2 ^ 32 :: halves r,
      natLaw_congr (show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num),
      natLaw_bind_mod_div _ _ fun y x => (words k).map fun r => y :: x :: halves r, halfLaw_eq]

theorem words_map_pool (m : ℕ) : (words (2 * m)).map pool = iid poolLaw m := by
  induction m with
  | zero => simp [pure_map, pool]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from rfl, words_succ, words_succ, iid_succ, ← ih]
    simp only [map_comp, Function.comp_def, pool, map_bind]
    rw [poolLaw_eq, ← natLaw_map_div (2 ^ 127) 2,
      natLaw_congr (show 2 ^ 127 * 2 = 2 ^ 64 * 2 ^ 64 by norm_num), natLaw_mul, bind_comm,
      ← uniform_map_toNat]
    simp only [bind_map, map_bind, bind_bind, map_comp, Function.comp_def]
    refine bind_congr_support _ fun hi _ => bind_congr_support _ fun lo _ => ?_
    rw [Nat.add_comm lo.toNat, Nat.mul_comm _ hi.toNat]

theorem le_of_fastMag_eq {u : ℕ} (h : fastMag u = 96) : 2 ^ 31 - 549 ≤ u := by
  have hl : fastTable.length = 96 := by decide
  have := List.countP_eq_length.1 (h.trans hl.symm) (2 ^ 31 - 549) (by decide)
  simpa using this

theorem hit_prob_le : Pr halfLaw (fun x => fastMag (x / 2) = 96) ≤ 549 / 2 ^ 31 := by
  have h : Pr halfLaw (fun x => fastMag (x / 2) = 96) =
      Pr (natLaw (2 ^ 31)) fun u => fastMag u = 96 := by
    rw [← natLaw_map_div (2 ^ 31) 2, Pr_map, halfLaw_eq,
      natLaw_congr (show 2 ^ 32 = 2 ^ 31 * 2 by norm_num)]
  rw [h]
  refine (Pr_mono _ fun u _ => le_of_fastMag_eq).trans ?_
  rw [Pr_natLaw_ge]; norm_num

/-- `n` base samples that share a pool of `m` magnitudes. -/
noncomputable def pooled (n m : ℕ) : PMF (List ℤ) :=
  (iid halfLaw n).bind fun xs => (iid poolLaw m).map (baseRun xs)

theorem pooled_close (n m : ℕ) :
    Close (n.choose (m + 1) * (549 / 2 ^ 31) ^ (m + 1)) (pooled n m) (iid base1 n) := by
  induction n generalizing m with
  | zero =>
    refine Close.of_eq ?_
    rw [pooled, iid_zero, iid_zero, pure_bind]; exact map_const _ _
  | succ n ih =>
    set p : ℝ≥0∞ := 549 / 2 ^ 31
    rw [pooled, iid_succ, iid_succ, base1, bind_bind, bind_bind]
    refine (Close.bind_left_ex halfLaw (fun x => n.choose (m + 1) * p ^ (m + 1) +
      if fastMag (x / 2) = 96 then n.choose m * p ^ m else 0) fun x _ => ?_).mono ?_
    · rw [bind_map, bind_map]
      simp only [Function.comp_def]
      by_cases hx : fastMag (x / 2) = 96
      · simp only [hx, if_true]
        refine Close.mono ?_ le_add_self
        cases m with
        | zero => simpa using Close.one _ _
        | succ m =>
          have h : ((iid halfLaw n).bind fun xs => (iid poolLaw (m + 1)).map (baseRun (x :: xs))) =
              poolLaw.bind fun r => (pooled n m).map (signed x r :: ·) := by
            simp only [iid_succ, map_bind, map_comp, Function.comp_def, baseRun, hx, if_true,
              List.headD_cons, List.tail_cons, pooled]
            rw [bind_comm]
          rw [h]
          exact Close.bind_left fun r _ => (ih m).map _
      · simp only [hx, if_false, add_zero, bind_const]
        have h : ((iid halfLaw n).bind fun xs => (iid poolLaw m).map (baseRun (x :: xs))) =
            (pooled n m).map (signed x (fastMag (x / 2)) :: ·) := by
          simp only [pooled, map_bind, map_comp, Function.comp_def]
          congr 1; funext xs; congr 1; funext q; simp [baseRun, hx]
        rw [h]
        exact (ih m).map _
    · have h : ∑' x, halfLaw x * (if fastMag (x / 2) = 96 then n.choose m * p ^ m else 0) =
          Pr halfLaw (fun x => fastMag (x / 2) = 96) * (n.choose m * p ^ m) := by
        rw [Pr_eq_tsum, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun x => by split_ifs <;> simp
      simp only [Ex, mul_add, ENNReal.tsum_add]
      rw [h, ENNReal.tsum_mul_right, tsum_coe, one_mul, Nat.choose_succ_succ', Nat.cast_add]
      calc _ ≤ n.choose (m + 1) * p ^ (m + 1) + p * (n.choose m * p ^ m) := by
            gcongr; exact hit_prob_le
        _ = _ := by ring

theorem words_map_base (k : ℕ) : (words (32 + k)).map base = pooled (2 * k) 16 := by
  rw [pooled, ← words_map_halves, ← words_map_pool, bind_map]
  refine (words_map_take_drop 32 k fun x y => baseRun (halves y) (pool x)).trans ?_
  rw [bind_map_comm]
  simp only [map_comp, Function.comp_def]

theorem base_close (k : ℕ) :
    Close (overflow (2 * k)) ((words (32 + k)).map base) (iid base1 (2 * k)) := by
  rw [words_map_base]; exact pooled_close (2 * k) 16

/-- The base sampler on uniform words is independent `base1` samples, unless the pool runs out. -/
theorem base_dom (k : ℕ) :
    Dom 1 (overflow (2 * k)) ((words (32 + k)).map base) (iid base1 (2 * k)) :=
  Dom.of_close (base_close k)

theorem overflow_mono {m n : ℕ} (h : m ≤ n) : overflow m ≤ overflow n := by
  unfold overflow
  gcongr

theorem overflow_le_of {m n e : ℕ} (h : m ≤ n)
    (hn : n.descFactorial 17 * 549 ^ 17 * 2 ^ e ≤ Nat.factorial 17 * 2 ^ (31 * 17)) :
    overflow m ≤ 1 / 2 ^ e := by
  refine (overflow_mono h).trans ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, mul_assoc] at hn
  have h1 := Nat.le_of_mul_le_mul_left hn (Nat.factorial_pos 17)
  have h2 : (n.choose 17 : ℝ≥0∞) * (549 ^ 17 * 2 ^ e) ≤ (2 ^ 31) ^ 17 := by
    rw [← pow_mul]; exact_mod_cast h1
  rw [overflow, ENNReal.le_div_iff_mul_le (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_pow,
    ← ENNReal.inv_pow]
  calc _ = ((2 ^ 31) ^ 17 : ℝ≥0∞)⁻¹ * (n.choose 17 * (549 ^ 17 * 2 ^ e)) := by ring
    _ ≤ ((2 ^ 31) ^ 17 : ℝ≥0∞)⁻¹ * (2 ^ 31) ^ 17 := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)

theorem overflow_le {m : ℕ} (h : m ≤ 2 ^ 17 + 1) : overflow m ≤ 1 / 2 ^ 131 :=
  overflow_le_of h (by decide +kernel)

theorem overflow_le_small {m : ℕ} (h : m ≤ 4096) : overflow m ≤ 1 / 2 ^ 216 :=
  overflow_le_of h (by decide +kernel)

end Sylvanite.Sample
