import LowerBounds.Exact.Proof.Game
import Common.Tools.Norm
import Common.Ladder.Proof.Ring
/-! # The game, assembled: a hybrid over the forger's messages for each key, then a mean over keys -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

variable (H : Bytes → Out) (e : Rho → Mat) {α β : Type}

/-- The host of the reduction's answers below the stock signer, as one host on both states. -/
def composite (L : ℕ) (a : Rho × Mat) (s : Pair) :
    (x : Empty ⊕ Bytes) → Unit × List (Bytes × Option Sig) →
      Plain (Two (fun _ : Empty => Unit) (fun _ => Shown) x × Unit × List (Bytes × Option Sig)) :=
  fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (inStock (plainWorld H e) L (a, image a.2 s) x u.1).serve (stockOracle H e L a s) u.2

theorem composite_inr (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) (l : List (Bytes × Option Sig)) :
    composite H e L a s (.inr m) ((), l) = (fun r => (r.1, (), r.2)) <$> tunedLogged H L a (image a.2 s) s m l := by
  simp only [composite, inStock, Common.serve_map, tuned_served]
  rw [prog_map_eq, prog_map_eq, prog_map_eq, prog_bind_assoc]
  rfl

theorem boxed_inr (a : Rho × Mat) (s : Pair) (m : Bytes) (l : List (Bytes × Option Sig)) :
    (boxed (plainWorld H e) (a, s) (.inr m) l : Plain (Shown × List (Bytes × Option Sig))) =
      attempt (fixedHash H) a.2 s (muOf H a (image a.2 s) m) >>= fun r => pure (r, (m, r.2) :: l) := rfl

/-- For one key: the forger against the attempts, against the forger served by the reduction and the stock signer. -/
theorem key_le (L N : ℕ) (a : Rho × Mat) (s : Pair) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
    (p : Prog (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Shown) (Bytes × Sig)) (hp : p.Calls Sum.isRight N)
    (W1 W2 : (Bytes × Sig) × List (Bytes × Option Sig) → Plain Bool)
    (hW : ∀ x l1 l2, Rel l1 l2 → prob (W1 (x, l1)) ≤ prob (W2 (x, l2))) :
    prob (p.serve (boxed (plainWorld H e) (a, s)) [] >>= W1) ≤
      prob (p.serve (composite H e L a s) ((), []) >>= fun r => W2 (r.1, r.2.2)) +
        N * ENNReal.ofReal (fine a.2 / 2 + 1 / 2 ^ 299) := by
  have := serve_le Sum.isRight (boxed (plainWorld H e) (a, s)) (composite H e L a s) (fun l1 u => Rel l1 u.2)
    (ENNReal.ofReal (fine a.2 / 2 + 1 / 2 ^ 299)) ?_ p N hp [] ((), []) rel_nil W1 (fun r => W2 (r.1, r.2.2)) 0
    (fun x t1 t2 ht => (hW x t1 t2.2 ht).trans le_self_add)
  · simpa using this
  intro x s1 s2 hs D1 D2 c hD
  cases x with
  | inl y => exact y.elim
  | inr m =>
    obtain ⟨u, l2⟩ := s2
    rw [boxed_inr, prog_bind_assoc, composite_inr, prog_bind_map]
    simp only [prog_pure_bind, Sum.isRight_inr, if_true]
    exact message_le H L a s m k1 k2 hs (fun r => D1 r) (fun r => D2 (r.1, (), r.2)) c
      (fun r t1 t2 ht => hD r t1 ((), t2) ht)

theorem prob_bind_le_weighted {p : Plain β} {F1 F2 : β → Plain Bool} (c : β → ℝ≥0∞)
    (h : ∀ b ∈ (law p).support, prob (F1 b) ≤ prob (F2 b) + c b) :
    prob (p >>= F1) ≤ prob (p >>= F2) + ∑' b, law p b * c b := by
  rw [prob_bind, prob_bind, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b ∈ (law p).support
  · rw [← mul_add]; exact mul_le_mul_right (h b hb) _
  · rw [(PMF.apply_eq_zero_iff _ _).2 hb]; simp

theorem prob_decide_bind (p : Plain α) (f : α → Plain Prop) :
    (fun P : Prop => decide P) <$> (p >>= f) = p >>= fun a => (fun P : Prop => decide P) <$> f a := by
  simp only [prog_map_eq, prog_bind_assoc]

theorem Pr_plain (p : (plainWorld H e).Prog Prop) :
    (plainWorld H e).Pr p = (prob ((fun P : Prop => decide P) <$> p)).toReal := by
  show (law p True).toReal = (law ((fun P : Prop => decide P) <$> p) true).toReal
  rw [law_map, PMF.map_apply, tsum_eq_single True ?_]
  · simp
  · intro P hP
    rw [if_neg]
    intro h
    exact hP (eq_true (of_decide_eq_true h.symm))

theorem keygen_bind (full : Bool) (L : ℕ)
    (K : (stock (plainWorld H e) full L).PK × (stock (plainWorld H e) full L).SK → Plain Bool) :
    ((stock (plainWorld H e) full L).keygen >>= K : Plain Bool) =
      sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
        K (((rho, e rho), shown full (image (e rho) s)), (rho, e rho), s) := by
  rfl

theorem toStock_served (full : Bool) (L : ℕ) (B : Forger (plainWorld H e) full) (a : Rho × Mat) (s : Pair) :
    ((toStock (plainWorld H e) L B (a, image a.2 s)).serve (stockOracle H e L a s) [] : Plain _) =
      (fun r => (r.1, r.2.2)) <$> (B (a, shown full (image a.2 s))).serve (composite H e L a s) ((), []) := by
  show ((Prod.fst <$> (B (a, shown full (image a.2 s))).serve (inStock (plainWorld H e) L (a, image a.2 s)) ()).serve
    (stockOracle H e L a s) [] : Plain _) = _
  rw [Common.serve_map, Common.serve_serve_pair]
  simp only [prog_map_eq, prog_bind_assoc, prog_pure_bind]
  rfl

theorem toStock_served' (full : Bool) (L : ℕ) (B : Forger (plainWorld H e) full) (a : Rho × Mat) (s : Pair) :
    ((toStock (plainWorld H e) L B (a, shown true (image a.2 s))).serve ((stock (plainWorld H e) true (L + 1)).oracle (a, s))
      [] : Plain _) =
      (fun r => (r.1, r.2.2)) <$> (B (a, shown full (image a.2 s))).serve (composite H e L a s) ((), []) :=
  toStock_served H e full L B a s

/-- The loss of one key, with the trivial bound 1 on a chance. -/
theorem loss_one {x r : ℝ≥0∞} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : x ≤ r + ENNReal.ofReal (u + v)) (h2 : x ≤ 1) :
    x ≤ r + ENNReal.ofReal (min 1 u + v) := by
  rcases le_total u 1 with h | h
  · rwa [min_eq_right h]
  · rw [min_eq_left h]
    exact h2.trans ((ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right hv)).trans le_add_self)

theorem loss_le {x r c a : ℝ≥0∞} (h1 : x ≤ r + a + c) (h2 : x ≤ 1) : x ≤ r + (min 1 a + c) := by
  rcases le_total a 1 with h | h
  · rw [min_eq_right h, ← add_assoc]; exact h1
  · rw [min_eq_left h]; exact h2.trans (le_self_add.trans le_add_self)

/-- The bound for every condition on the log that the relation carries over. -/
theorem main_le (full : Bool) (N L : ℕ) (B : Forger (plainWorld H e) full) (hB : Gives _ B N)
    (cond : List (Bytes × Option Sig) → Bytes → Sig → Prop)
    (hc : ∀ l1 l2 m sg, Rel l1 l2 → cond l1 m sg → cond l2 m sg) :
    (plainWorld H e).Pr (do
      let k ← (stock (plainWorld H e) full 0).keygen
      let ((m, sg), log) ← (B k.1).serve (boxed (plainWorld H e) k.2) []
      pure ((← (stock (plainWorld H e) full 0).verify k.1 m sg) ∧ cond log m sg)) ≤
    (plainWorld H e).Pr (do
      let k ← (stock (plainWorld H e) true (L + 1)).keygen
      let ((m, sg), log) ← (toStock (plainWorld H e) L B k.1).serve ((stock (plainWorld H e) true (L + 1)).oracle k.2) []
      pure ((← (stock (plainWorld H e) true (L + 1)).verify k.1 m sg) ∧ cond log m sg)) +
    ((𝔼 rho, min 1 (N * fine (e rho) / 2)) + N / 2 ^ 299) := by
  rw [Pr_plain, Pr_plain, prob_decide_bind, prob_decide_bind, keygen_bind, keygen_bind]
  have hl : 0 ≤ (𝔼 rho, min 1 (N * fine (e rho) / 2)) + N / 2 ^ 299 :=
    add_nonneg (expect_nonneg fun rho _ => le_min zero_le_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Common.Regularity.Main.meanFine.1 (e rho))) zero_le_two))
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  refine toReal_le_add (prob_ne_top _) hl ?_
  refine (prob_bind_le_weighted (fun rho => ENNReal.ofReal (min 1 (N * fine (e rho) / 2) + N / 2 ^ 299)) fun rho _ => ?_).trans
    (add_le_add le_rfl (le_of_eq ?_))
  · rw [law_sample] at *
    refine (prob_bind_le_weighted (fun _ => ENNReal.ofReal (min 1 (N * fine (e rho) / 2) + N / 2 ^ 299))
      fun s hs => ?_).trans (le_of_eq (by rw [ENNReal.tsum_mul_right, law_sample, PMF.tsum_coe, one_mul]))
    rw [law_sample] at hs
    obtain ⟨k1, k2⟩ := Stock.key_short hs
    rw [prob_decide_bind, prob_decide_bind, toStock_served' H e full L B (rho, e rho) s]
    erw [prog_bind_map]
    refine loss_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Common.Regularity.Main.meanFine.1 (e rho))) zero_le_two)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) ?_ (prob_le_one _)
    refine (key_le H e L N (rho, e rho) s k1 k2 _ (hB _) _ (fun x => (fun P : Prop => decide P) <$>
      ((stock (plainWorld H e) true (L + 1)).verify ((rho, e rho), shown true (image (e rho) s)) x.1.1 x.1.2 >>= fun v =>
        pure (v ∧ cond x.2 x.1.1 x.1.2))) ?_).trans (le_of_eq ?_)
    · rintro ⟨m, sg⟩ l1 l2 hr
      show prob ((fun P : Prop => decide P) <$> (accepts (fixedHash H) 55 (PK.of (rho, e rho) (shown full (image (e rho) s))) m sg
          >>= fun v => pure (v ∧ cond l1 m sg))) ≤
        prob ((fun P : Prop => decide P) <$> (accepts (fixedHash H) 55 (PK.of (rho, e rho) (shown true (image (e rho) s))) m sg
          >>= fun v => pure (v ∧ cond l2 m sg)))
      rw [Common.Ladder.of_shown, Common.Ladder.of_shown, prob_decide_bind, prob_decide_bind]
      refine prob_bind_le fun v _ => ?_
      simp only [prog_map_eq, prog_pure_bind, prob_pure_bool]
      by_cases h1 : v ∧ cond l1 m sg
      · have h2 : v ∧ cond l2 m sg := ⟨h1.1, hc l1 l2 m sg hr h1.2⟩
        simp [h1, h2]
      · simp [h1]
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp only
      rw [mul_add, mul_div_assoc, mul_one_div]
  · have hg : ∀ rho, 0 ≤ min 1 ((N : ℝ) * fine (e rho) / 2) + N / 2 ^ 299 := fun rho =>
      add_nonneg (le_min zero_le_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Common.Regularity.Main.meanFine.1 (e rho))) zero_le_two)) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
    have hc : (0 : ℝ) < Fintype.card Rho := Nat.cast_pos.2 Fintype.card_pos
    rw [law_sample, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun rho _ => hg rho,
      show (Fintype.card Rho : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Fintype.card Rho : ℝ)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    congr 1
    rw [expect_eq_sum_div_card, card_univ, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp

end LowerBounds.Exact
