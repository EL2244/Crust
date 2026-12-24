import Refine.Freshet.Proof.Links.Link
/-! # The price of a break -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
variable [Lock] {Y : Setting} {Q σ α : Type} {R : Q → Type} (E : Env Q R) (B : User Y Q R Unit)
variable (j : ℕ) (i : Party Y)

omit [Lock] in
theorem cca_plain {K : Type} [Fintype K] [Nonempty K] (k : Kem Q R K) (D : k.EK × k.CT × K → Prog Q R Prop) :
    k.cca E (fun x => (D x).via fun z => call (R := Two R fun _ => Option K) (.inl z)) =
      E.Pr (k.keygen >>= fun y => k.encaps y.1 >>= fun c => sample (unif K) >>= fun _ => D (y.1, c.1, c.2)) -
        E.Pr (k.keygen >>= fun y => k.encaps y.1 >>= fun c => sample (unif K) >>= fun u => D (y.1, c.1, u)) := by
  simp only [Kem.cca, via_via, via_call, via_self, if_true, Bool.false_eq_true, if_false]
theorem absent_le (len : Refine.RangeKeys.Code.Lengths Y.O.toRange) : seen E B ideal (Linked' false j i) ≤ .ofReal (keyed Y.O E (toTags B false j i)) := by
  refine (link_le E B len).trans_eq ?_
  simp only [Bool.false_eq_true, false_and, ind_false, add_zero, boxed, boxAt, keyAt, if_false, Option.map_some, Option.elim_some, fix_ofFn, mean_const, keyed, toTags,
    Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
theorem present_le (len : Refine.RangeKeys.Code.Lengths Y.O.toRange) : seen E B ideal (Linked' true j i) ≤
    .ofReal (|(kem Y.O).cca E (toKem B j i)| + failure Y.O + keyed Y.O E (toTags B true j i)) := by
  let play (s : Dig) (c K : Key) := E.law ((linked B true j i (Y.O.kemKey (.ofFn s)) ((Y.O.encaps (Y.O.kemKey (.ofFn s)) (.ofFn c)).map (·.1))).wins Y.O K) True
  have game (f : Key → Key → Key) : ENNReal.ofReal (E.Pr ((kem Y.O).keygen >>= fun k => (kem Y.O).encaps k.1 >>= fun c => sample (unif Key) >>= fun u =>
      (linked B true j i k.1 c.1).wins Y.O (f c.2 u))) =
        mean (unif Dig) fun s => mean (unif Key) fun c => mean (unif Key) fun u => play s c (f (fix 32 ((Y.O.encaps (Y.O.kemKey (.ofFn s)) (.ofFn c)).elim [] (·.2))) u) := by
    simp only [kem, bind_map_left, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, play]
  have key : ENNReal.ofReal (keyed Y.O E (toTags B true j i)) = mean (unif Dig) fun s => mean (unif Key) fun c => mean (unif Key) fun u => play s c u := by
    simp only [keyed, toTags, if_true, kem, bind_map_left, Tagger.wins, serve_seq, serve_sample, _root_.map_bind, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, play]
    rw [mean_comm]
    exact congrArg (mean _) (funext fun s => mean_comm ..)
  have fail : ENNReal.ofReal (failure Y.O) = mean (unif Dig) fun s => mean (unif Key) fun c =>
      ind (∃ z ∈ Y.O.encaps (Y.O.kemKey (.ofFn s)) (.ofFn c), Y.O.decaps (.ofFn s) z.1 ≠ z.2) := by
    simp only [failure, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, Env.law_pure, mean_pure]
  refine (link_le E B len).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (by exact Env.pr_nonneg _ _)) (by exact Env.pr_nonneg _ _), ENNReal.ofReal_add (abs_nonneg _) (by exact Env.pr_nonneg _ _),
    add_right_comm, fail]
  simp only [mean_add, boxAt, keyAt, if_true, true_and]
  refine add_le_add ?_ le_rfl
  rw [add_comm]
  rw [show (kem Y.O).cca E (toKem B j i) = _ from cca_plain E (kem Y.O) fun x => (linked B true j i x.1 x.2.1).wins Y.O x.2.2]
  refine le_trans (le_of_eq ?_) ((gap _ _ (Env.pr_nonneg _ _)).trans (add_le_add ((game fun _ u => u).trans key.symm).le le_rfl))
  rw [game fun c _ => c]
  simp only [mean_const]
  rfl
theorem price_nonneg (D S u : ℕ) {γ : ℝ} (h : 0 ≤ γ) : 0 ≤ price B E D S u γ :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (abs_nonneg _) (Env.pr_nonneg _ _)) (Finset.sum_nonneg fun _ _ =>
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Env.pr_nonneg _ _)) (Env.pr_nonneg _ _)) (Env.pr_nonneg _ _))) (by positivity)) (by positivity)
omit [Lock] in
theorem priced : VaultPrice := by
  intro _ Y Q R E B D S u γ len hγ hD hS hu
  have g0 : 0 ≤ γ := (Env.pr_nonneg _ _).trans (hγ.1 [])
  have n1 (j i) : 0 ≤ |(kem Y.O).cca E (toKem B j i)| + failure Y.O + keyed Y.O E (toTags B true j i) :=
    add_nonneg (add_nonneg (abs_nonneg _) (Env.pr_nonneg _ _)) (Env.pr_nonneg _ _)
  have n2 (j i) : 0 ≤ keyed Y.O E (toTags B false j i) := Env.pr_nonneg _ _
  have n3 (j) : 0 ≤ (onceScheme Y.O).suf E (toSeal B j) := Env.pr_nonneg _ _
  have n4 (j) := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => add_nonneg (n1 j i) (n2 j i)
  have n5 (j) := add_nonneg (add_nonneg (abs_nonneg (prf E (fun d x => pure (expand Y d x)) (toDraw B j))) (n3 j)) (n4 j)
  have n6 := Finset.sum_nonneg fun j (_ : j ∈ Finset.range D) => n5 j
  rw [← ENNReal.ofReal_le_ofReal_iff (by unfold price; positivity), price, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add n6 (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun j _ => n5 j]
  refine (draws_le E B hD).trans ((add_le_add (union E B hD) le_rfl).trans ?_)
  rw [add_right_comm, ← Finset.sum_add_distrib, add_assoc]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (add_le_add ((twin_le E B hD hγ).trans_eq ?_) ((fore_le E B hS hu hγ).trans_eq ?_))
  · rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (n3 j)) (n4 j), ENNReal.ofReal_add (abs_nonneg _) (n3 j), ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (n1 j i) (n2 j i),
      add_comm, add_assoc]
    refine add_le_add le_rfl (add_le_add (seal_le E B j) (Finset.sum_le_sum fun i _ => ?_))
    rw [ENNReal.ofReal_add (n1 j i) (n2 j i)]
    exact add_le_add (present_le E B j i len) (absent_le E B j i len)
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, sq, mul_assoc]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_add g0 (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, mul_assoc, mul_assoc]

end Refine.Freshet.Whole.Links
