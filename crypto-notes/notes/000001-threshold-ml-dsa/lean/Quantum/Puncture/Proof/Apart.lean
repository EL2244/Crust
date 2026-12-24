import Quantum.Puncture.Proof.Weights
import Quantum.Proof.BaseFormTop
/-! # The weights for a set that is drawn apart, and for a set that no program names -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset
open Textbook (M M_op M_shift ind ind_le wsum_sum part_eq)
open scoped ENNReal
variable {Q G α β γ σ ε κ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) (h : (x : Q) → σ → Prog G RG (R x × σ))

theorem wswap {ι : Type} (a : κ → ℝ≥0∞) (b : ι → ℝ≥0∞) (F : κ → ι → ℝ≥0∞) :
    ∑' w, a w * ∑' y, b y * F w y = ∑' y, b y * ∑' w, a w * F w y := by
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm.trans (tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _)
theorem wsum_fin {ι : Type} [Fintype ι] (a : κ → ℝ≥0∞) (F : κ → ι → ℝ≥0∞) : ∑' w, a w * ∑ y, F w y = ∑ y, ∑' w, a w * F w y := by
  simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem M_cut_le (P : S.Basis → Prop) (ψ) : M (cut P ψ) ≤ M ψ :=
  ENNReal.ofReal_le_ofReal (by linarith [mass_cut_add P ψ, mass_nonneg (cut (¬ P ·) ψ)])
variable {ω : PMF κ} {mine : κ → σ → Q → Prop} {rest : σ → Q → Prop} {μ : ℝ≥0∞}
theorem layer_apart (hμ : ∀ s x, ∑' w, ω w * ind (mine · s x) w ≤ μ) (l) (f : S.X → Prog Q R S.V) (s ψ) :
    ∑' w, ω w * M (cut (Meets (mine w s) l f) ψ) ≤ l.card * μ * M ψ := by
  have all : M ψ = ∑ z, ENNReal.ofReal (‖ψ z‖ ^ 2) := ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
  simp only [M, mass_cut, ← part_eq, Textbook.part, wsum_fin]
  rw [← M, all, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  refine mul_le_mul_left ?_ _
  have one (g : Prog Q R S.V) : ∑' w, ω w * ind (fun w => Asks (mine w s) g) w ≤ μ := by
    cases g with
    | ask x k => refine le_trans (wsum_le fun w _ => ?_) (hμ s x); unfold ind; split_ifs with a b
                 · exact le_rfl
                 · obtain ⟨_, _, e, c⟩ := a; cases e; exact (b c).elim
                 · exact zero_le
                 · exact le_rfl
    | ret b => simp [ind, Asks]
    | draw p k => simp [ind, Asks]
  calc _ ≤ ∑' w, ω w * ∑ u ∈ l, ind (fun w => Asks (mine w s) (f (z.1 u))) w := wsum_le fun w _ => by
        unfold ind; split_ifs with a
        · obtain ⟨u, hu, a⟩ := a
          exact le_trans (by rw [if_pos a]) (Finset.single_le_sum (f := fun u => if Asks (mine w s) (f (z.1 u)) then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) hu)
        · exact zero_le
    _ = ∑ u ∈ l, ∑' w, ω w * ind (fun w => Asks (mine w s) (f (z.1 u))) w := by
        simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ l.card * μ := (Finset.sum_le_card_nsmul _ _ _ fun u _ => one _).trans_eq (nsmul_eq_mul _ _)
theorem apart (hμ : ∀ s x, ∑' w, ω w * ind (mine · s x) w ≤ μ) {c : Q → Bool} (hm : ∀ w s x, mine w s x → c x) (b : Bool)
    {T : Tree S Q R α} {ok q d n} (hc : T.Caps c ok q d n) (ψ s e) :
    ∑' w, ω w * weight E val h (mine w) rest b T ψ s e ≤ (cond b q n : ℕ) * μ * M ψ := by
  induction T generalizing q d n ψ s e with
  | ret a => simp [weight]
  | draw p k ih =>
    simp only [weight]; rw [wswap]
    exact (wsum_le fun y hy => ih y (hc y hy) ψ s e).trans_eq (psum_const _ _)
  | ask x k ih =>
    have tail : ∑' w, ω w * (if rest s x then 0 else ∑' r, lawWith E (h x s) e r * weight E val h (mine w) rest b (k r.1.1) ψ r.1.2 r.2) ≤
        (cond b q (n - (c x).toNat) : ℕ) * μ * M ψ := by
      split_ifs
      · simp
      · rw [wswap]; exact (wsum_le fun y _ => ih _ (hc.2 _) ψ _ _).trans_eq (psum_const _ _)
    have head : ∑' w, ω w * (if ¬ b ∧ mine w s x then M ψ else 0) ≤ (cond b 0 (c x).toNat : ℕ) * μ * M ψ := by
      cases b
      · by_cases cx : c x
        · simp only [cx, cond, Bool.toNat_true, Nat.cast_one, one_mul]
          refine le_trans (le_of_eq ?_) (mul_le_mul_left (hμ s x) _)
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun w => by unfold ind; by_cases a : mine w s x <;> simp [a]
        · simp [show ∀ w, ¬ mine w s x from fun w a => cx (hm w s x a)]
      · simp
    simp only [weight, wsum_add]
    refine (add_le_add head tail).trans (le_of_eq ?_)
    rw [← add_mul, ← add_mul, ← Nat.cast_add]
    cases b
    · simp only [cond, Nat.add_sub_cancel' hc.1]
    · simp only [cond, zero_add]
  | act m op k ih =>
    simp only [weight, wsum_fin]
    exact (Finset.sum_le_sum fun o _ => ih o (hc.2 o) _ s e).trans_eq (by rw [← Finset.mul_sum, M_op hc.1])
  | layer l f k ih =>
    have tail := (ih hc.2.2.2 (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) ψ)) s e).trans
      (mul_le_mul_right ((M_shift _ _ _).trans_le (M_cut_le _ ψ)) _)
    simp only [weight, wsum_add]
    cases b
    · simpa using tail
    · simp only [if_true]
      refine (add_le_add (layer_apart hμ l f s ψ) tail).trans (le_of_eq ?_)
      rw [← add_mul, ← add_mul, ← Nat.cast_add]
      simp only [cond, Nat.add_sub_cancel' hc.2.1]

/-! ## Naming programs -/
/-- The host and the environment as one host. -/
abbrev joined (x : Q) (u : σ × ε) : PMF (R x × σ × ε) := (lawWith E (h x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
abbrev valJ (u : σ × ε) (f : Prog Q R S.V) : S.V := val u.2 (Prod.fst <$> f.serve h u.1)
variable {m : σ → Q → Prop}
theorem weight_le_hits (T : Tree S Q R α) (ψ s e) :
    weight E val h m none' true T ψ s e ≤ Hiding.hits (joined E h) (valJ val h) (fun u f => Asks (m u.1) f) T ψ (s, e) ∧
    weight E val h m none' false T ψ s e ≤ Hiding.lost (joined E h) (valJ val h) (fun u x => m u.1 x) T ψ (s, e) := by
  induction T generalizing ψ s e with
  | ret a => exact ⟨le_rfl, le_rfl⟩
  | draw p k ih => exact ⟨wsum_le fun y _ => (ih y ψ s e).1, wsum_le fun y _ => (ih y ψ s e).2⟩
  | ask x k ih =>
    simp only [weight, Hiding.hits, Hiding.lost, tsum_map_mul', if_false, not_true, false_and, zero_add, Bool.false_eq_true,
      not_false_iff, true_and]
    exact ⟨wsum_le fun y _ => (ih _ ψ _ _).1, add_le_add le_rfl (wsum_le fun y _ => (ih _ ψ _ _).2)⟩
  | act n op k ih => exact ⟨Finset.sum_le_sum fun o _ => (ih o _ s e).1, Finset.sum_le_sum fun o _ => (ih o _ s e).2⟩
  | layer l f k ih =>
    simp only [weight, Hiding.hits, Hiding.lost, cut_true _ (not_meets_none l f s), if_true, Bool.false_eq_true, if_false, zero_add]
    refine ⟨add_le_add ?_ (ih _ s e).1, (ih _ s e).2⟩
    unfold Hiding.part
    rw [M, mass_cut, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (Hiding.part_exists_le l (fun x => Asks (m s) (f x)) ψ))
    exact Finset.sum_congr rfl fun z _ => by congr
/-- Names the point of a routine's first call. -/
def pick : Prog Q R β → Prog Q R (Option Q) | .ask x _ => .ret (some x) | _ => .ret none
/-- The programs that name the point of a slot or of a classical call. -/
def namer (c : Q → Bool) (b : Bool) (T : Tree S Q R α) (ψ : S.Basis → ℂ) (j : ℕ) : Prog Q R (Option Q) :=
  cond b (Hiding.atSlot pick T ψ j) (Hiding.atCall c some T ψ j)
def named (m : σ → Q → Prop) : Option Q × σ → ℝ≥0∞ := ind fun r => ∃ x ∈ r.1, m r.2 x
theorem weight_le_names {c : Q → Bool} (hm : ∀ s x, m s x → c x) {T : Tree S Q R α} {ok q d n} (hc : T.Caps c ok q d n)
    (hv : ∀ f s e, ok f → lawWith E (f.serve h s) e = .pure ((val e (Prod.fst <$> f.serve h s), s), e)) (b : Bool) {ψ}
    (hψ : mass ψ = 1) (s e) : weight E val h m none' b T ψ s e ≤
      ∑ j ∈ Finset.range (cond b q n), mean E ((namer c b T ψ j).serve h s) e fun r => named m r.1 := by
  have conv (p : Prog Q R (Option Q)) : mean (joined E h) p (s, e) (fun r => named m (r.1, r.2.1)) =
      mean E (p.serve h s) e fun r => named m r.1 := by
    unfold mean; rw [lawWith_serve, tsum_map_mul']
  have still (f : Prog Q R S.V) (u : σ × ε) (a : ok f) : lawWith (joined E h) f u = .pure (valJ val h u f, u) := by
    have := congrArg (PMF.map fun r : (S.V × σ) × ε => (r.1.1, r.1.2, r.2)) ((lawWith_serve h f u.1 u.2).symm.trans (hv f u.1 u.2 a))
    rwa [PMF.map_comp, PMF.pure_map, show ((fun r : (S.V × σ) × ε => (r.1.1, r.1.2, r.2)) ∘ fun r : S.V × σ × ε => ((r.1, r.2.1), r.2.2)) = id
      from rfl, PMF.map_id] at this
  have N := Hiding.names Q Q α (σ × ε) R S T c ok q d n (joined E h) (valJ val h) (fun r => named m (r.1, r.2.1)) ψ (s, e) hc still
  simp only [hψ, ENNReal.ofReal_one, mul_one] at N
  cases b
  · refine (weight_le_hits E val h T ψ s e).2.trans ((N.2 _ some fun u x a => ⟨hm _ _ a, ?_⟩).trans_eq ?_)
    · simp [named, ind, a]
    · exact Finset.sum_congr rfl fun j _ => conv _
  · refine (weight_le_hits E val h T ψ s e).1.trans ((N.1 _ 1 (fun _ => pick) fun u f _ a => ?_).trans_eq ?_)
    · obtain ⟨x, k, rfl, a⟩ := a
      simp [pick, named, ind, a]
    · exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_range_one]; exact conv _
end Quantum.Puncture
