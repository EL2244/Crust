import Quantum.Puncture.Proof.Top
/-! # The weight of queries that name one secret

tally sums, over the run punctured on rest, the squared amplitudes of queries, each as often as cnt says. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset
open Textbook (M ind)
open scoped ENNReal
variable {Q G α β σ ε κ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
def countAt (cnt : Q → ℕ) : Prog Q R β → ℕ | .ask x _ => cnt x | _ => 0
def load (cnt : Q → ℕ) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (ψ : S.Basis → ℂ) : ℝ≥0∞ :=
  ∑ z, .ofReal (‖ψ z‖ ^ 2) * (∑ u ∈ l, countAt cnt (f (z.1 u)) : ℕ)
def tally (cnt : σ → Q → ℕ) (rest : σ → Q → Prop) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * tally cnt rest (k y) ψ s e
  | .ask x k, ψ, s, e => cnt s x * M ψ +
      if rest s x then 0 else ∑' r, lawWith E (h x s) e r * tally cnt rest (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, tally cnt rest (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => load (cnt s) l f ψ +
      tally cnt rest k (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) ψ)) s e
variable {o c : Q → Bool} {T : Tree S Q R α} {q d n : ℕ}
theorem M_sum (ψ : S.Basis → ℂ) : M ψ = ∑ z, ENNReal.ofReal (‖ψ z‖ ^ 2) := ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
theorem load_apart {ω : PMF κ} {mine : κ → Q → Prop} {cnt : Q → ℕ} {μ : ℝ≥0∞} (hμ : ∀ x, ∑' w, ω w * ind (mine · x) w ≤ μ * cnt x)
    (l) (f : S.X → Prog Q R S.V) (ψ) : ∑' w, ω w * M (cut (Meets (mine w) l f) ψ) ≤ μ * load cnt l f ψ := by
  simp only [M, mass_cut, ← Textbook.part_eq, Textbook.part, wsum_fin]
  rw [load, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  rw [mul_right_comm]
  refine mul_le_mul_left ?_ _
  have one (g : Prog Q R S.V) : ∑' w, ω w * ind (fun w => Asks (mine w) g) w ≤ μ * countAt cnt g := by
    cases g with
    | ask x k => refine le_trans (wsum_le fun w _ => ?_) (hμ x); unfold ind; split_ifs with a b
                 · exact le_rfl
                 · obtain ⟨_, _, e, c⟩ := a; cases e; exact (b c).elim
                 · exact zero_le
                 · exact le_rfl
    | ret b => simp [ind, Asks]
    | draw p k => simp [ind, Asks]
  calc _ ≤ ∑' w, ω w * ∑ u ∈ l, ind (fun w => Asks (mine w) (f (z.1 u))) w := wsum_le fun w _ => by
        unfold ind; split_ifs with a
        · obtain ⟨u, hu, a⟩ := a
          exact le_trans (by rw [if_pos a]) (Finset.single_le_sum (f := fun u => if Asks (mine w) (f (z.1 u)) then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) hu)
        · exact zero_le
    _ = ∑ u ∈ l, ∑' w, ω w * ind (fun w => Asks (mine w) (f (z.1 u))) w := by
        simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := by rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => one _
theorem weight_apart {ω : PMF κ} {mine : κ → σ → Q → Prop} {rest cnt} {μ : ℝ≥0∞}
    (hμ : ∀ s x, ∑' w, ω w * ind (mine · s x) w ≤ μ * cnt s x) (T : Tree S Q R α) (ψ s e) :
    ∑' w, ω w * (Puncture.weight E val h (mine w) rest true T ψ s e + Puncture.weight E val h (mine w) rest false T ψ s e) ≤
      μ * tally E val h cnt rest T ψ s e := by
  induction T generalizing ψ s e with
  | ret a => simp [Puncture.weight]
  | draw p k ih =>
    simp only [Puncture.weight, tally, ← wsum_add]; rw [wswap, ← wsum_mul]
    exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    have head : ∑' w, ω w * (if mine w s x then M ψ else 0) ≤ μ * (cnt s x * M ψ) := by
      rw [← mul_assoc]
      refine le_trans (le_of_eq ?_) (mul_le_mul_left (hμ s x) _)
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun w => by unfold ind; by_cases a : mine w s x <;> simp [a]
    by_cases r : rest s x
    · simpa [Puncture.weight, tally, r] using head
    · simp only [Puncture.weight, tally, r, if_false, not_true, false_and, zero_add, Bool.false_eq_true, not_false_iff, true_and]
      simp only [add_left_comm _ (ite _ _ _), ← wsum_add]
      rw [wsum_add, mul_add, wswap, ← wsum_mul]
      exact add_le_add head (wsum_le fun y _ => ih _ ψ _ _)
  | act m op k ih =>
    simp only [Puncture.weight, tally, ← Finset.sum_add_distrib, wsum_fin]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => ih o _ s e
  | layer l f k ih =>
    simp only [Puncture.weight, tally, if_true, Bool.false_eq_true, if_false, zero_add, add_assoc]
    rw [wsum_add, mul_add]
    exact add_le_add (load_apart (hμ s) l f ψ) (ih _ s e)
/-- A set drawn apart from the run is found at four times its share of the tally. -/
theorem found_apart {ω : PMF κ} {mine : κ → σ → Q → Prop} {rest cnt} {μ : ℝ≥0∞}
    (hμ : ∀ s x, ∑' w, ω w * ind (mine · s x) w ≤ μ * cnt s x) (hc : T.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    ∑' w, ω w * fm E val (watch h fin (mine w) rest T s) anyFound ψ e ≤ 4 * μ * tally E val h cnt rest T ψ s e := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (weight_apart E val h hμ T ψ s e) 4)
  rw [← wsum_mul]
  refine wsum_le fun w _ => (find_le E val h fin one_pos hc ψ ψ s e).trans ?_
  have two : ENNReal.ofReal (1 + 1) = 2 := by norm_num
  simp only [sub_self, M, mass_zero, ENNReal.ofReal_zero, add_zero, div_one, two]
  rw [show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
  exact add_le_add le_rfl (mul_le_mul_right le_self_add _)
theorem load_sum {ι : Type} [Fintype ι] {cnt : ι → Q → ℕ} {b : ℕ} (hb : ∀ x, ∑ i, cnt i x ≤ b) (l) (f : S.X → Prog Q R S.V) (ψ) :
    ∑ i, load (cnt i) l f ψ ≤ b * l.card * M ψ := by
  simp only [load]
  rw [Finset.sum_comm, M_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.mul_sum, mul_comm, ← Nat.cast_sum, ← Nat.cast_mul, Finset.sum_comm]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  rw [mul_comm]
  refine Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_
  cases f (z.1 u) with
  | ask x k => exact hb x
  | ret a => simp [countAt]
  | draw p k => simp [countAt]
theorem meets_plain {P P' : Q → Prop} (hp : ∀ x, o x → (P x ↔ P' x)) {l} {f : S.X → Prog Q R S.V} (hf : ∀ x, Law.Plain o (f x) 1) (z) :
    Meets P l f z ↔ Meets P' l f z := by
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun x => exists_congr fun k => and_congr_right fun e => hp x ?_
  have := hf (z.1 u); rw [e] at this; exact this.1
/-- Tallies on runs that are punctured on one set hit, and stop at messages of their own. -/
theorem tally_sum {ι : Type} [Fintype ι] {cnt : ι → σ → Q → ℕ} {rest : ι → σ → Q → Prop} {hit : σ → Q → Prop} {b : ℕ}
    (hb : ∀ s x, ∑ i, cnt i s x ≤ b) (h0 : ∀ i s x, ¬ c x → cnt i s x = 0) (hr : ∀ i s x, o x → (rest i s x ↔ hit s x))
    (hc : T.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    ∑ i, tally E val h (cnt i) (rest i) T ψ s e ≤ b * (q + n) * M ψ := by
  induction T generalizing q d n ψ s e with
  | ret a => simp [tally]
  | draw p k ih =>
    simp only [tally, ← wsum_fin]
    exact (wsum_le fun y hy => ih y (hc y hy) ψ s e).trans_eq (psum_const _ _)
  | ask x k ih =>
    have head : ∑ i, (cnt i s x : ℝ≥0∞) * M ψ ≤ b * ((c x).toNat : ℕ) * M ψ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul]
      refine mul_le_mul_left (Nat.cast_le.2 ?_) _
      by_cases cx : c x
      · simpa [cx] using hb s x
      · simp [h0 _ s x cx]
    have tail : ∑ i, (if rest i s x then 0 else ∑' r, lawWith E (h x s) e r * tally E val h (cnt i) (rest i) (k r.1.1) ψ r.1.2 r.2) ≤
        b * (q + (n - (c x).toNat : ℕ)) * M ψ := by
      refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ ∑' r, lawWith E (h x s) e r * tally E val h (cnt i) (rest i) (k r.1.1) ψ r.1.2 r.2)).trans ?_
      · split_ifs; exacts [zero_le, le_rfl]
      · rw [← wsum_fin]; exact (wsum_le fun r _ => ih _ (hc.2 _) ψ _ _).trans_eq (psum_const _ _)
    simp only [tally, Finset.sum_add_distrib]
    refine (add_le_add head tail).trans (le_of_eq ?_)
    rw [← add_mul, ← mul_add, add_left_comm, ← Nat.cast_add, Nat.add_sub_cancel' hc.1]
  | act m op k ih =>
    simp only [tally]; rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => ih i (hc.2 i) _ s e).trans_eq (by rw [← Finset.mul_sum, Textbook.M_op hc.1])
  | layer l f k ih =>
    have same (i) : cut (¬ Meets (rest i s) l f ·) ψ = cut (¬ Meets (hit s) l f ·) ψ :=
      cut_congr (fun z => not_congr (meets_plain (hr i s) hc.1 z)) ψ
    have tail := (ih hc.2.2.2 (shift l (adds val h f s e) (cut (¬ Meets (hit s) l f ·) ψ)) s e).trans
      (mul_le_mul_right ((Textbook.M_shift _ _ _).trans_le (M_cut_le _ ψ)) _)
    simp only [tally, same, Finset.sum_add_distrib]
    refine (add_le_add (load_sum (hb s) l f ψ) tail).trans (le_of_eq ?_)
    rw [← add_mul, ← mul_add, ← add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hc.2.1]
theorem M_two (u w : S.Basis → ℂ) : M u ≤ 2 * M w + 2 * M (u - w) := by
  have := linear_M w u one_pos
  have two : ENNReal.ofReal (1 + 1) = 2 := by norm_num
  rwa [div_one, two, show M (w - u) = M (u - w) by unfold M; rw [mass_sub_comm]] at this
theorem load_two (cnt : Q → ℕ) (l) (f : S.X → Prog Q R S.V) (u w) : load cnt l f u ≤ 2 * load cnt l f w + 2 * load cnt l f (u - w) := by
  simp only [load, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : ‖u z‖ ≤ ‖w z‖ + ‖(u - w) z‖ := by simpa using norm_add_le (w z) (u z - w z)
  nlinarith [norm_nonneg (u z), norm_nonneg (w z), norm_nonneg ((u - w) z), sq_nonneg (‖w z‖ - ‖(u - w) z‖)]
theorem near_two {cnt : σ → Q → ℕ} {mine rest : σ → Q → Prop} {v : ℕ} (hv : ∀ s x, cnt s x ≤ v) (h0 : ∀ s x, ¬ c x → cnt s x = 0)
    {D : ℝ} (hc : T.Caps c (Law.Plain o · 1) q d n) (u w s e) {x : ℝ} (hx : 1 ≤ x) (hD : x + d ≤ D) :
    tally E val h cnt rest T u s e ≤ 2 * tally E val h cnt (fun s x => mine s x ∨ rest s x) T w s e +
      2 * (v * (q + n)) * (.ofReal (D / x * mass (u - w)) + .ofReal D * fm E val (watch h fin mine rest T s) anyFound w e) := by
  have f1 (b) : anyFound (.found b : Verdict β) = 1 := by simp [anyFound, ind]
  have f2 : anyFound (.stopped : Verdict β) = 0 := by simp [anyFound, ind]
  induction T generalizing q d n u w s e x with
  | ret a => exact zero_le
  | draw p k ih =>
    simp only [tally, watch, fm_draw]
    rw [← psum_const p (.ofReal (D / x * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y (hc y hy) u w s e hx hD
  | ask y k ih =>
    have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have far : M (u - w) ≤ .ofReal (D / x * mass (u - w)) := ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (mass_nonneg _) ((one_le_div (by linarith)).2 (by linarith)))
    have one : (1 : ℝ≥0∞) ≤ .ofReal D := ENNReal.one_le_ofReal.2 (by linarith)
    have hy : (cnt s y : ℝ≥0∞) ≤ v * ((c y).toNat : ℕ) := by
      by_cases cy : c y
      · simpa [cy] using hv s y
      · simp [h0 s y cy]
    have head : cnt s y * M u ≤ 2 * (cnt s y * M w) + 2 * (v * ((c y).toNat : ℕ)) * .ofReal (D / x * mass (u - w)) := by
      refine (mul_le_mul_right (M_two u w) _).trans ?_
      rw [mul_add, mul_left_comm, mul_left_comm _ 2, mul_assoc 2]
      exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul' hy far) _)
    have sp : ((q : ℝ≥0∞) + n) = ((c y).toNat : ℕ) + (q + (n - (c y).toNat : ℕ)) := by
      rw [add_left_comm, ← Nat.cast_add ((c y).toNat), Nat.add_sub_cancel' hc.1]
    by_cases a : mine s y
    · have all := tally_sum E val h (ι := Unit) (cnt := fun _ => cnt) (rest := fun _ => rest) (hit := rest) (b := v)
        (by simpa using hv) (fun _ => h0) (fun _ _ _ _ => Iff.rfl) hc u s e
      rw [Fintype.sum_unique] at all
      refine all.trans (le_add_left ?_)
      simp only [watch, a, if_true, fm_ret, f1, one_mul]
      refine (mul_le_mul_right (M_two u w) _).trans ?_
      rw [← mul_add, mul_left_comm, ← mul_assoc, add_comm (M w)]
      exact mul_le_mul_right (add_le_add far (le_mul_of_one_le_left zero_le one)) _
    by_cases r : rest s y
    · simp only [tally, r, if_true, or_true, add_zero]
      refine head.trans (add_le_add le_rfl (mul_le_mul' (mul_le_mul_right (mul_le_mul_right ?_ _) _) le_self_add))
      rw [sp]; exact le_self_add
    · simp only [tally, watch, a, r, if_false, or_self, fm_after]
      set p := lawWith E (h y s) e
      have tail : ∑' r, p r * tally E val h cnt rest (k r.1.1) u r.1.2 r.2 ≤
          2 * ∑' r, p r * tally E val h cnt (fun s x => mine s x ∨ rest s x) (k r.1.1) w r.1.2 r.2 +
          2 * (v * (q + (n - (c y).toNat : ℕ))) * (.ofReal (D / x * mass (u - w)) +
            .ofReal D * ∑' r, p r * fm E val (watch h fin mine rest (k r.1.1) r.1.2) anyFound w r.2) := by
        rw [← psum_const p (.ofReal (D / x * mass (u - w)))]
        simp only [← wsum_add, ← wsum_mul]
        exact wsum_le fun r _ => ih _ (hc.2 _) u w _ _ hx hD
      refine (add_le_add head tail).trans ?_
      rw [sp]
      generalize ENNReal.ofReal D * _ = F
      generalize ENNReal.ofReal _ = A
      calc _ ≤ _ + 2 * (v * ((c y).toNat : ℕ)) * F := le_self_add
        _ = _ := by ring
  | act m op k ih =>
    have p : 0 ≤ D / x := div_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by linarith)
    simp only [tally, watch, fm_act]
    rw [ofReal_op hc.1 p u]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i (hc.2 i) _ _ s e hx hD
  | layer l f k ih =>
    have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hc.2.2.1
    have far : M (u - w) ≤ .ofReal (D / x * mass (u - w)) := ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (mass_nonneg _) ((one_le_div (by linarith)).2 (by linarith)))
    have same : cut (¬ Meets (fun x => mine s x ∨ rest s x) l f ·) w = cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) w :=
      cut_congr (fun z => by rw [meets_or, not_or]) w
    have key := ih hc.2.2.2 (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) u))
      (shift l (adds val h f s e) (cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) w)) s e (x := x + 1) (by linarith)
      (by rw [Nat.cast_sub hc.2.2.1]; push_cast; linarith)
    have step : ENNReal.ofReal (D / (x + 1) * mass (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) u) -
        shift l (adds val h f s e) (cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) w))) ≤
        .ofReal (D / x * mass (u - w)) + .ofReal D * M (cut (Meets (mine s) l f) w) := by
      have s1 := step_found l (adds val h f s e) (Meets (mine s) l f) u w (c := x) (D := D) (by linarith) (by linarith)
      have e1 : cut (¬ Meets (rest s) l f ·) u - cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) w =
          cut (¬ Meets (rest s) l f ·) (u - cut (¬ Meets (mine s) l f ·) w) := funext fun z => by
        simp only [cut, Pi.sub_apply]
        by_cases a : Meets (mine s) l f z <;> by_cases b : Meets (rest s) l f z <;> simp [a, b]
      rw [← shift_sub, mass_shift] at s1 ⊢
      have s2 : mass (cut (¬ Meets (rest s) l f ·) (u - cut (¬ Meets (mine s) l f ·) w)) ≤ mass (u - cut (¬ Meets (mine s) l f ·) w) := by
        linarith [mass_cut_add (¬ Meets (rest s) l f ·) (u - cut (¬ Meets (mine s) l f ·) w),
          mass_nonneg (cut (¬ ¬ Meets (rest s) l f ·) (u - cut (¬ Meets (mine s) l f ·) w))]
      have p0 : 0 ≤ D := by linarith
      have p1 := mass_nonneg (u - w); have p2 := mass_nonneg (cut (Meets (mine s) l f) w)
      rw [e1, M, ← ENNReal.ofReal_mul p0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left s2 (by positivity)).trans s1)
    have ld := load_sum (ι := Unit) (cnt := fun _ => cnt s) (b := v) (by simpa using hv s) l f (u - w)
    rw [Fintype.sum_unique] at ld
    have head := (load_two (cnt s) l f u w).trans (add_le_add le_rfl (mul_le_mul_right (ld.trans (mul_le_mul_right far _)) _))
    have sp : ((q : ℝ≥0∞) + n) = l.card + ((q - l.card : ℕ) + n) := by
      rw [← add_assoc, ← Nat.cast_add l.card, Nat.add_sub_cancel' hc.2.1]
    simp only [tally, same, fm_watch_layer, f1, f2, one_mul, zero_mul, add_zero]
    refine (add_le_add head (key.trans (add_le_add le_rfl (mul_le_mul_right (add_le_add step le_rfl) _)))).trans ?_
    rw [sp]
    generalize fm E val _ _ _ _ = F
    generalize M (cut _ w) = F'
    generalize ENNReal.ofReal (D / x * _) = A
    calc _ ≤ _ + 2 * (v * l.card) * (.ofReal D * (F + F')) := le_self_add
      _ = _ := by ring
/-- The run that is not punctured on mine stays near the run that is. -/
theorem tally_near {cnt : σ → Q → ℕ} {mine rest : σ → Q → Prop} {v : ℕ} (hv : ∀ s x, cnt s x ≤ v) (h0 : ∀ s x, ¬ c x → cnt s x = 0)
    (hc : T.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    tally E val h cnt rest T ψ s e ≤ 2 * tally E val h cnt (fun s x => mine s x ∨ rest s x) T ψ s e +
      2 * v * (q + n) * (d + 1) * fm E val (watch h fin mine rest T s) anyFound ψ e := by
  have := near_two E val h fin (mine := mine) (rest := rest) hv h0 hc ψ ψ s e (x := 1) (D := d + 1) le_rfl (by linarith)
  rw [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one] at this
  exact this.trans (le_of_eq (by ring))
end Adaptive.Tables
