import Quantum.Puncture.Proof.Core
import Quantum.Proof.HideNames
/-! # The weight of queries in the set, on the run that is punctured on rest alone -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset
open Textbook (M M_op M_shift M_measure measure measure_keeps Leaf ind wsum_sum layer_step part_eq)
open scoped ENNReal
variable {Q G α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)

/-- The weight of layers (b = true) or of classical calls (b = false) that meet mine. -/
def weight (mine rest : σ → Q → Prop) (b : Bool) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * weight mine rest b (k y) ψ s e
  | .ask x k, ψ, s, e => (if ¬ b ∧ mine s x then M ψ else 0) +
      if rest s x then 0 else ∑' r, lawWith E (h x s) e r * weight mine rest b (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, weight mine rest b (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => (if b then M (cut (Meets (mine s) l f) ψ) else 0) +
      weight mine rest b k (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) ψ)) s e
variable {mine rest : σ → Q → Prop}

/-- A find of either kind. -/
def anyFound : Verdict β → ℝ≥0∞ := ind (∃ b, · = .found b)
theorem anyFound_eq : (anyFound : Verdict β → ℝ≥0∞) = fun v => isFound true v + isFound false v := funext fun v => by
  rcases v with (_ | _) | _ | _ <;> simp [anyFound, ind]
theorem linear_M (u w : S.Basis → ℂ) {t : ℝ} (ht : 0 < t) : M w ≤ .ofReal (1 + t) * M u + .ofReal (1 + 1 / t) * M (u - w) := by
  have := mass_add_le u (w - u) ht
  rw [add_sub_cancel, mass_sub_comm w] at this
  have a := mass_nonneg u; have b := mass_nonneg (u - w)
  unfold M
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal this
/-- The new distance has two orthogonal parts: the old distance off P, and the part of u on P. -/
theorem orth (P P' : S.Basis → Prop) (u w : S.Basis → ℂ) :
    M (cut P (u - w)) + M (cut (¬ P' ·) u - cut (fun z => ¬ P z ∧ ¬ P' z) w) ≤ M (u - w) + M (cut P u) := by
  unfold M
  rw [← ENNReal.ofReal_add (mass_nonneg _) (mass_nonneg _), ← ENNReal.ofReal_add (mass_nonneg _) (mass_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [cut, Pi.sub_apply]
  by_cases a : P z <;> by_cases b : P' z <;> simp [a, b]
theorem find_le {t : ℝ} (ht : 0 < t) {T : Tree S Q R α} {c ok q d n} (hc : T.Caps c ok q d n) (u w s e) :
    fm E val (watch h fin mine rest T s) anyFound w e ≤
      .ofReal (1 + t) * (weight E val h mine rest true T u s e + weight E val h mine rest false T u s e) +
      .ofReal (1 + 1 / t) * (weight E val h mine rest true T u s e + M (u - w)) := by
  induction T generalizing q d n u w s e with
  | ret a => simp [watch, fm_after, fm_ret, anyFound, ind]
  | draw p k ih =>
    simp only [watch, weight, fm_draw]
    rw [← psum_const p (M (u - w))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y (hc y hy) u w s e
  | ask x k ih =>
    by_cases a : mine s x
    · simp only [watch, weight, a, if_true, fm_ret, anyFound, ind, Verdict.found.injEq, exists_eq', one_mul]
      refine (linear_M u w ht).trans (add_le_add (mul_le_mul_right (le_add_left (le_add_right (by simp))) _)
        (mul_le_mul_right le_add_self _))
    by_cases r : rest s x
    · simp [watch, a, r, fm_ret, anyFound, ind]
    · simp only [watch, weight, a, r, if_false, and_false, zero_add, fm_after]
      rw [← psum_const (lawWith E (h x s) e) (M (u - w))]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun y _ => ih _ (hc.2 _) u w _ _
  | act m op k ih =>
    have hd : M (u - w) = ∑ i, M (op i *ᵥ u - op i *ᵥ w) := by simp only [← mulVec_sub]; exact (M_op hc.1 _).symm
    simp only [watch, weight, fm_act, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i (hc.2 i) _ _ s e
  | layer l f k ih =>
    have key := ih hc.2.2.2 (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) u))
      (shift l (adds val h f s e) (cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) w)) s e
    rw [← shift_sub, M_shift] at key
    have one := linear_M (cut (Meets (mine s) l f) u) (cut (Meets (mine s) l f) w) ht
    rw [← cut_sub] at one
    have o := mul_le_mul_right (orth (Meets (mine s) l f) (Meets (rest s) l f) u w) (.ofReal (1 + 1 / t))
    have f1 : anyFound (.found true : Verdict β) = 1 := by simp [anyFound, ind]
    have f2 : anyFound (.stopped : Verdict β) = 0 := by simp [anyFound, ind]
    simp only [fm_watch_layer, weight, f1, f2, one_mul, zero_mul, add_zero, if_true, Bool.false_eq_true, if_false, zero_add]
    refine (add_le_add key one).trans ?_
    simp only [mul_add] at o ⊢
    generalize ENNReal.ofReal (1 + t) * weight E val h mine rest true k _ s e = A at *
    generalize ENNReal.ofReal (1 + t) * weight E val h mine rest false k _ s e = B at *
    generalize ENNReal.ofReal (1 + 1 / t) * weight E val h mine rest true k _ s e = C at *
    calc _ = A + B + C + ENNReal.ofReal (1 + t) * M (cut (Meets (mine s) l f) u) + (_ + _) := by ring
      _ ≤ A + B + C + ENNReal.ofReal (1 + t) * M (cut (Meets (mine s) l f) u) + (_ + _) := add_le_add_right o _
      _ = _ := by ring

/-! ## One-way to hiding with the weights of the run under h -/
theorem measured {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (H : Bool → (x : Q) → σ → Prog G RG (R x × σ))
    {hit : σ → Q → Prop} (ag : ∀ s x, ¬ hit s x → H true x s = H false x s) {φ : β → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1) (j : Bool) {o c}
    (t : Tree S Q R α) : ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (s e) (x : ℝ), 0 < x → t.Caps c (Law.Plain o · 1) q d n →
    fm E val (t.serve (H j) fin s) φ u e + (a * M u + b * M w) ≤
      K * (fm E val (t.serve (H !j) fin s) φ w e + weight E val (H false) hit none' false t (cond j w u) s e) +
      (a' * M u + b' * M w) + L * (.ofReal ((x + d) / x * mass (u - w)) +
        .ofReal (4 * (x + d)) * weight E val (H false) hit none' true t (cond j w u) s e) := by
  have far (u w : S.Basis → ℂ) (c : ℝ) (hc : 0 < c) (d : ℕ) (y) : L * M (u - w) ≤ L * (.ofReal ((c + d) / c * mass (u - w)) + y) :=
    mul_le_mul_right (le_add_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (mass_nonneg _)
      ((le_div_iff₀ hc).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))))) _
  induction t with
  | ret y =>
    intro q d n u w s e x hx _
    simp only [Tree.serve, weight, fm_after, fm_ret, add_zero]
    rw [← psum_const (lawWith E (fin y s) e) (a * M u + b * M w), ← psum_const (lawWith E (fin y s) e) (a' * M u + b' * M w),
      ← psum_const (lawWith E (fin y s) e) (L * _)]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun r _ => (leaf.2 _ (hφ _) u w).trans (add_le_add_right (far u w x hx _ _) _)
  | draw p k ih =>
    intro q d n u w s e x hx c
    simp only [Tree.serve, weight, fm_draw]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
      ← psum_const p (ENNReal.ofReal ((x + d) / x * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w s e x hx (c y hy)
  | ask y k ih =>
    intro q d n u w s e x hx c
    by_cases hy : hit s y
    · have top := fm_le E val (caps_serve (h := H j) (ok' := fun _ => True) fin c (fun _ _ _ => trivial) s) hφ u e
      have low : M (cond j w u) ≤ weight E val (H false) hit none' false (.ask y k) (cond j w u) s e := by
        rw [weight]; exact le_add_right (by simp [hy])
      cases j
      · have := leaf.2 0 zero_le u w
        simp only [zero_mul, mul_zero, zero_add] at this
        rw [add_assoc]
        exact add_le_add (top.trans ((le_add_left low).trans (le_mul_of_one_le_left' leaf.1)))
          (this.trans (add_le_add_right (far u w x hx _ _) _))
      · have := leaf.2 1 le_rfl u w
        simp only [one_mul] at this
        exact (add_le_add_left top _).trans (this.trans (add_le_add (add_le_add_left
          (mul_le_mul_right (le_add_left low) _) _) (far u w x hx _ _)))
    · have e1 : H j y s = H false y s := by cases j <;> simp [ag s y hy]
      have e2 : H (!j) y s = H false y s := by cases j <;> simp [ag s y hy]
      simp only [Tree.serve, weight, hy, and_false, if_false, zero_add, fm_after, e1, e2]
      set p := lawWith E (H false y s) e
      rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
        ← psum_const p (ENNReal.ofReal ((x + d) / x * mass (u - w)))]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun r _ => ih _ u w _ _ x hx (c.2 _)
  | act m op k ih =>
    intro q d n u w s e x hx c
    have hs (i) : op i *ᵥ cond j w u = cond j (op i *ᵥ w) (op i *ᵥ u) := by cases j <;> rfl
    simp only [Tree.serve, weight, fm_act, hs]
    rw [ofReal_op c.1 (by positivity) u, ← M_op c.1 u, ← M_op c.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ s e x hx (c.2 i)
  | layer l f k ih =>
    intro q d n u w s e x hx c
    have key := ih (shift l (adds val (H j) f s e) u) (shift l (adds val (H !j) f s e) w) s e (x + 1) (by linarith) c.2.2.2
    have hs : cond j (shift l (adds val (H !j) f s e) w) (shift l (adds val (H j) f s e) u) =
        shift l (adds val (H false) f s e) (cond j w u) := by cases j <;> rfl
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub c.2.2.1]; push_cast; ring
    rw [hs, hd, M_shift, M_shift] at key
    simp only [weight, cut_true _ (not_meets_none l f s), Bool.false_eq_true, if_false, if_true, zero_add]
    refine key.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    rw [mul_add (ENNReal.ofReal (4 * (x + d))), ← add_assoc, M, mass_cut, ← part_eq]
    refine add_le_add_left (layer_step l _ _ (adds val (H true) f s e) u w _ (fun y => ∃ i ∈ l, Asks (hit s) (f (y i)))
      (fun z hz i hi => ?_) hx (by positivity) ?_) _
    · have := serve_congr (ag s) (c.1 (z.1 i)) fun r => hz ⟨i, hi, r⟩
      cases j <;> simp [adds, this]
    · cases j <;> simp only [cond, Bool.not_true, Bool.not_false, shift_sub] <;> abel

/-! ## The weights against extractors, against a set drawn apart, and against naming programs -/
/-- The extractor's points meet mine. -/
def met (mine : σ → Q → Prop) : Option (Set Q × σ) → ℝ≥0∞ := ind fun r => ∃ y ∈ r, ∃ x ∈ y.1, mine y.2 x
theorem met_none : met mine none = 0 := by simp [met, ind]
theorem fm_extract_layer (c b l f) (k : Tree S Q R α) (s i ψ e) (hi : ¬ (b = true ∧ i = 0)) :
    fm E val (extract h rest c b (.layer l f k) s i) (met mine) ψ e = fm E val (extract h rest c b k s (if b then i - 1 else i)) (met mine)
      (shift l (adds val h f s e) (cut (¬ Meets (rest s) l f ·) ψ)) e := by
  rw [extract, if_neg hi, fm_act, Fin.sum_univ_three, test_zero, cut_congr (P' := (¬ Meets (rest s) l f ·)) fun z => by simp]
  simp only [fm_ret, met_none, zero_mul, add_zero]; rfl
theorem weight_le_layers {T : Tree S Q R α} {c c' ok q d n} (hc : T.Caps c ok q d n) (ψ s e) :
    weight E val h mine rest true T ψ s e ≤ ∑ i ∈ Finset.range d, fm E val (extract h rest c' true T s i) (met mine) ψ e := by
  induction T generalizing q d n ψ s e with
  | ret a => exact zero_le
  | draw p k ih => simp only [weight, extract, fm_draw, ← wsum_sum]; exact wsum_le fun y hy => ih y (hc y hy) ψ s e
  | ask x k ih =>
    by_cases r : rest s x
    · simp [weight, r]
    · simp only [weight, extract, r, not_true, false_and, if_false, zero_add, fm_after, ← wsum_sum]
      exact wsum_le fun y _ => ih _ (hc.2 _) ψ _ _
  | act m op k ih => simp only [weight, extract, fm_act]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o (hc.2 o) _ s e
  | layer l f k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc.2.2.1
    rw [Finset.sum_range_succ', weight, add_comm]
    refine add_le_add ((ih hc.2.2.2 _ s e).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))) ?_
    · rw [fm_extract_layer E val h _ _ _ _ _ _ _ _ _ (by simp)]; rfl
    · rw [if_pos rfl, M, mass_cut, ← part_eq]
      simp only [extract, and_self, if_true, fm_act, fm_ret, M_measure, Textbook.part, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (Fintype.equivFin S.Basis z).castSucc))
      by_cases hz : Meets (mine s) l f z
      · obtain ⟨u, hu, x, k', e', hx⟩ := id hz
        rw [met, ind, if_pos hz, ind, if_pos ⟨_, rfl, x, ⟨z, rfl, u, hu, x, k', e', rfl⟩, hx⟩, ind, if_pos rfl, one_mul, one_mul]
      · rw [ind, if_neg hz, zero_mul]; exact zero_le
theorem weight_le_calls {c : Q → Bool} (hm : ∀ s x, mine s x → c x) {T : Tree S Q R α} {ok q d n} (hc : T.Caps c ok q d n) (ψ s e) :
    weight E val h mine rest false T ψ s e ≤ ∑ i ∈ Finset.range n, fm E val (extract h rest c false T s i) (met mine) ψ e := by
  induction T generalizing q d n ψ s e with
  | ret a => exact zero_le
  | draw p k ih => simp only [weight, extract, fm_draw, ← wsum_sum]; exact wsum_le fun y hy => ih y (hc y hy) ψ s e
  | ask x k ih =>
    by_cases cx : c x
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by simpa [cx] using hc.1)
      have hk (r) : (k r).Caps c ok q d n := by simpa [cx] using hc.2 r
      rw [Finset.sum_range_succ', weight, add_comm]
      refine add_le_add ?_ ?_
      · split_ifs with r
        · exact zero_le
        · simp only [extract, cx, r, Bool.false_eq_true, not_false_iff, true_and, Nat.add_one_ne_zero, if_false, if_true, and_self,
            Nat.add_sub_cancel, fm_after, ← wsum_sum]
          exact wsum_le fun y _ => ih _ (hk _) ψ _ _
      · by_cases a : mine s x <;> simp [extract, cx, a, fm_ret, met, ind]
    · have a : ¬ mine s x := fun a => cx (hm s x a)
      have hk (r) : (k r).Caps c ok q d n := by simpa [cx] using hc.2 r
      by_cases r : rest s x
      · simp [weight, r, a]
      · simp only [weight, extract, a, r, cx, Bool.false_eq_true, and_false, false_and, if_false, zero_add, fm_after, ← wsum_sum]
        exact wsum_le fun y _ => ih _ (hk _) ψ _ _
  | act m op k ih => simp only [weight, extract, fm_act]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o (hc.2 o) _ s e
  | layer l f k ih =>
    simp only [weight, Bool.false_eq_true, if_false, zero_add]
    refine (ih hc.2.2.2 _ s e).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [fm_extract_layer E val h _ _ _ _ _ _ _ _ _ (by simp)]; rfl
end Quantum.Puncture
