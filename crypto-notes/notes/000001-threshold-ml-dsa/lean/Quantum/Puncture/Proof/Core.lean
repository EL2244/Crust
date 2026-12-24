import Quantum.Puncture.Proof.Base
/-! # The inductions on the adversary's tree

Each bound is a linear inequality between forms, carried from the leaves to the root. In the semi-classical lemma three
vectors run side by side: u and u' in the two worlds, and w on the branch with no find. A layer moves u away from w by
the part of w that is found. For extraction, the new distance splits into two orthogonal parts. -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset
open Textbook (M M_op M_shift measure measure_keeps Leaf)
open scoped ENNReal
variable {Q G α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)

/-- The weight 1 on a find of the kind b. -/
def isFound (b : Bool) : Verdict β → ℝ≥0∞ := Textbook.ind (· = .found b)
@[simp] theorem isFound_done (b) (y : β) : isFound b (.done y) = 0 := by simp [isFound, Textbook.ind]
@[simp] theorem isFound_stopped (b) : isFound b (.stopped : Verdict β) = 0 := by simp [isFound, Textbook.ind]
@[simp] theorem isFound_found (b b') : isFound b (.found b' : Verdict β) = if b' = b then 1 else 0 := by
  simp [isFound, Textbook.ind]
theorem ofReal_op {m} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (ho : ∑ i, (op i)ᴴ * op i = 1) {c : ℝ} (hc : 0 ≤ c) (u w) :
    ENNReal.ofReal (c * mass (u - w)) = ∑ i, .ofReal (c * mass (op i *ᵥ u - op i *ᵥ w)) := by
  simp only [← mulVec_sub]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc (mass_nonneg _), ← Finset.mul_sum, sum_mass_op ho]

/-! ## A watched run does not see the host on the sets -/
theorem adds_cut {h' : (x : Q) → σ → Prog G RG (R x × σ)} {P : Q → Prop} {s : σ} (ag : ∀ x, ¬ P x → h' x s = h x s) {o l}
    {f : S.X → Prog Q R S.V} (hf : ∀ x, Law.Plain o (f x) 1) (e ψ) :
    shift l (adds val h' f s e) (cut (fun z => ¬ Meets P l f z) ψ) = shift l (adds val h f s e) (cut (fun z => ¬ Meets P l f z) ψ) :=
  shift_cut (P := fun y => ¬ ∃ u ∈ l, Asks P (f (y u))) (fun y hy i hi => by
    simp only [adds, serve_congr ag (hf (y i)) fun a => hy ⟨i, hi, a⟩]) ψ
theorem blind {h' : (x : Q) → σ → Prog G RG (R x × σ)} {mine rest : σ → Q → Prop}
    (ag : ∀ s x, ¬ mine s x → ¬ rest s x → h' x s = h x s) {t : Tree S Q R α} {o c q d n}
    (ht : t.Caps c (Law.Plain o · 1) q d n) (φ ψ s e) :
    fm E val (watch h' fin mine rest t s) φ ψ e = fm E val (watch h fin mine rest t s) φ ψ e := by
  induction t generalizing q d n ψ s e with
  | ret a => rfl
  | draw p k ih =>
    simp only [watch, fm_draw]
    exact le_antisymm (wsum_le fun b hb => (ih b (ht b hb) ψ s e).le) (wsum_le fun b hb => (ih b (ht b hb) ψ s e).ge)
  | ask x k ih =>
    simp only [watch]; split_ifs with a b
    · rfl
    · rfl
    · rw [fm_after, fm_after, ag s x a b]; exact tsum_congr fun r => by rw [ih _ (ht.2 _)]
  | act m op k ih => simp only [watch, fm_act]; exact Finset.sum_congr rfl fun i _ => ih i (ht.2 i) _ s e
  | layer l f k ih =>
    rw [fm_watch_layer, fm_watch_layer, ih ht.2.2.2,
      cut_congr (P' := fun z => ¬ Meets (fun x => mine s x ∨ rest s x) l f z) (fun z => by rw [meets_or, not_or]),
      adds_cut val h (fun x hx => ag s x (fun a => hx (.inl a)) fun a => hx (.inr a)) ht.1]

/-! ## A union of sets -/
theorem split {ι : Type} [Fintype ι] {part others : ι → σ → Q → Prop} {mine rest : σ → Q → Prop}
    (hm : ∀ s x, mine s x ↔ ∃ j, part j s x) (ho : ∀ j s x, part j s x ∨ others j s x ↔ mine s x ∨ rest s x) (b)
    (t : Tree S Q R α) (ψ s e) : fm E val (watch h fin mine rest t s) (isFound b) ψ e ≤
      ∑ j, fm E val (watch h fin (part j) (others j) t s) (isFound b) ψ e := by
  induction t generalizing ψ s e with
  | ret a => simp [watch, fm_after, fm_ret]
  | draw p k ih =>
    simp only [watch, fm_draw, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.mul_sum]
    exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    by_cases a : mine s x
    · obtain ⟨j, hj⟩ := (hm s x).1 a
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
      simp only [watch, a, hj, if_true, le_refl]
    by_cases r : rest s x
    · simp [watch, a, r, fm_ret]
    · have n (j) : ¬ part j s x ∧ ¬ others j s x := not_or.1 fun y => ((ho j s x).1 y).elim a r
      simp only [watch, a, r, (n _).1, (n _).2, if_false, fm_after, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
        ← Finset.mul_sum]
      exact wsum_le fun y _ => ih _ ψ _ _
  | act m op k ih => simp only [watch, fm_act]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => ih i _ s e
  | layer l f k ih =>
    have same (j) : cut (fun z => ¬ Meets (part j s) l f z ∧ ¬ Meets (others j s) l f z) ψ =
        cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) ψ :=
      cut_congr (fun z => by rw [← not_or, ← not_or, ← meets_or, ← meets_or, meets_iff (ho j s)]) ψ
    simp only [fm_watch_layer, same, isFound_stopped, zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (ih _ s e) (mul_le_mul_right ?_ _)
    unfold M
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mass_cut]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with a
    · obtain ⟨u, hu, x, k', e', hx⟩ := a
      obtain ⟨j, hj⟩ := (hm s x).1 hx
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => if Meets (part j s) l f z then ‖ψ z‖ ^ 2 else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ j))
      rw [if_pos ⟨u, hu, x, k', e', hj⟩]
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-! ## The semi-classical lemma -/
/-- The inequality at a classical call in the set, where the branch w is found. -/
def Lost (S : Regs) (K L a b a' b' : ℝ≥0∞) : Prop := ∀ u u' w : S.Basis → ℂ,
  M u + (a * M u + b * M u') ≤ K * M w + (a' * M u + b' * M u') + L * (.ofReal (2 * mass (u - w)) + .ofReal (2 * mass (u' - w)))
theorem step_found (l : Finset (Fin S.K)) (v : S.X → S.V) (P : S.Basis → Prop) (u w) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    D / (c + 1) * mass (shift l v u - shift l v (cut (¬ P ·) w)) ≤ D / c * mass (u - w) + D * mass (cut P w) := by
  have e : u - cut (¬ P ·) w = (u - w) + cut P w := funext fun z => by
    simp only [cut, Pi.sub_apply, Pi.add_apply]; by_cases a : P z <;> simp [a]
  rw [← shift_sub, mass_shift, e]
  refine (mul_le_mul_of_nonneg_left (mass_add_le _ _ (t := 1 / c) (by positivity)) (by positivity)).trans (le_of_eq ?_)
  field_simp; ring
theorem semi {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (lost : Lost S K L a b a' b')
    {h₁ h₂ : (x : Q) → σ → Prog G RG (R x × σ)} {hit : σ → Q → Prop} (a₁ : ∀ s x, ¬ hit s x → h₁ x s = h x s)
    (a₂ : ∀ s x, ¬ hit s x → h₂ x s = h x s) {φ : β → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1) {o c} (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (u u' w : S.Basis → ℂ) (s e) (x : ℝ), 0 < x → t.Caps c (Law.Plain o · 1) q d n →
    fm E val (t.serve h₁ fin s) φ u e + (a * M u + b * M u') ≤
      K * (fm E val (t.serve h₂ fin s) φ u' e + fm E val (watch h fin hit none' t s) (isFound false) w e) + (a' * M u + b' * M u') +
      L * (.ofReal (2 * (x + d) / x * mass (u - w)) + .ofReal (2 * (x + d) / x * mass (u' - w)) +
        .ofReal (4 * (x + d)) * fm E val (watch h fin hit none' t s) (isFound true) w e) := by
  have far (u w : S.Basis → ℂ) (x : ℝ) (hx : 0 < x) (d : ℕ) :
      ENNReal.ofReal (2 * mass (u - w)) ≤ .ofReal (2 * (x + d) / x * mass (u - w)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
      (mass_nonneg _))
  induction t with
  | ret y =>
    intro q d n u u' w s e x hx _
    have two : M (u - u') ≤ .ofReal (2 * mass (u - w)) + .ofReal (2 * mass (u' - w)) := by
      have := mass_add_le (u - w) (w - u') one_pos
      rw [sub_add_sub_cancel, mass_sub_comm w] at this
      have p1 := mass_nonneg (u - w); have p2 := mass_nonneg (u' - w)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simp only [Tree.serve, watch, fm_after, fm_ret, isFound_done, zero_mul, mul_zero, tsum_zero, add_zero]
    rw [← psum_const (lawWith E (fin y s) e) (a * M u + b * M u'), ← psum_const (lawWith E (fin y s) e) (a' * M u + b' * M u'),
      ← psum_const (lawWith E (fin y s) e) (L * _)]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun r _ => (leaf.2 _ (hφ _) u u').trans
      (add_le_add_right (mul_le_mul_right (two.trans (add_le_add (far _ _ x hx d) (far _ _ x hx d))) _) _)
  | draw p k ih =>
    intro q d n u u' w s e x hx c
    simp only [Tree.serve, watch, fm_draw]
    rw [← psum_const p (a * M u + b * M u'), ← psum_const p (a' * M u + b' * M u'),
      ← psum_const p (ENNReal.ofReal (2 * (x + d) / x * mass (u - w)) + _)]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u u' w s e x hx (c y hy)
  | ask y k ih =>
    intro q d n u u' w s e x hx c
    by_cases hy : hit s y
    · have top := fm_le E val (caps_serve (h := h₁) (ok' := fun _ => True) fin c (fun _ _ _ => trivial) s) hφ u e
      simp only [watch, hy, if_true, fm_ret, isFound_found, one_mul]
      exact (add_le_add_left top _).trans ((lost u u' w).trans (add_le_add (add_le_add_left (mul_le_mul_right le_add_self _) _)
        (mul_le_mul_right (le_add_right (add_le_add (far _ _ x hx d) (far _ _ x hx d))) _)))
    · simp only [Tree.serve, watch, hy, if_false, fm_after, a₁ s y hy, a₂ s y hy]
      set p := lawWith E (h y s) e
      rw [← psum_const p (a * M u + b * M u'), ← psum_const p (a' * M u + b' * M u'),
        ← psum_const p (ENNReal.ofReal (2 * (x + d) / x * mass (u - w)) + _)]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun r _ => ih _ u u' w _ _ x hx (c.2 _)
  | act m op k ih =>
    intro q d n u u' w s e x hx c
    have p : 0 ≤ 2 * (x + d) / x := by positivity
    simp only [Tree.serve, watch, fm_act]
    rw [ofReal_op c.1 p u, ofReal_op c.1 p u', ← M_op c.1 u, ← M_op c.1 u']
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ _ s e x hx (c.2 i)
  | layer l f k ih =>
    intro q d n u u' w s e x hx c
    have same : cut (fun z => ¬ Meets (hit s) l f z ∧ ¬ Meets (none' s) l f z) w = cut (fun z => ¬ Meets (hit s) l f z) w :=
      cut_congr (fun z => and_iff_left (not_meets_none l f s z)) w
    have key := ih (shift l (adds val h₁ f s e) u) (shift l (adds val h₂ f s e) u')
      (shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w)) s e (x + 1) (by linarith) c.2.2.2
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub c.2.2.1]; push_cast; ring
    rw [hd, M_shift, M_shift] at key
    simp only [fm_watch_layer, same, isFound_found, isFound_stopped, zero_mul, add_zero, if_true, one_mul, Bool.true_eq_false, if_false]
    refine key.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    rw [mul_add (ENNReal.ofReal (4 * (x + d))), add_comm (ENNReal.ofReal (4 * (x + d)) * fm ..), ← add_assoc]
    refine add_le_add_left ?_ _
    have s1 := step_found l (adds val h₁ f s e) (Meets (hit s) l f) u w hx (D := 2 * (x + d)) (by positivity)
    have s2 := step_found l (adds val h₂ f s e) (Meets (hit s) l f) u' w hx (D := 2 * (x + d)) (by positivity)
    rw [adds_cut val h (a₁ s) c.1] at s1
    rw [adds_cut val h (a₂ s) c.1] at s2
    have p1 := mass_nonneg (u - w); have p2 := mass_nonneg (u' - w); have p3 := mass_nonneg (cut (Meets (hit s) l f) w)
    have p4 := mass_nonneg (shift l (adds val h₁ f s e) u - shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w))
    have p5 := mass_nonneg (shift l (adds val h₂ f s e) u' - shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w))
    unfold M
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    exact ENNReal.ofReal_le_ofReal (by linarith)
theorem lost_root {t : ℝ} (ht : 0 < t) : Lost S (.ofReal (1 + t)) (.ofReal (1 + 1 / t)) 0 0 0 0 := fun u u' w => by
  have := mass_add_le w (u - w) ht
  rw [add_sub_cancel] at this
  have a := mass_nonneg w; have b := mass_nonneg (u - w); have c := mass_nonneg (u' - w)
  simp only [zero_mul, add_zero]
  unfold M
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal (this.trans ?_)
  have : 0 ≤ 1 + 1 / t := by positivity
  nlinarith
theorem mass_gap (u w : S.Basis → ℂ) {t : ℝ} (ht : 0 < t) : mass u ≤ mass w + t * mass u + 1 / t * mass (u - w) := by
  have tri := sqrt_mass_le_add u w
  have ea := Real.sq_sqrt (mass_nonneg u); have eb := Real.sq_sqrt (mass_nonneg w); have ed := Real.sq_sqrt (mass_nonneg (u - w))
  have pa := Real.sqrt_nonneg (mass u); have pb := Real.sqrt_nonneg (mass w); have pd := Real.sqrt_nonneg (mass (u - w))
  set A := √(mass u); set B := √(mass w); set D := √(mass (u - w))
  rw [← ea, ← eb, ← ed]
  have am : 2 * A * D ≤ t * A ^ 2 + 1 / t * D ^ 2 := by
    have : 0 ≤ (t * A - D) ^ 2 / t := by positivity
    have e : (t * A - D) ^ 2 / t = t * A ^ 2 + 1 / t * D ^ 2 - 2 * A * D := by field_simp; ring
    linarith
  by_cases c : D ≤ A
  · nlinarith [mul_self_le_mul_self (sub_nonneg.2 c) (show A - D ≤ B by linarith)]
  · nlinarith
theorem lost_add {t : ℝ} (ht : 0 < t) :
    Lost S 1 (.ofReal (1 / (4 * t))) 0 (.ofReal (1 / 2)) (.ofReal (1 / 2 + t / 2)) (.ofReal (t / 2)) := fun u u' w => by
  have s1 := mass_gap u w ht
  have s2 := mass_gap u' w ht
  have a := mass_nonneg w; have b := mass_nonneg (u - w); have c := mass_nonneg (u' - w)
  have a' := mass_nonneg u; have b' := mass_nonneg u'
  have e : 1 / (4 * t) * (2 * mass (u - w) + 2 * mass (u' - w)) = (1 / t * mass (u - w) + 1 / t * mass (u' - w)) / 2 := by
    field_simp; ring
  unfold M
  rw [zero_mul, zero_add, one_mul]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e]; linarith
end Quantum.Puncture
