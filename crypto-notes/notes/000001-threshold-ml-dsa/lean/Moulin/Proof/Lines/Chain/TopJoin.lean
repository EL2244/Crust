import Common.Hops.Proof.On
import Common.Hops.Proof.Tools
import Common.Tools.Prog
import Moulin.Proof.Lines.Chain.Plan
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box
open Common (Gains Sends)
open Common.Hop (Tools)
open Common.Hop (chance_nonneg)

theorem near_le {a b b' x e : ℝ} (ha : 0 ≤ a) (h : Near a b x e) (hb : b ≤ b') : a ≤ (√(b' + e) + x) ^ 2 := by
  have h1 : √a ≤ √(b' + e) + x := le_trans h (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl)
  calc a = √a ^ 2 := (Real.sq_sqrt ha).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
theorem dithered_nonneg : 0 ≤ dithered := by unfold dithered; positivity
theorem swapped_nonneg : 0 ≤ swapped := div_nonneg (by positivity) (by norm_num)
theorem calls_mark {Q α : Type} {R : Q → Type} {c c' : Q → Bool} (l : ∀ x, c' x → c x) {p : Prog Q R α} {n : ℕ}
    (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have : (c' x).toNat ≤ (c x).toNat := by cases e : c' x; · simp
                                            · simp [l x e]
    exact ⟨this.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem spends_mark {Q α : Type} {R : Q → Type} {c c' : Q → Bool} (l : ∀ x, c' x → c x) {p : Prog Q R α} {n n' : ℕ}
    {P : α → Prop} (h : Law.Spends c p n fun a _ => P a) (e : n ≤ n') : Law.Spends c' p n' fun a _ => P a := by
  induction p generalizing n n' with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) e
  | ask x k ih =>
    have : (c' x).toNat ≤ (c x).toNat := by cases e : c' x; · simp
                                            · simp [l x e]
    exact ⟨(this.trans h.1).trans e, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem steps_below {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' Inv w}
    (h : L.Steps o (Sum.elim o' fun _ => true) Inv w) : L.Steps o (onBelow o') Inv w := by
  have l : ∀ x : Q' ⊕ L.Z, onBelow o' x → Sum.elim o' (fun _ => true) x = true := fun
    | .inl _, h => h
    | .inr _, _ => rfl
  exact ⟨fun i => spends_mark l (h.first i) le_rfl, fun x s a b => spends_mark l (h.host x s a b) le_rfl,
    fun a s b => calls_mark l (h.last a s b)⟩

theorem core_le (guards : Guards) (dithers : Dithers) (tilts : Tilts) (sets : Sets) (swaps : Swaps) (ends : Ends)
    {C L} (hP : Premises L) (hF : Fits) (hM : Matrices) (B : Inner) (v : Gains) (hv : v.Bounds Ask.isOra B) :
    (core C .real false).chance B ≤ coreBound C L v (34 * C.opens + 6) B := by
  have s0 : 0 ≤ L.s0 := zero_le_one.trans hP.1.1
  have s1 : 0 ≤ L.σ := zero_le_one.trans hP.1.2.1
  have ha : (0 : ℝ) ≤ ((L.a : ℝ) - 1) / L.a := div_nonneg (by have := hP.1.2.2.2.1; push_cast; linarith [show (2 : ℝ) ≤ L.a by exact_mod_cast this]) (Nat.cast_nonneg _)
  have a := near_le (chance_nonneg _ _) (sets C B v hv)
    ((swaps hF C B).trans (mul_le_mul_of_nonneg_left (ends C B) (pow_nonneg swapped_nonneg _)))
  have b := (tilts C L B hP).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) a ha) (by positivity)) le_rfl)
  have c := (dithers hF C B).trans (mul_le_mul_of_nonneg_left b (pow_nonneg dithered_nonneg _))
  exact (guards hM C B).trans (by rw [add_comm]; exact add_le_add le_rfl c)

theorem psibar_nonneg (a : ℝ) : 0 ≤ psibar a := by
  have root (x : ℝ) : 0 ≤ x ^ (-1 / 2 : ℝ) := by
    rcases le_or_gt 0 x with h | h
    · exact Real.rpow_nonneg h _
    · rw [Real.rpow_def_of_neg h, show -1 / 2 * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (pow_nonneg (mul_nonneg (root _) (Real.exp_pos _).le) _) (by positivity))
theorem bound_of (T : Tools) (splits : Splits) (tests : Tests) (moves : Moves) (plants : Plants) (guards : Guards)
    (dithers : Dithers) (tilts : Tilts) (sets : Sets) (swaps : Swaps) (ends : Ends) (profiles : Profiles) :
    Bound := by
  intro C L a hP hF hM h1 h2 B v M hv hs
  refine (splits C B).trans (sum_le_sum fun κ _ => ?_)
  obtain ⟨one', core', core0, -, -⟩ := profiles C
  obtain ⟨⟨ans, r1⟩, w1, m1⟩ := one' κ
  obtain ⟨ans', r2⟩ := core'
  have p1 := T.passes _ _ _ _ _ _ _ _ (toOne C κ) _ _ id (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1).1
  have p2 := T.passes _ _ _ _ _ _ _ _ (toCore C) _ _ (max · 1) (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
  have o1 := (T.owns _ _ _ _ _ _ _ _ (toOne C κ) _ _ B M hs).1 _ _ (steps_below w1)
  have o1' := (T.owns _ _ _ _ _ _ _ _ (toOne C κ) _ _ B M hs).1 _ _ m1
  have s1 := p1.2.1 B _ o1'
  have v1 := p1.1 ⟨[]⟩ B v _ o1 hv
  have o2 := (T.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ s1).1 _ _ (steps_below core0)
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ o2 v1
  have c := (plants C _).trans (core_le guards dithers tilts sets swaps ends hP hF hM _ _ v2)
  have e : coreBound C L ((v.under id (34 * (M + 2))).under (max · 1) (0 * (1 * (M + 2) + 2))) (34 * C.opens + 6)
      ((toCore C).run ((toOne C κ).run B)) = coreBound C L v (34 * (C.opens + M) + 74) ((toCore C).run ((toOne C κ).run B)) := by
    simp only [coreBound, Gains.under, id, max_self, zero_mul, mul_zero, add_zero, one_mul]
    rw [show 34 * C.opens + 6 + 34 * (M + 2) = 34 * (C.opens + M) + 74 by ring]
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  exact (tests C _).trans ((moves C _ a h1 h2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) (c.trans e.le) θ) (Real.rpow_nonneg (psibar_nonneg a) _))))
theorem counted_of (T : Tools) (b : Bound) : Counted := fun C L a hP hF hM h1 h2 B n M hn hs =>
  b C L a hP hF hM h1 h2 B _ M ((T.meets _ _ _ _ Call.isOra).1 B n hn) hs
theorem quantum_of (T : Tools) (b : Bound) : Quantum := fun C L a hP hF hM h1 h2 B n d h M hn hs =>
  b C L a hP hF hM h1 h2 _ _ M ((T.meets _ _ _ _ Call.isOra).2 B n d h hn) hs
theorem host : Host := fun _ _ _ => rfl
end Moulin.Proof.Lines.Chain
