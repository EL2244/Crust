import Ml87.Quantum.Proof.OpensBound
import Common.Prog
-- A copy of `Quantum.Proof.OpensAtTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The ideal run is the same in both games, and the bound at one value of the public data -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Common Common.Tell Finset Function Matrix
open scoped ENNReal
variable {Q α Z Y J K C : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K]
variable {G : Opening R Z Y J K C} {z : Z} {o : Q → Bool}

/-- Secrets that give equal answers along the record fit alike. -/
def Closed (G : Opening R Z Y J K C) (z : Z) (xs : List Q) (f₁ f₀ : (J → K) × Y → Prop) : Prop := ∀ k y₁ y₀,
  (∀ x ys, x :: ys <:+ xs → sa G z true ys x (k, y₁) = sa G z false ys x (k, y₀)) → (f₁ (k, y₁) ↔ f₀ (k, y₀))
theorem Closed.match (hG : G.Law) {xs f₁ f₀} (h : Closed G z xs f₁ f₀) : Match (ctx G xs f₁) (ctx G xs f₀) :=
  ⟨rfl, rfl, rfl, fun k Θ s => let ⟨π, i, a⟩ := hG.2.2.2.2 z k xs Θ s; ⟨π, i, fun y => ⟨(a y).1, h k _ _ (a y).2⟩⟩⟩
theorem Closed.next {xs f₁ f₀} (h : Closed G z xs f₁ f₀) (x : Q) (r : R x) :
    Closed G z (x :: xs) (fun w => f₁ w ∧ sa G z true xs x w = r) fun w => f₀ w ∧ sa G z false xs x w = r :=
  fun k y₁ y₀ a => and_congr (h k y₁ y₀ fun x' ys s => a x' ys (s.trans (List.suffix_cons x xs)))
    (by rw [a x xs (List.suffix_refl _)])
theorem twin (kp : Keeps) (tw : Twinned) (hG : G.Law) (win : α → List Q → Prop) (t : Tree S (Bool × Q) (Flag R) α) :
    ∀ (q d h : ℕ) xs f₁ f₀ (Φ₁ Φ₀ : Fam J K Y S.Basis), t.Caps (asks o) (fun f => Names G o (named G f) f) q d h →
    (ctx G xs f₁).Ok → (ctx G xs f₀).Ok → Closed G z xs f₁ f₀ → Good (ctx G xs f₁) Φ₁ → Good (ctx G xs f₀) Φ₀ →
    Agree (ctx G xs f₁) (ctx G xs f₀) Φ₁ Φ₀ → ideal G z o true win t Φ₁ f₁ xs = ideal G z o false win t Φ₀ f₀ xs := by
  induction t with
  | ret a =>
    intro q d h xs f₁ f₀ Φ₁ Φ₀ _ k₁ k₀ cl g₁ g₀ ag
    simp only [ideal, (tw Y J K C _ S.Basis _ _ Φ₁ Φ₀ k₁ k₀ (cl.match hG) g₁ g₀ ag).2.2 (hG.2.1 xs)]
  | draw p k ih =>
    intro q d h xs f₁ f₀ Φ₁ Φ₀ hc k₁ k₀ cl g₁ g₀ ag
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ p.support
    · rw [ih i q d h xs f₁ f₀ Φ₁ Φ₀ (hc i hi) k₁ k₀ cl g₁ g₀ ag]
    · rw [(p.apply_eq_zero_iff i).2 hi, zero_mul, zero_mul]
  | act m op k ih =>
    intro q d h xs f₁ f₀ Φ₁ Φ₀ hc k₁ k₀ cl g₁ g₀ ag
    exact sum_congr rfl fun i _ => ih i q d h xs f₁ f₀ _ _ (hc.2 i) k₁ k₀ cl (((kp Y J K C _ _ _ Φ₁ k₁).2.1 _).2 g₁)
      (((kp Y J K C _ _ _ Φ₀ k₀).2.1 _).2 g₀) (agree_app _ ag)
  | layer l f k ih =>
    intro q d h xs f₁ f₀ Φ₁ Φ₀ hc k₁ k₀ cl g₁ g₀ ag
    exact ih _ _ h xs f₁ f₀ _ _ hc.2.2.2 k₁ k₀ cl ((layer_keeps l kp k₁ (valued (z := z) hc.1) Φ₁).2.1 g₁)
      ((layer_keeps l kp k₀ (valued (z := z) hc.1) Φ₀).2.1 g₀)
      (layer_twin l kp tw k₁ k₀ (cl.match hG) (valued (z := z) hc.1) g₁ g₀ ag)
  | ask c k ih =>
    intro q d h xs f₁ f₀ Φ₁ Φ₀ hc k₁ k₀ cl g₁ g₀ ag
    have T := tw Y J K C _ S.Basis _ _ Φ₁ Φ₀ k₁ k₀ (cl.match hG) g₁ g₀ ag
    by_cases a : asks o c = true
    · simp only [ideal, a, if_true]
      refine tsum_congr fun r => ih r q d _ xs f₁ f₀ _ _ (hc.2 r) k₁ k₀ cl ((ask_keeps (z := z) kp k₁ c.2 r Φ₁).2.1 g₁)
        ((ask_keeps (z := z) kp k₀ c.2 r Φ₀).2.1 g₀) ?_
      unfold askI
      rcases e : G.names c.2 with _ | ⟨j, κ⟩
      · exact agree_app _ ag
      · exact T.1 j 1 _ _ ((oa_tests (z := z) e).reads (m := fun a => one (a = r)) fun _ => one_shrinks _)
    · simp only [ideal, a, Bool.false_eq_true, if_false]
      exact tsum_congr fun r => ih r q d _ _ _ _ _ _ (hc.2 r) (next_ok hG k₁ true c.2 r) (next_ok hG k₀ false c.2 r)
        (cl.next c.2 r) (((kp Y J K C _ S.Basis _ Φ₁ k₁).2.2 _ _ (next (z := z) hG true c.2 r)).2.1 g₁)
        (((kp Y J K C _ S.Basis _ Φ₀ k₀).2.2 _ _ (next (z := z) hG false c.2 r)).2.1 g₀)
        (T.2.1 _ _ _ _ (next (z := z) hG true c.2 r) (next (z := z) hG false c.2 r) rfl rfl)

theorem real_zero (b win) (t : Tree S (Bool × Q) (Flag R) α) : ∀ xs, real G z o b win t (0 : St J K Y S) xs = 0 := by
  have kz (P : (J → K) × Y → Prop) : keep P (0 : St J K Y S) = 0 := by funext w; simp [keep]
  induction t with
  | ret a => intro xs; simp [real, nrm]
  | draw p k ih => intro xs; simp [real, ih]
  | act m op k ih =>
    intro xs
    refine sum_eq_zero fun i _ => Eq.trans ?_ (ih i xs)
    congr 1; funext w; simp
  | layer l f k ih => intro xs; exact ih xs
  | ask c k ih => intro xs; simp [real, kz, ih]
theorem ideal_mono (b) {win win' : α → List Q → Prop} (h : ∀ a xs, win a xs → win' a xs) (t : Tree S (Bool × Q) (Flag R) α) :
    ∀ (Φ : Fam J K Y S.Basis) fit xs, ideal G z o b win t Φ fit xs ≤ ideal G z o b win' t Φ fit xs := by
  induction t with
  | ret a =>
    intro Φ fit xs; simp only [ideal]
    by_cases w : win a xs
    · rw [if_pos w, if_pos (h a xs w)]
    · rw [if_neg w]; exact zero_le
  | draw p k ih => intro Φ fit xs; exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (ih i ..) _
  | act m op k ih => intro Φ fit xs; exact sum_le_sum fun i _ => ih i ..
  | layer l f k ih => intro Φ fit xs; exact ih ..
  | ask c k ih =>
    intro Φ fit xs; simp only [ideal]
    split_ifs <;> exact ENNReal.tsum_le_tsum fun r => ih r ..
theorem ideal_false (b) (t : Tree S (Bool × Q) (Flag R) α) :
    ∀ (Φ : Fam J K Y S.Basis) fit xs, ideal G z o b (fun _ _ => False) t Φ fit xs = 0 := by
  induction t with
  | ret a => intro Φ fit xs; simp [ideal]
  | draw p k ih => intro Φ fit xs; simp [ideal, ih]
  | act m op k ih => intro Φ fit xs; simp [ideal, ih]
  | layer l f k ih => intro Φ fit xs; exact ih ..
  | ask c k ih => intro Φ fit xs; simp [ideal, ih]

/-- The first family holds ψ at the empty set. -/
def first (ψ : S.Basis → ℂ) : Fam J K Y S.Basis := fun T _ => if T = ∅ then ψ else 0
theorem first_good (hG : G.Law) (ψ : S.Basis → ℂ) : Good (ctx G [] fun _ => True) (first (J := J) (K := K) (Y := Y) ψ) := by
  have hK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨fun T j _ => ?_, fun T j hj _ => ?_⟩, fun T k => ?_, fun T w k => absurd trivial k, fun _ _ _ _ _ _ _ => rfl⟩
  · funext w b
    by_cases hT : j ∈ T
    · simp [E, first, hT, ne_empty_of_mem hT]
    · simp [E, first, hT, mul_div_cancel_left₀ _ hK]
  · funext w; simp [first, ne_empty_of_mem hj]
  · funext w
    have : T ≠ ∅ := fun e => k (by simpa [e, Ctx.ok, ctx] using hG.2.1 [])
    simp [first, this]
theorem first_slack [Nonempty Y] {ψ : S.Basis → ℂ} (h : mass ψ = 1) (ok : Finset J → Prop) (u : ℝ) :
    slack ok u (first (K := K) (Y := Y) ψ) (first ψ) / Fintype.card ((J → K) × Y) = 4 * u ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card ((J → K) × Y) := by exact_mod_cast Fintype.card_pos
  have s (T : Finset J) : sq (first (K := K) (Y := Y) ψ T) = if T = ∅ then (Fintype.card ((J → K) × Y) : ℝ) else 0 := by
    have h' : ∑ b, ‖ψ b‖ ^ 2 = 1 := h
    by_cases e : T = ∅ <;> simp only [sq, first, e, if_true, if_false, h'] <;> simp
  have n : nn (first (J := J) (K := K) (Y := Y) ψ) ^ 2 = Fintype.card ((J → K) × Y) := by
    rw [nn, fn_eq, wn_sq (ite_nonneg' _)]; simp only [s]; simp
  have x : spr (first (J := J) (K := K) (Y := Y) ψ) = 0 := by
    rw [spr, sum_eq_zero fun T _ => by rw [s]; by_cases e : T = ∅ <;> simp [e], Real.sqrt_zero]
  have e : fn ok (first (K := K) (Y := Y) ψ - first ψ) = 0 := by simp [fn, sq]
  rw [slack, poly, x, e, div_eq_iff hM.ne', ← n]; ring
theorem atZ_of (ot : Orth) (ad : Address) (kp : Keeps) (tw : Twinned) : AtZ := by
  intro Q α Z Y J K C R S _ _ _ _ _ G z o t ψ q d h win hG hψ hc P
  have ok : (ctx G [] fun _ => True).Ok := ⟨fun Θ Θ' => hG.2.2.1 [] Θ Θ', fun _ _ _ _ => Iff.rfl⟩
  have g := first_good (Y := Y) hG ψ
  have sm : ∑ T, first (J := J) (K := K) (Y := Y) ψ T = fun _ => ψ := by funext w; simp [Finset.sum_apply, first]
  have B (b w) := bound (z := z) ot ad kp hG b w t q d h [] _ _ _ _ hc ok g.1 g le_rfl
  have T (w) := twin (z := z) kp tw hG w t q d h [] _ _ _ _ hc ok ok (fun _ _ _ _ => Iff.rfl) g g g.2.2.2
  have fin (w) : ideal G z o false w t (first ψ) (fun _ => True) [] ≠ ⊤ := by
    have a := bound (z := z) ot ad kp hG false (fun _ _ => False) t q d h [] _ 0 _ _ hc ok
      ⟨fun T j _ => by funext w b; simp [E], fun _ _ _ _ => rfl⟩ g le_rfl
    have z0 : ∑ T : Finset J, (0 : Fam J K Y S.Basis) T = (0 : St J K Y S) := by simp
    rw [z0, real_zero, real_zero, ideal_false, zero_add, zero_add, zero_add] at a
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ideal_mono false (fun _ _ _ => not_false) t _ _ _).trans a)
  have b₁ := B true win
  have b₀ := B false fun a xs => ¬ win a xs
  simp only [not_not] at b₀
  rw [sm, first_slack hψ] at b₁ b₀
  rw [T, T] at b₁
  have e : ENNReal.ofReal (32 * (√(d * q) + h) ^ 2 / Fintype.card K) =
      .ofReal (4 * bud K q d h ^ 2) + .ofReal (4 * bud K q d h ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; unfold bud; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [e]
  have s := add_le_add b₁ b₀
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨fin win, fin fun a xs => ¬ win a xs⟩)).1 ?_
  refine le_of_eq_of_le ?_ (s.trans_eq ?_) <;> simp only [P] <;> ring
end Quantum.Opened
