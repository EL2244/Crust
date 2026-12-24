import Sylvanite.Proof.Math.Oracle.Bets
/-!
Tweaking a random function: with `k` secret and uniform, `(h, a) ↦ f (a + h · k)` looks like a
random function of the pair `(h, a)`.
-/
open scoped ENNReal
namespace Sylvanite.Tweak
open PMF Privacy Bets Matrix

variable {F M : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype M] [Nonempty M] {e : ℕ}

abbrev Pt (F : Type) (e : ℕ) := (Fin e → F) × F

def shift (k : Fin e → F) (p : Pt F e) : F := p.2 + p.1 ⬝ᵥ k

theorem Pr_single {α} [Fintype α] [Nonempty α] (E : α → Prop)
    (h : ∀ a b, E a → E b → a = b) : Pr (uniformOfFintype α) E ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  by_cases hE : ∃ a, E a
  · obtain ⟨a, ha⟩ := hE
    rw [Pr_eq_tsum, tsum_eq_single a fun b hb => if_neg fun hb' => hb (h b a hb' ha)]
    simp [ha]
  · rw [Pr_eq_tsum]; simp [not_exists.1 hE]

theorem Pr_collide {p p' : Pt F e} (h : p ≠ p') :
    Pr (uniformOfFintype (Fin e → F)) (fun k => shift k p = shift k p')
      ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  by_cases h1 : p.1 = p'.1
  · refine (Pr_mono _ fun k _ hk => ?_).trans ((Pr_false _).trans_le zero_le)
    exact h (Prod.ext h1 (by simpa [shift, h1] using hk))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
  refine Pr_uniform_le_of_update (M := fun _ => F) j _ fun k => Pr_single _ fun a b ha hb => ?_
  have u : ∀ (x : Fin e → F) a, x ⬝ᵥ Function.update k j a = x ⬝ᵥ k + x j * (a - k j) := by
    intro x a
    have : Function.update k j a = k + Pi.single j (a - k j) := by
      funext i; by_cases hi : i = j <;> simp [hi]
    rw [this, dotProduct_add, dotProduct_single]
  simp only [shift, u] at ha hb
  exact mul_left_cancel₀ (sub_ne_zero.2 hj) (by linear_combination ha - hb)

theorem Pr_not_injOn (S : Finset (Pt F e)) :
    Pr (uniformOfFintype (Fin e → F)) (fun k => ¬ Set.InjOn (shift k) S)
      ≤ S.card.choose 2 / (Fintype.card F : ℝ≥0∞) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have h1 : ∀ k, ¬ Set.InjOn (shift k) (insert p S : Finset _) →
        ¬ Set.InjOn (shift k) S ∨ ∃ x : S, shift k p = shift k x := fun k h => by
      by_contra hc
      push Not at hc
      refine h ?_
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using hp)]
      exact ⟨hc.1, fun ⟨x, hx, hx'⟩ => hc.2 ⟨x, hx⟩ hx'.symm⟩
    refine (Pr_mono _ fun k _ => h1 k).trans ((Pr_or _ _ _).trans ?_)
    refine (add_le_add ih ((Pr_exists_le _ _).trans (Finset.sum_le_sum fun x _ =>
      Pr_collide (p := p) (p' := x.1) fun h => hp (h ▸ x.2)))).trans (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hp, Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add,
      ENNReal.add_div, add_comm]
    simp [div_eq_mul_inv]

open Classical in
theorem aux {α} {c : Comp (Pt F e) (fun _ => M) α} {n : ℕ} (hc : c.QBound n) (E : α → Prop)
    (S : Finset (Pt F e)) (g : Pt F e → M) (f₀ : (Fin e → F) → F → M)
    (hf : ∀ k, Set.InjOn (shift k) S → ∀ p ∈ S, f₀ k (shift k p) = g p) :
    Ex (uniformOfFintype (Pt F e → M)) (fun G => Pr (c.eval (S.piecewise g G)) E)
      ≤ Ex (uniformOfFintype (Fin e → F)) (fun k => if Set.InjOn (shift k) S then
          Ex (uniformOfFintype (F → M)) fun f =>
            Pr (c.eval fun p => (S.image (shift k)).piecewise (f₀ k) f (shift k p)) E else 0)
        + (S.card + n).choose 2 / (Fintype.card F : ℝ≥0∞) := by
  induction hc generalizing S g f₀ with
  | pure a n =>
    simp only [Comp.eval, Ex_const, Pr_pure]
    split_ifs with hE
    · refine (Pr_add_not (uniformOfFintype (Fin e → F))
        fun k => Set.InjOn (shift k) S).symm.trans_le (add_le_add (le_of_eq ?_) ?_)
      · rw [Pr_eq_Ex]; congr!
      · refine (Pr_not_injOn S).trans ?_
        gcongr
        omega
    · exact zero_le
  | sample p k n _ ih =>
    simp only [Comp.eval, Pr_bind_Ex]
    rw [Ex_comm]
    refine (Ex_mono _ fun b _ => ih b S g f₀ hf).trans (le_of_eq ?_)
    rw [Ex_add, Ex_const, Ex_comm]
    congr 2; funext k'
    split_ifs
    · exact Ex_comm ..
    · exact Ex_const ..
  | query p k n _ ih =>
    simp only [Comp.eval]
    by_cases hp : p ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hp]
      refine (ih (g p) S g f₀ hf).trans (add_le_add (le_of_eq ?_) ?_)
      · congr 1; funext k'
        split_ifs with h
        · simp only [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_image_of_mem _ hp), hf k' h p hp]
        · rfl
      · gcongr
        omega
    · have e1 : ∀ {I : Type} [DecidableEq I] (S : Finset I) (g G : I → M) i v, i ∉ S →
          S.piecewise g (Function.update G i v)
            = (insert i S).piecewise (Function.update g i v) G := by
        intro I _ S g G i v hi
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · by_cases hS : j ∈ S <;> simp [hj, hS]
      have hins : ∀ k', Set.InjOn (shift k') (insert p S : Finset _) →
          Set.InjOn (shift k') S ∧ shift k' p ∉ S.image (shift k') := fun k' h => by
        rw [Finset.coe_insert, Set.injOn_insert (by simpa using hp)] at h
        exact ⟨h.1, by simpa using h.2⟩
      refine (Ex_uniform_update (M := fun _ => M) p _).trans_le ?_
      refine (Ex_mono _ fun v _ => le_of_eq_of_le ?_ (ih v (insert p S) (Function.update g p v)
        (fun k' => Function.update (f₀ k') (shift k' p) v) fun k' h x hx => ?_)).trans ?_
      · simp [e1 S g _ p v hp]
      · rcases Finset.mem_insert.1 hx with rfl | hx'
        · simp
        · have h1 : x ≠ p := fun e => hp (e ▸ hx')
          have h2 : shift k' x ≠ shift k' p := fun e =>
            (hins k' h).2 (e ▸ Finset.mem_image_of_mem _ hx')
          simp [h1, h2, hf k' (hins k' h).1 x hx']
      · rw [Ex_add, Ex_const, Ex_comm, Finset.card_insert_of_notMem hp, add_assoc]
        gcongr
        refine Ex_mono _ fun k' _ => ?_
        by_cases h : Set.InjOn (shift k') (insert p S : Finset _)
        · simp only [if_pos h, if_pos (hins k' h).1]
          refine le_of_eq (Eq.trans ?_ (Ex_uniform_update (M := fun _ => M) (shift k' p) _).symm)
          congr 1; funext v; congr 1; funext f
          simp [e1 _ _ _ _ v (hins k' h).2, Finset.image_insert]
        · simp only [if_neg h, Ex_const]; exact zero_le

/-- **Tweak lemma.** -/
theorem tweak {α} {c : Comp (Pt F e) (fun _ => M) α} {T : ℕ} (hc : c.QBound T) :
    Close (T.choose 2 / (Fintype.card F : ℝ≥0∞))
      ((uniformOfFintype (Fin e → F)).bind fun k => (uniformOfFintype (F → M)).bind fun f =>
        c.eval fun p => f (p.2 + p.1 ⬝ᵥ k))
      ((uniformOfFintype (Pt F e → M)).bind fun G => c.eval G) := by
  refine (Close.of_le fun E => ?_).symm
  have h := aux hc E ∅ (fun _ => Classical.arbitrary _) (fun _ _ => Classical.arbitrary _) (by simp)
  simp only [Pr_bind_Ex]
  simpa [shift, Finset.piecewise] using h

theorem tweak_sq {α} {c : Comp (Pt F e) (fun _ => M) α} {T : ℕ} (hc : c.QBound T) :
    Close (T ^ 2 / (2 * Fintype.card F : ℝ≥0∞))
      ((uniformOfFintype (Fin e → F)).bind fun k => (uniformOfFintype (F → M)).bind fun f =>
        c.eval fun p => f (p.2 + p.1 ⬝ᵥ k))
      ((uniformOfFintype (Pt F e → M)).bind fun G => c.eval G) := by
  refine (tweak hc).mono ?_
  have h : 2 * T.choose 2 ≤ T ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [← ENNReal.mul_div_mul_left _ _ (c := 2) (by simp) (by simp)]
  gcongr
  exact_mod_cast h

end Sylvanite.Tweak
