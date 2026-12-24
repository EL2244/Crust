import Seed.Proof.Tree
/-! General lemmas on trees for the search game. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α β : Type} {R : Q → Type}

theorem sum_le_of_swaps {rep ideal : Rep Ω Q R} {E E' : α → Ω → List Q → Prop} (Φ : α → List Q → Ω → Ω)
    (hΦ : ∀ a xs, Function.Injective (Φ a xs))
    (h : ∀ a xs ω, E a ω xs → E' a (Φ a xs ω) xs ∧ ∀ x ys, x :: ys <:+ xs → ideal (Φ a xs ω) ys x = rep ω ys x)
    (p : Prog Q R α) (xs : List Q) (A B : Finset Ω) (hAB : ∀ a zs, xs <:+ zs → ∀ ω ∈ A, E a ω zs → Φ a zs ω ∈ B) :
    ∑ ω ∈ A, val (rep ω) (fun a ys => if E a ω ys then 1 else 0) p xs ≤
      ∑ ω ∈ B, val (ideal ω) (fun a ys => if E' a ω ys then 1 else 0) p xs := by
  induction p generalizing xs A B with
  | ret a =>
    simp only [val, Finset.sum_boole, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (Φ a xs) (fun ω hω => ?_) (hΦ a xs).injOn
    have hω := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hAB a xs List.suffix_rfl ω hω.1 hω.2, (h a xs ω hω.2).1⟩)
  | draw q k ih =>
    simp only [val]
    rw [sum_draw, sum_draw]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs A B hAB
  | ask x k ih =>
    simp only [val]
    let t := A.image (fun ω => rep ω xs x) ∪ B.image fun ω => ideal ω xs x
    rw [sum_by_reply A (fun ω => rep ω xs x) t (fun ω hω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (rep ω) (fun a ys => if E a ω ys then 1 else 0) (k y) (x :: xs),
      sum_by_reply B (fun ω => ideal ω xs x) t (fun ω hω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (ideal ω) (fun a ys => if E' a ω ys then 1 else 0) (k y) (x :: xs)]
    refine Finset.sum_le_sum fun y _ => ih y (x :: xs) _ _ fun a zs hzs ω hω hg => ?_
    have hω := Finset.mem_filter.1 hω
    exact Finset.mem_filter.2 ⟨hAB a zs ((List.suffix_cons x xs).trans hzs) ω hω.1 hg,
      ((h a zs ω hg).2 x xs hzs).trans hω.2⟩

theorem val_bind (rep : List Q → (x : Q) → R x) (g : β → List Q → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (xs : List Q) :
    val rep g (p.bind f) xs = val rep (fun a ys => val rep g (f a) ys) p xs := by
  induction p generalizing xs with
  | ret a => rfl
  | draw q k ih => simp only [Prog.bind, val, ih]
  | ask x k ih => exact ih _ _
theorem val_calls (rep : List Q → (x : Q) → R x) (o : Q → Bool) {g g' : α → List Q → ℝ≥0∞} (p : Prog Q R α) (n : ℕ)
    (hn : p.Calls o n) (xs : List Q) (h : ∀ a ys, ys.countP o ≤ xs.countP o + n → g a ys ≤ g' a ys) :
    val rep g p xs ≤ val rep g' p xs := by
  induction p generalizing xs n with
  | ret a => exact h a xs (by omega)
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b n (hn b) xs h
  | ask x k ih =>
    refine ih _ _ (hn.2 _) (x :: xs) fun a ys hy => h a ys ?_
    have := hn.1
    rw [List.countP_cons] at hy
    cases e : o x <;> simp [e] at hy this <;> omega
theorem calls_snoc (o : Q → Bool) (p : Prog Q R α) (n : ℕ) (hn : p.Calls o n) (u : α → Q) :
    (p.bind fun a => .ask (u a) fun _ => .ret a).Calls o (n + 1) := by
  induction p generalizing n with
  | ret a => exact ⟨by cases o (u a) <;> simp, fun _ => trivial⟩
  | draw q k ih => exact fun b => ih b n (hn b)
  | ask x k ih =>
    have := hn.1
    refine ⟨by omega, fun r => ?_⟩
    rw [show n + 1 - (o x).toNat = n - (o x).toNat + 1 by omega]
    exact ih r _ (hn.2 r)

variable [Fintype Ω] [Nonempty Ω]
/-- A one-to-one map for each result and path, from the draws of an event to draws of another game with its event. -/
theorem le_of_swaps {rep ideal : Rep Ω Q R} {E E' : α → Ω → List Q → Prop} (Φ : α → List Q → Ω → Ω)
    (hΦ : ∀ a xs, Function.Injective (Φ a xs))
    (h : ∀ a xs ω, E a ω xs → E' a (Φ a xs ω) xs ∧ ∀ x ys, x :: ys <:+ xs → ideal (Φ a xs ω) ys x = rep ω ys x)
    (𝒜 : Prog Q R α) : prob rep 𝒜 E ≤ prob ideal 𝒜 E' :=
  ENNReal.div_le_div_right (sum_le_of_swaps Φ hΦ h 𝒜 [] univ univ fun _ _ _ _ _ _ => mem_univ _) _
theorem prob_mono_calls (rep : Rep Ω Q R) (o : Q → Bool) (𝒜 : Prog Q R α) (n : ℕ) (hn : 𝒜.Calls o n)
    {E E' : α → Ω → List Q → Prop} (h : ∀ a ω xs, xs.countP o ≤ n → E a ω xs → E' a ω xs) :
    prob rep 𝒜 E ≤ prob rep 𝒜 E' := by
  refine ENNReal.div_le_div_right (sum_le_sum fun ω _ => val_calls _ o 𝒜 n hn [] fun a ys hy => ?_) _
  by_cases hE : E a ω ys
  · simp [hE, h a ω ys (by simpa using hy) hE]
  · simp [hE]
theorem prob_snoc (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (u : α → Q) (G : Ω → List Q → Prop) :
    prob rep 𝒜 (fun a ω xs => G ω (u a :: xs)) = prob rep (𝒜.bind fun a => .ask (u a) fun _ => .ret a) fun _ ω xs => G ω xs := by
  unfold prob
  simp only [val_bind, val]
theorem prob_draws (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (P : Ω → Prop) :
    (prob rep 𝒜 fun _ ω _ => P ω).toReal = share P := by
  unfold prob share
  simp only [val_const, sum_boole, ENNReal.toReal_div, ENNReal.toReal_natCast]
theorem prob_union_le {ι : Type} (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : ι → α → Ω → List Q → Prop) (s : Finset ι) :
    prob rep 𝒜 (fun a ω xs => ∃ i ∈ s, E i a ω xs) ≤ ∑ i ∈ s, prob rep 𝒜 (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [prob, val_const]
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans (prob_mono _ _ fun a ω xs h => ?_) ((prob_or_le rep 𝒜 (E i) _).trans (by gcongr))
    simpa using h
theorem share_snd {Y : Type} [Fintype Y] (P : Y → Prop) : share (fun z : Ω × Y => P z.2) = share P := by
  unfold share
  have : (univ.filter fun z : Ω × Y => P z.2) = univ ×ˢ univ.filter P := by ext; simp
  rw [show (@filter _ (fun z : Ω × Y => P z.2) _ univ) = univ ×ˢ univ.filter P by convert this, card_product, card_univ,
    Fintype.card_prod]
  push_cast
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
end Seed.Tree
