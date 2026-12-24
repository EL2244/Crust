import LowerBounds.Joint.Proof.Product

/-! # The Hoeffding parts, the order lemma and the bound at degree `D` -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Var

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] {w : ∀ i, X i → ℝ}

noncomputable def hoef (w : ∀ i, X i → ℝ) (U : Finset ι) (Φ : (∀ i, X i) → ℝ) : (∀ i, X i) → ℝ :=
  comp (avg w) (univ : Finset ι).toList U Φ

def Order (w : ∀ i, X i → ℝ) (D : ℕ) (Φ : (∀ i, X i) → ℝ) : Prop := ∀ U : Finset ι, D < U.card → hoef w U Φ = 0

theorem pow_all : ((univ : Finset ι).toList.toFinset).powerset = univ := by simp

theorem hoef_sum (Φ : (∀ i, X i) → ℝ) : ∑ U, hoef w U Φ = Φ := by
  rw [← pow_all]; exact comp_total _ (nodup_toList _) Φ

theorem hoef_orth (hw : IsDist w) (U U' : Finset ι) (hne : U ≠ U') (Φ Ψ : (∀ i, X i) → ℝ) :
    ∑ ω, pw w ω * (hoef w U Φ ω * hoef w U' Ψ ω) = 0 := by
  refine comp_orth (proj_avg hw) _ U U' ?_ Φ Ψ
  by_contra hc; push Not at hc
  exact hne (by ext i; exact hc i (by simp))

theorem hoef_norm (hw : IsDist w) (Φ : (∀ i, X i) → ℝ) : ∑ U, ∑ ω, pw w ω * hoef w U Φ ω ^ 2 = ∑ ω, pw w ω * Φ ω ^ 2 := by
  have := comp_norm (proj_avg hw) _ (nodup_toList (univ : Finset ι)) Φ
  rw [pow_all] at this; simp only [form_sq] at this; exact this

theorem Order_of_OrderLe (hw : IsDist w) (D : ℕ) (Φ : (∀ i, X i) → ℝ) (h : OrderLe (avg w) univ D Φ) : Order w D Φ := by
  intro U hU
  refine comp_zero_of_app (proj_avg hw) _ U Φ ?_
  set m := (univ : Finset ι).toList.filter (· ∈ U)
  have hm : m.Nodup := (nodup_toList _).filter _
  have hl : m.length = U.card := by rw [← List.toFinset_card_of_nodup hm]; congr 1; ext i; simp [m]
  rw [← List.take_append_drop (D + 1) m, app_append,
    h _ (hm.sublist (List.take_sublist _ _)) (fun _ _ => mem_univ _) (by rw [List.length_take]; omega), app_zero]

theorem condVar_eq (hw : IsDist w) (h : ι) (Φ : (∀ i, X i) → ℝ) :
    condVar (pw w) (others h) Φ = form w (Φ - avg w h Φ) (Φ - avg w h Φ) := by
  refine le_antisymm ((condVar_le _ (pw_nonneg hw) _ _ (avg w h Φ) fun ω ω' e => ?_).trans (le_of_eq ?_)) ?_
  · rw [eq_update_of_others e, avg_indep]
  · rw [form_sq]; rfl
  · set g := condMean (pw w) (others h) Φ
    have hg : avg w h g = g := avg_of_indep hw h g fun ω x => by
      have : others h (Function.update ω h x) = others h ω := funext fun i => by
        simp only [others]; rw [Function.update_of_ne i.2]
      show condMean (pw w) (others h) Φ (Function.update ω h x) = condMean (pw w) (others h) Φ ω
      unfold condMean; rw [this]
    have p := (proj_avg hw).pyth h (Φ - g)
    have e1 : avg w h (Φ - g) = avg w h Φ - g := by rw [map_sub, hg]
    have e2 : Φ - g - (avg w h Φ - g) = Φ - avg w h Φ := by abel
    rw [e1, e2] at p
    have q := (proj_avg hw).pos (avg w h Φ - g)
    have e : condVar (pw w) (others h) Φ = form w (Φ - g) (Φ - g) := by rw [form_sq]; rfl
    linarith

theorem order_eq (hw : IsDist w) (Φ : (∀ i, X i) → ℝ) :
    ∑ h, condVar (pw w) (others h) Φ = ∑ U : Finset ι, (U.card : ℝ) * ∑ ω, pw w ω * hoef w U Φ ω ^ 2 := by
  have := comp_order (proj_avg hw) _ (nodup_toList (univ : Finset ι)) Φ
  rw [pow_all, toList_toFinset] at this
  rw [sum_congr rfl fun h _ => condVar_eq hw h Φ, this]
  simp only [form_sq]; rfl

theorem hoef_const (hw : IsDist w) (c : ℝ) (U : Finset ι) (hU : 0 < U.card) (Φ : (∀ i, X i) → ℝ) :
    hoef w U (Φ - fun _ => c) = hoef w U Φ := by
  have : Order w 0 (fun _ => c) := Order_of_OrderLe hw 0 _ fun m _ _ hl => by
    cases m with
    | nil => simp at hl
    | cons i m => simp [app, avg_of_indep hw i (fun _ => c) (fun _ _ => rfl), app_zero]
  have z := this U hU
  unfold hoef at z ⊢; rw [comp_sub, z, sub_zero]

theorem order (hw : IsDist w) (D : ℕ) (Φ : (∀ i, X i) → ℝ) (hΦ : Order w D Φ) (c : ℝ) :
    ∑ h, condVar (pw w) (others h) Φ = ∑ U : Finset ι, (U.card : ℝ) * ∑ ω, pw w ω * hoef w U Φ ω ^ 2 ∧
    ∑ U : Finset ι, (U.card : ℝ) * ∑ ω, pw w ω * hoef w U Φ ω ^ 2 ≤ D * ∑ ω, pw w ω * (Φ ω - c) ^ 2 := by
  refine ⟨order_eq hw Φ, ?_⟩
  have := hoef_norm hw (Φ - fun _ => c)
  rw [show (∑ ω, pw w ω * (Φ ω - c) ^ 2) = ∑ ω, pw w ω * (Φ - fun _ => c : (∀ i, X i) → ℝ) ω ^ 2 from rfl, ← this, mul_sum]
  refine sum_le_sum fun U _ => ?_
  have n0 : 0 ≤ ∑ ω, pw w ω * hoef w U (Φ - fun _ => c) ω ^ 2 :=
    sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hw ω) (sq_nonneg _)
  rcases Nat.eq_zero_or_pos U.card with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
  · rw [← hoef_const hw c U h0]
    by_cases hD : D < U.card
    · rw [hoef_const hw c U h0, hΦ U hD]; simp
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hD) n0


theorem degree_bound (hw : IsDist w) {α : Type*} [Fintype α] (D : ℕ) (Q a wd E0 : ℝ) (Y η : (∀ i, X i) → ℝ)
    (hI : ∀ ω, a ≤ Y ω ∧ Y ω ≤ a + wd) (hη : ∀ ω, |η ω| ≤ E0)
    (e : α → Finset ι) (he : ∀ t, (e t).card ≤ D) (f : α → (∀ i, X i) → ℝ)
    (hf : ∀ t, ∀ i ∉ e t, ∀ ω x, f t (Function.update ω i x) = f t ω)
    (k : (∀ i, X i) → ℤ) (hY : ∀ ω, Y ω = ∑ t, f t ω + η ω + Q * k ω) (hq : 2 ^ D * (wd + 2 * E0) < Q) (c : ℝ) :
    ∑ h, condVar (pw w) (others h) Y ≤ D * ∑ ω, pw w ω * (Y ω - c) ^ 2 + Fintype.card ι * E0 ^ 2 := by
  have hO : Order w D (Y - η) := Order_of_OrderLe hw D _ (no_wrap hw D Q (a - E0) (wd + 2 * E0) (Y - η)
    (fun ω => by have := hI ω; have := abs_le.1 (hη ω); simp only [Pi.sub_apply]; constructor <;> linarith)
    e he f hf k (fun ω => by simp only [Pi.sub_apply, hY ω]; ring) hq)
  have hhi : ∀ U : Finset ι, D < U.card → hoef w U Y = hoef w U η := fun U hU => by
    have := hO U hU
    unfold hoef at this ⊢; rw [comp_sub, sub_eq_zero] at this; exact this
  have n0 : ∀ (U : Finset ι) (Φ : (∀ i, X i) → ℝ), 0 ≤ ∑ ω, pw w ω * hoef w U Φ ω ^ 2 := fun U Φ =>
    sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hw ω) (sq_nonneg _)
  have hηn : ∑ ω, pw w ω * η ω ^ 2 ≤ E0 ^ 2 := by
    calc _ ≤ ∑ ω, pw w ω * E0 ^ 2 := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη ω) 2) (pw_nonneg hw ω)
      _ = E0 ^ 2 := by rw [← sum_mul, pw_sum hw, one_mul]
  have term : ∀ U : Finset ι, (U.card : ℝ) * ∑ ω, pw w ω * hoef w U Y ω ^ 2 ≤
      D * ∑ ω, pw w ω * hoef w U (Y - fun _ => c) ω ^ 2 + Fintype.card ι * ∑ ω, pw w ω * hoef w U η ω ^ 2 := fun U => by
    have a1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (n0 U (Y - fun _ => c))
    have a2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (n0 U η)
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; linarith
    by_cases hD : D < U.card
    · rw [hhi U hD]
      have := mul_le_mul_of_nonneg_right (show (U.card : ℝ) ≤ Fintype.card ι by exact_mod_cast card_le_univ U) (n0 U η)
      linarith
    · rw [← hoef_const hw c U h0 Y]
      have := mul_le_mul_of_nonneg_right (show (U.card : ℝ) ≤ D by exact_mod_cast not_lt.1 hD) (n0 U (Y - fun _ => c))
      linarith
  rw [order_eq hw]
  refine (sum_le_sum fun U _ => term U).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hoef_norm hw, hoef_norm hw]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hηn (Nat.cast_nonneg _))

theorem mean_avg (hw : IsDist w) (h : ι) (f : (∀ i, X i) → ℝ) :
    ∑ ω, pw w ω * f ω = ∑ ω, pw w ω * avg w h f ω := by
  have e := (proj_avg hw).adj h f (fun _ => 1)
  rw [avg_of_indep hw h (fun _ => 1) (fun _ _ => rfl)] at e
  simpa [form_apply] using e.symm


theorem dist_nonempty {ι : Type*} {X : ι → Type*} [∀ i, Fintype (X i)] {w : ∀ i, X i → ℝ}
    (h : ∀ i, ∑ x, w i x = 1) (i : ι) : Nonempty (X i) := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  have := h i
  simp at this

theorem order_bound_avg {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ} (hw : IsDist w) (D : ℕ) (Φ : (∀ i, X i) → ℝ)
    (hΦ : OrderLe (avg w) univ D Φ) (c : ℝ) :
    ∑ h, ∑ ω, pw w ω * (Φ ω - avg w h Φ ω) ^ 2 ≤ D * ∑ ω, pw w ω * (Φ ω - c) ^ 2 := by
  have P := proj_avg hw
  have hc : ∀ i, avg w i (fun _ => c) = fun _ => c := fun i => avg_of_indep hw i _ (fun _ _ => rfl)
  have h2 : OrderLe (avg w) univ D (Φ - fun _ => c) := by
    intro m hm hs hl
    rw [app_sub, hΦ m hm hs hl]
    cases m with
    | nil => simp at hl
    | cons i m => simp [app, hc, app_zero]
  have := P.sum_le univ D _ h2
  rw [form_sq] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) this
  rw [form_sq]; simp only [map_sub, hc, Pi.sub_apply]
  exact Finset.sum_congr rfl fun ω _ => by ring


end LowerBounds.Joint.Var

namespace LowerBounds.Joint
open Var
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (P : Inputs X)

theorem Inputs.isDist : IsDist P.p := ⟨P.nonneg, P.sum_one⟩

theorem Inputs.wt_nonneg (ω) : 0 ≤ P.wt ω := pw_nonneg P.isDist ω

theorem Inputs.wt_sum : ∑ ω, P.wt ω = 1 := pw_sum P.isDist

theorem Inputs.part_eq (U : Finset ι) (f : (∀ i, X i) → ℝ) : P.part U f = hoef P.p U f := by
  unfold Inputs.part hoef
  generalize (univ : Finset ι).toList = l
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, comp]
    rw [ih]; split_ifs <;> rfl

theorem Inputs.hidden_eq (f : (∀ i, X i) → ℝ) (h : ι) : P.hiddenVar f h = condVar (pw P.p) (others h) f := by
  rw [condVar_eq P.isDist, form_sq]; rfl

/-- A congruence to terms of low degree, in the form that `no_wrap` takes. -/
theorem CongDeg.terms {q : ℝ} {D : ℕ} {Y : (∀ i, X i) → ℝ} (h : CongDeg id q D Y) :
    ∃ (φ : {e : Finset ι // e.card ≤ D} → (∀ i, X i) → ℝ) (k : (∀ i, X i) → ℤ),
      (∀ t, ∀ i ∉ t.1, ∀ ω x, φ t (Function.update ω i x) = φ t ω) ∧ ∀ ω, Y ω = ∑ t, φ t ω + q * k ω := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  choose k hk using h3
  refine ⟨fun t => φ t.1, k, fun t i hi ω x => h1 _ _ _ fun j hj => ?_, fun ω => ?_⟩
  · exact Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
  · rw [hk, ← Finset.sum_subtype (univ.filter fun e : Finset ι => e.card ≤ D) (by simp) (fun e => φ e ω),
      sum_filter_of_ne]
    intro e _ hne
    by_contra hc
    exact hne (by rw [h2 e (not_le.1 hc)]; rfl)

theorem orderLe_of_cong {w : ∀ i, X i → ℝ} (hw : IsDist w) {q W : ℝ} {D : ℕ} {Y : (∀ i, X i) → ℝ} (hW : Width W Y)
    (h : CongDeg id q D Y) (hq : 2 ^ D * W < q) : OrderLe (avg w) univ D Y := by
  obtain ⟨a, ha⟩ := hW
  obtain ⟨φ, k, h1, h2⟩ := h.terms
  exact no_wrap hw D q a W Y ha (fun t : {e : Finset ι // e.card ≤ D} => t.1) (fun t => t.2) φ h1 k h2 hq

theorem claimOrder : ClaimOrder := by
  intro ι _ _ X _ P f
  simp only [P.part_eq, P.hidden_eq, Inputs.OrderLe]
  refine ⟨hoef_sum f, fun U U' h => hoef_orth P.isDist U U' h f f, order_eq P.isDist f, fun D hD => ?_⟩
  have := order P.isDist D f hD (P.mean f)
  exact this.1.le.trans this.2

theorem claimNoWrap : ClaimNoWrap := by
  intro ι _ _ X _ P q W D Y hW h hq U hU
  rw [P.part_eq]
  exact Order_of_OrderLe P.isDist D Y (orderLe_of_cong P.isDist hW h hq) U hU

theorem claimDegree : ClaimDegree := by
  intro ι _ _ X _ P q W E₀ D Y η hW hη h hq
  obtain ⟨a, ha⟩ := hW
  obtain ⟨φ, k, h1, h2⟩ := h.terms
  simp only [P.hidden_eq]
  exact degree_bound P.isDist D q a W E₀ Y η ha hη (fun t : {e : Finset ι // e.card ≤ D} => t.1) (fun t => t.2) φ h1 k
    (fun ω => by have := h2 ω; simp only [Pi.sub_apply] at this; linarith) hq (P.mean Y)

end LowerBounds.Joint
