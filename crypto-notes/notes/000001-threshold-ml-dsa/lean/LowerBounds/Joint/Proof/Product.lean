import LowerBounds.Joint.Statement.Nonce
import LowerBounds.Joint.Proof.Proj

/-! # Product spaces: averaging operators, the order bound and the no-wrap lemma

The averages `avg w i` over one input are commuting orthogonal projections for the form `E[f g]`. Mixed differences of
a short value that is congruent to terms of low degree vanish, so its parts of high order vanish. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Var

section Cond
variable {Ω : Type*} [Fintype Ω] {T : Type*}

/-- The conditional mean is the best estimate that is a function of `π`. -/
theorem condVar_le (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω) (π : Ω → T) (f g : Ω → ℝ)
    (hg : ∀ ω ω', π ω = π ω' → g ω = g ω') :
    condVar W π f ≤ ∑ ω, W ω * (f ω - g ω) ^ 2 := by
  classical
  set c := condMean W π f with hc
  have hcc : ∀ ω ω', π ω = π ω' → c ω = c ω' := by
    intro ω ω' h; simp only [hc, condMean, h]
  have cross : ∑ ω, W ω * (f ω - c ω) * (c ω - g ω) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image π) (g := π)
      (fun x _ => mem_image_of_mem _ (mem_univ x))]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨ω0, -, rfl⟩ := mem_image.1 ht
    have e : ∀ ω ∈ univ.filter (fun ω => π ω = π ω0), W ω * (f ω - c ω) * (c ω - g ω) =
        (c ω0 - g ω0) * (W ω * f ω) - (c ω0 - g ω0) * c ω0 * W ω := by
      intro ω hω
      have := (mem_filter.1 hω).2
      rw [hcc _ _ this, hg _ _ this]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    by_cases hz : ∑ ω ∈ univ.filter (fun ω => π ω = π ω0), W ω = 0
    · have : ∀ ω ∈ univ.filter (fun ω => π ω = π ω0), W ω * f ω = 0 := by
        intro ω hω
        rw [(Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hW x)).1 hz ω hω, zero_mul]
      rw [Finset.sum_eq_zero this, hz]; ring
    · have : c ω0 * ∑ ω ∈ univ.filter (fun ω => π ω = π ω0), W ω =
          ∑ ω ∈ univ.filter (fun ω => π ω = π ω0), W ω * f ω := by
        simp only [hc, condMean]
        exact div_mul_cancel₀ _ (by convert hz)
      rw [mul_assoc, this]; ring
  have e : ∀ ω, W ω * (f ω - g ω) ^ 2 = W ω * (f ω - c ω) ^ 2 +
      2 * (W ω * (f ω - c ω) * (c ω - g ω)) + W ω * (c ω - g ω) ^ 2 := by intro ω; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, cross]
  have : 0 ≤ ∑ ω, W ω * (c ω - g ω) ^ 2 := Finset.sum_nonneg fun ω _ => mul_nonneg (hW ω) (sq_nonneg _)
  unfold condVar; linarith

end Cond

section Prod
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

structure IsDist (w : ∀ i, X i → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ w i x
  sum_one : ∀ i, ∑ x, w i x = 1

def pw (w : ∀ i, X i → ℝ) (ω : ∀ i, X i) : ℝ := ∏ i, w i (ω i)

theorem pw_nonneg {w : ∀ i, X i → ℝ} (h : IsDist w) (ω) : 0 ≤ pw w ω :=
  Finset.prod_nonneg fun i _ => h.nonneg i _

theorem pw_sum {w : ∀ i, X i → ℝ} (h : IsDist w) : ∑ ω, pw w ω = 1 := by
  unfold pw
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [h.sum_one]

def form (w : ∀ i, X i → ℝ) : ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∑ ω, pw w ω * (f ω * g ω))
    (by intro a b c; simp [← Finset.sum_add_distrib, mul_add, add_mul])
    (by intro a b c; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intro a b c; simp [← Finset.sum_add_distrib, mul_add])
    (by intro a b c; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

theorem form_apply (w : ∀ i, X i → ℝ) (f g) : form w f g = ∑ ω, pw w ω * (f ω * g ω) := rfl

theorem form_sq (w : ∀ i, X i → ℝ) (f) : form w f f = ∑ ω, pw w ω * f ω ^ 2 := by
  simp [form_apply, sq]

def kop (i : ι) (k : X i → X i → ℝ) : ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ) where
  toFun f ω := ∑ x, k (ω i) x * f (Function.update ω i x)
  map_add' f g := by funext ω; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext ω; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem kop_apply (i : ι) (k : X i → X i → ℝ) (f ω) :
    kop i k f ω = ∑ x, k (ω i) x * f (Function.update ω i x) := rfl

theorem pw_update (w : ∀ i, X i → ℝ) (ω) (i : ι) (x : X i) :
    pw w (Function.update ω i x) = w i x * ∏ j ∈ univ.erase i, w j (ω j) := by
  unfold pw
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem pw_eq (w : ∀ i, X i → ℝ) (ω) (i : ι) :
    pw w ω = w i (ω i) * ∏ j ∈ univ.erase i, w j (ω j) := by
  conv_lhs => rw [← Function.update_eq_self i ω]
  exact pw_update w ω i _

theorem kop_adj (w : ∀ i, X i → ℝ) (i : ι) (k : X i → X i → ℝ)
    (rev : ∀ a b, w i a * k a b = w i b * k b a) (f g) :
    form w (kop i k f) g = form w f (kop i k g) := by
  simp only [form_apply, kop_apply, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  let σ : (∀ i, X i) × X i → (∀ i, X i) × X i := fun p => (Function.update p.1 i p.2, p.1 i)
  have hσ : Function.Involutive σ := by
    rintro ⟨ω, x⟩; simp [σ]
  simp only [Finset.univ_product_univ]
  refine Fintype.sum_equiv hσ.toPerm _ _ ?_
  rintro ⟨ω, x⟩
  simp only [Function.Involutive.coe_toPerm, σ, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  rw [pw_update, pw_eq w ω i]
  have := rev (ω i) x
  linear_combination (∏ j ∈ univ.erase i, w j (ω j)) * f (Function.update ω i x) * g ω * this

theorem kop_comm {i j : ι} (hij : i ≠ j) (k : X i → X i → ℝ) (k' : X j → X j → ℝ) (f) :
    kop i k (kop j k' f) = kop j k' (kop i k f) := by
  funext ω
  simp only [kop_apply, Finset.mul_sum, Function.update_of_ne hij, Function.update_of_ne hij.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Function.update_comm hij]; ring

def avg (w : ∀ i, X i → ℝ) (i : ι) : ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ) :=
  kop i (fun _ x => w i x)

theorem avg_apply (w : ∀ i, X i → ℝ) (i f ω) :
    avg w i f ω = ∑ x, w i x * f (Function.update ω i x) := rfl

theorem avg_of_indep {w : ∀ i, X i → ℝ} (h : IsDist w) (i : ι) (f : (∀ i, X i) → ℝ)
    (hf : ∀ ω x, f (Function.update ω i x) = f ω) : avg w i f = f := by
  funext ω; simp [avg_apply, hf, ← Finset.sum_mul, h.sum_one]

theorem avg_indep (w : ∀ i, X i → ℝ) (i : ι) (f) (ω) (x : X i) :
    avg w i f (Function.update ω i x) = avg w i f ω := by
  simp [avg_apply]

theorem proj_avg {w : ∀ i, X i → ℝ} (h : IsDist w) : Proj (form w) (avg w) where
  symm u v := by simp [form_apply, mul_comm]
  pos v := by rw [form_sq]; exact Finset.sum_nonneg fun ω _ => mul_nonneg (pw_nonneg h ω) (sq_nonneg _)
  idem i v := avg_of_indep h i _ (avg_indep w i v)
  comm i j v := by
    by_cases hij : i = j
    · subst hij; rfl
    · exact kop_comm hij _ _ v
  adj i u v := kop_adj w i _ (fun a b => mul_comm _ _) u v

def others (h : ι) (ω : ∀ i, X i) : ∀ i : {i // i ≠ h}, X i := fun i => ω i

theorem eq_update_of_others {h : ι} {ω ω' : ∀ i, X i} (e : others h ω = others h ω') :
    ω' = Function.update ω h (ω' h) := by
  funext i
  by_cases hi : i = h
  · subst hi; simp
  · rw [Function.update_of_ne hi]; exact (congrFun e ⟨i, hi⟩).symm

theorem order_bound {w : ∀ i, X i → ℝ} (hw : IsDist w) (D : ℕ) (Φ : (∀ i, X i) → ℝ)
    (hΦ : OrderLe (avg w) univ D Φ) (c : ℝ) :
    ∑ h, condVar (pw w) (others h) Φ ≤ D * ∑ ω, pw w ω * (Φ ω - c) ^ 2 := by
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
  refine le_trans (Finset.sum_le_sum fun h _ => ?_) this
  refine le_trans (condVar_le _ (pw_nonneg hw) _ _ (avg w h Φ) fun ω ω' e => ?_) (le_of_eq ?_)
  · rw [eq_update_of_others e, avg_indep]
  · rw [form_sq]; simp only [map_sub, hc, Pi.sub_apply]
    exact Finset.sum_congr rfl fun ω _ => by ring

def mdiff : List (Σ i, X i) → ((∀ i, X i) → ℝ) → ((∀ i, X i) → ℝ)
  | [], f => f
  | p :: l, f => mdiff l (fun ω => f ω - f (Function.update ω p.1 p.2))

theorem app_sum {α : Type*} (w : ∀ i, X i → ℝ) (l : List ι) (s : Finset α) (a : α → ℝ)
    (g : α → (∀ i, X i) → ℝ) (hg : ∀ x ∈ s, app (avg w) l (g x) = 0) :
    app (avg w) l (∑ x ∈ s, a x • g x) = 0 := by
  induction l generalizing g with
  | nil => exact Finset.sum_eq_zero fun x hx => by
            have := hg x hx; simp only [app] at this; simp [this]
  | cons i l ih =>
    simp only [app] at hg ⊢
    have : (∑ x ∈ s, a x • g x) - avg w i (∑ x ∈ s, a x • g x) =
        ∑ x ∈ s, a x • (g x - avg w i (g x)) := by
      simp [map_sum, smul_sub, Finset.sum_sub_distrib]
    rw [this]; exact ih _ hg

theorem app_eq_zero_of_mdiff {w : ∀ i, X i → ℝ} (hw : IsDist w) (l : List ι) (f : (∀ i, X i) → ℝ)
    (hf : ∀ ps : List (Σ i, X i), ps.map (·.1) = l → mdiff ps f = 0) : app (avg w) l f = 0 := by
  induction l generalizing f with
  | nil => exact hf [] rfl
  | cons i l ih =>
    simp only [app]
    have : f - avg w i f = ∑ x, w i x • (fun ω => f ω - f (Function.update ω i x)) := by
      funext ω
      simp [avg_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_one]
    rw [this]
    exact app_sum w l _ _ _ fun x _ => ih _ fun ps hps => hf (⟨i, x⟩ :: ps) (by simp [hps])

theorem mdiff_add (ps : List (Σ i, X i)) (f g : (∀ i, X i) → ℝ) :
    mdiff ps (f + g) = mdiff ps f + mdiff ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p l ih =>
    simp only [mdiff]; rw [← ih]; congr 1; funext ω; simp; ring

theorem mdiff_zero (ps : List (Σ i, X i)) : mdiff ps (0 : (∀ i, X i) → ℝ) = 0 := by
  induction ps with
  | nil => rfl
  | cons p l ih => simp only [mdiff]; convert ih using 2; funext ω; simp

theorem mdiff_sum {α : Type*} (ps : List (Σ i, X i)) (s : Finset α) (g : α → (∀ i, X i) → ℝ) :
    mdiff ps (∑ x ∈ s, g x) = ∑ x ∈ s, mdiff ps (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdiff_zero ps
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mdiff_add, ih]

theorem mdiff_indep (ps : List (Σ i, X i)) (i : ι) (hi : i ∈ ps.map (·.1)) (f : (∀ i, X i) → ℝ)
    (hf : ∀ ω x, f (Function.update ω i x) = f ω) : mdiff ps f = 0 := by
  induction ps generalizing f with
  | nil => simp at hi
  | cons p l ih =>
    obtain ⟨j, y⟩ := p
    simp only [mdiff]
    by_cases hj : i = j
    · subst hj
      convert mdiff_zero l using 2; funext ω; simp [hf]
    · refine ih (by simpa [hj] using hi) _ fun ω x => ?_
      rw [hf, Function.update_comm hj, hf]

theorem mdiff_mul_int (Q : ℝ) (ps : List (Σ i, X i)) (k : (∀ i, X i) → ℤ) :
    ∃ k' : (∀ i, X i) → ℤ, mdiff ps (fun ω => Q * k ω) = fun ω => Q * k' ω := by
  induction ps generalizing k with
  | nil => exact ⟨k, rfl⟩
  | cons p l ih =>
    obtain ⟨k', hk⟩ := ih (fun ω => k ω - k (Function.update ω p.1 p.2))
    refine ⟨k', ?_⟩
    simp only [mdiff]; rw [← hk]; congr 1; funext ω; push_cast; ring

theorem mdiff_abs (ps : List (Σ i, X i)) (f : (∀ i, X i) → ℝ) (M : ℝ) (hf : ∀ ω, |f ω| ≤ M) (ω) :
    |mdiff ps f ω| ≤ 2 ^ ps.length * M := by
  induction ps generalizing f M with
  | nil => simpa [mdiff] using hf ω
  | cons p l ih =>
    simp only [mdiff]
    have := ih (fun ω => f ω - f (Function.update ω p.1 p.2)) (2 * M) fun ω =>
      (abs_sub _ _).trans (by linarith [hf ω, hf (Function.update ω p.1 p.2)])
    simp only [List.length_cons, pow_succ]; linarith

theorem int_mul_small {Q : ℝ} {k : ℤ} (h : |Q * k| < Q) : Q * k = 0 := by
  have hQ : 0 < Q := lt_of_le_of_lt (abs_nonneg _) h
  rw [abs_mul, abs_of_pos hQ] at h
  have : |(k : ℝ)| < 1 := by nlinarith
  have : |k| < 1 := by exact_mod_cast this
  have : k = 0 := Int.abs_lt_one_iff.1 this
  simp [this]

theorem no_wrap {w : ∀ i, X i → ℝ} (hw : IsDist w) {α : Type*} [Fintype α] (D : ℕ) (Q a wd : ℝ)
    (Φ : (∀ i, X i) → ℝ) (hI : ∀ ω, a ≤ Φ ω ∧ Φ ω ≤ a + wd)
    (e : α → Finset ι) (he : ∀ t, (e t).card ≤ D) (f : α → (∀ i, X i) → ℝ)
    (hf : ∀ t, ∀ i ∉ e t, ∀ ω x, f t (Function.update ω i x) = f t ω)
    (k : (∀ i, X i) → ℤ) (hΦ : ∀ ω, Φ ω = ∑ t, f t ω + Q * k ω) (hq : 2 ^ D * wd < Q) :
    OrderLe (avg w) univ D Φ := by
  intro m hm _ hl
  refine app_eq_zero_of_mdiff hw m Φ fun ps hps => ?_
  have e1 : Φ = (∑ t, f t) + fun ω => Q * k ω := by funext ω; simp [hΦ]
  obtain ⟨k', hk⟩ := mdiff_mul_int Q ps k
  have e2 : mdiff ps Φ = fun ω => Q * k' ω := by
    rw [e1, mdiff_add, mdiff_sum, hk, Finset.sum_eq_zero, zero_add]
    intro t _
    have : ∃ i ∈ m, i ∉ e t := by
      by_contra hcon
      push Not at hcon
      have h1 : m.toFinset ⊆ e t := fun i hi => hcon i (List.mem_toFinset.1 hi)
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hm] at h2
      have := he t; omega
    obtain ⟨i, hi, hie⟩ := this
    exact mdiff_indep ps i (hps ▸ hi) _ (hf t i hie)
  funext ω
  have hb : |mdiff ps Φ ω| ≤ 2 ^ D * wd := by
    cases ps with
    | nil => subst hps; simp at hl
    | cons p l =>
      have hl' : l.length = D := by subst hps; simpa using hl
      simp only [mdiff]; rw [← hl']
      refine mdiff_abs l _ wd (fun ω => ?_) ω
      have := hI ω; have := hI (Function.update ω p.1 p.2)
      rw [abs_le]; constructor <;> linarith
  rw [e2] at hb ⊢
  exact int_mul_small (lt_of_le_of_lt hb hq)

end Prod

theorem exists_le_div {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → ℝ) (M : ℝ) (h : ∑ i, V i ≤ M) :
    ∃ i, V i ≤ M / Fintype.card ι := by
  by_contra hc
  push Not at hc
  have hT : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => hc i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [mul_div_cancel₀ _ hT.ne'] at this; linarith

end LowerBounds.Joint.Var
