import Model.PB.Defs
namespace E2E.PB
open Skel Skel.Dist Skel.Prog Classical MM

theorem univY_ne : univ Y ≠ [] := by
  intro h
  have : (fun _ => 0 : Y) ∈ univ Y := FinT.complete _
  rw [h] at this; cases this

variable {σ σ' α β : Type}

/-- The expected payoff of one call. -/
noncomputable def ex (P : PH β) (τ : Tb) (f : β → Tb → Rat) : Rat := (P.run lz τ).E fun r => f r.1 r.2
theorem ex_ret (x : β) (τ : Tb) (f : β → Tb → Rat) : ex (.ret x) τ f = f x τ := by simp [ex, run]
theorem ex_fail (τ : Tb) (f : β → Tb → Rat) : ex Prog.fail τ f = 0 := by simp [ex]
theorem ex_bind (P : PH α) (k : α → PH β) (τ : Tb) (f : β → Tb → Rat) :
    ex (P.bind k) τ f = ex P τ fun x τ' => ex (k x) τ' f := by simp [ex, E_run_bind]
theorem ex_map (P : PH α) (k : α → β) (τ : Tb) (f : β → Tb → Rat) : ex (P.map k) τ f = ex P τ fun x τ' => f (k x) τ' := by
  simp [ex, E_run_map]
theorem ex_coin (d : Dist α) (k : α → PH β) (τ : Tb) (f : β → Tb → Rat) :
    ex (.coin d k) τ f = d.E fun x => ex (k x) τ f := by simp [ex, run]
theorem ex_ofD (d : Dist β) (τ : Tb) (f : β → Tb → Rat) : ex (ofD d) τ f = d.E fun x => f x τ := by simp [ex, ofD, run]
theorem ex_ask (x : Bytes) (k : Y → PH β) (τ : Tb) (f : β → Tb → Rat) :
    ex (.ask x k) τ f = (lz τ x).E fun r => ex (k r.1) r.2 f := by simp [ex, run]
theorem ex_nonneg (P : PH β) (τ : Tb) {f : β → Tb → Rat} (h : ∀ x τ, 0 ≤ f x τ) : 0 ≤ ex P τ f := E_nonneg _ fun _ => h _ _
theorem ex_mono (P : PH β) (τ : Tb) {f f' : β → Tb → Rat} (h : ∀ r, (P.run lz τ).Supp r → f r.1 r.2 ≤ f' r.1 r.2) :
    ex P τ f ≤ ex P τ f' := E_mono_supp h

theorem val_ret (impl : σ → VQ → PH (VA × σ)) (g) (x : α) (s τ) : val impl g (.ret x) s τ = g s τ := by simp [val, via, run]
theorem val_coin (impl : σ → VQ → PH (VA × σ)) (g) {γ : Type} (d : Dist γ) (k : γ → Prog VQ VA α) (s τ) :
    val impl g (.coin d k) s τ = d.E fun b => val impl g (k b) s τ := by simp [val, via, run]
theorem val_ask (impl : σ → VQ → PH (VA × σ)) (g) (q : VQ) (k : VA → Prog VQ VA α) (s τ) :
    val impl g (.ask q k) s τ = ex (impl s q) τ fun r τ' => val impl g (k r.1) r.2 τ' := by
  simp [val, via, ex, E_run_bind]
theorem val_nonneg (impl : σ → VQ → PH (VA × σ)) {g} (hg : ∀ s τ, 0 ≤ g s τ) (T : Prog VQ VA α) (s τ) :
    0 ≤ val impl g T s τ := E_nonneg _ fun _ => hg _ _
theorem val_le_one (impl : σ → VQ → PH (VA × σ)) {g} (hg : ∀ s τ, g s τ ≤ 1) (T : Prog VQ VA α) (s τ) :
    val impl g T s τ ≤ 1 := E_le_const _ (by decide) fun _ _ => hg _ _

def Stable (f : Tb → Rat) : Prop := ∀ τ x, f τ = (lz τ x).E fun r => f r.2
theorem stable_val (impl : σ → VQ → PH (VA × σ)) (g : σ → Rat) (T : Prog VQ VA α) (s : σ) :
    Stable (val impl (fun s _ => g s) T s) := fun τ x =>
  run_lazy_presample univY_ne (T.via impl s) τ x fun r => g r.2

theorem mass_one_supp {γ : Type} {d : Dist γ} {m : γ → Rat} (h1 : ∀ x, m x ≤ 1) (h : d.E m = 1) {x : γ} (hx : d.Supp x) :
    m x = 1 := by
  have h2 : d.E (fun x => 1 - m x) ≤ 0 := by
    rw [E_sub, h]; have := d.mass_le_one; unfold mass at this; grind
  have := eq_zero_of_E_le_zero d (f := fun x => 1 - m x) (fun x => by have := h1 x; grind) h2 x hx
  grind

theorem ghost {f : Tb → Rat} (hf : Stable f) (G : PH β) (τ : Tb) (hm : ex G τ (fun _ _ => 1) = 1) :
    ex G τ (fun _ τ' => f τ') = f τ := by
  have le1 : ∀ (G : PH β) τ, ex G τ (fun _ _ => 1) ≤ 1 := fun G τ => mass_le_one _
  induction G generalizing τ with
  | ret x => exact ex_ret _ _ _
  | ask x k ih =>
    rw [ex_ask] at hm ⊢
    rw [hf τ x]
    exact E_congr_supp fun r hr => ih r.1 r.2 (mass_one_supp (fun r => le1 _ _) hm hr)
  | coin d k ih =>
    rw [ex_coin] at hm ⊢
    have h1 : d.mass = 1 := by
      have a := d.mass_le_one
      have b : d.E (fun x => ex (k x) τ fun _ _ => 1) ≤ d.mass := E_mono _ fun x => le1 _ _
      grind
    rw [E_congr_supp (g := fun _ => f τ) fun b hb => ih b τ (mass_one_supp (fun r => le1 _ _) hm hb), E_const, h1]
    grind

def halts {Q A : Type} : Prog Q A α → Rat
  | .ret _ => 1
  | .ask _ _ => 0
  | .coin d k => d.E fun b => halts (k b)
theorem halts_nonneg {Q A : Type} (T : Prog Q A α) : 0 ≤ halts T := by
  induction T with
  | ret x => exact zero_le_one'
  | ask q k ih => exact Rat.le_refl
  | coin d k ih => exact E_nonneg _ ih
def Stuck (impl : σ → VQ → PH (VA × σ)) (s : σ) : Prop := ∀ q, impl s q = Prog.fail
theorem val_stuck (impl : σ → VQ → PH (VA × σ)) (g) (T : Prog VQ VA α) {s} (h : Stuck impl s) (τ) :
    val impl g T s τ = halts T * g s τ := by
  induction T with
  | ret x => rw [val_ret]; simp [halts]
  | ask q k ih => rw [val_ask, h q, ex_fail]; simp [halts]
  | coin d k ih => rw [val_coin, E_congr _ ih, E_mul_right]; rfl

def Keeps (impl : σ → VQ → PH (VA × σ)) (I : σ → Prop) : Prop :=
  ∀ s q τ r, I s → ((impl s q).run lz τ).Supp r → I r.1.2

structure Cont (impl : σ → VQ → PH (VA × σ)) (impl' : σ' → VQ → PH (VA × σ')) (g : σ → Rat) (g' : σ' → Tb → Rat)
    (L : σ → σ' → Tb → Prop) (f : VA × σ → Tb → Rat) (f' : VA × σ' → Tb → Rat) : Prop where
  le : ∀ a t t' τ, L t t' τ → f (a, t) τ ≤ f' (a, t') τ
  nn : ∀ r τ, 0 ≤ f' r τ
  stable : ∀ r, Stable (f r)
  halt : ∃ H : VA → Rat, (∀ a, 0 ≤ H a) ∧ (∀ a t τ, Stuck impl t → f (a, t) τ ≤ H a * g t) ∧
    ∀ a t' τ, Stuck impl' t' → f' (a, t') τ = H a * g' t' τ

theorem val_le_cont (impl : σ → VQ → PH (VA × σ)) (impl' : σ' → VQ → PH (VA × σ')) (g : σ → Rat) (g' : σ' → Tb → Rat)
    (I : σ → Prop) (L : σ → σ' → Tb → Prop) (hI : Keeps impl I) (g0 : ∀ s, 0 ≤ g s) (g0' : ∀ s τ, 0 ≤ g' s τ)
    (hg : ∀ s s' τ, I s → L s s' τ → g s ≤ g' s' τ)
    (step : ∀ s s' τ q f f', I s → L s s' τ → Cont impl impl' g g' L f f' → ex (impl s q) τ f ≤ ex (impl' s' q) τ f')
    (T : Prog VQ VA α) (s s' τ) (h : I s) (hL : L s s' τ) : val impl (fun s _ => g s) T s τ ≤ val impl' g' T s' τ := by
  induction T generalizing s s' τ with
  | ret x => rw [val_ret, val_ret]; exact hg s s' τ h hL
  | coin d k ih => rw [val_coin, val_coin]; exact E_mono _ fun b => ih b s s' τ h hL
  | ask q k ih =>
    rw [val_ask, val_ask]
    refine Rat.le_trans (ex_mono (f' := fun r τ' => if I r.2 then val impl (fun s _ => g s) (k r.1) r.2 τ' else 0) _ _
      fun r hr => by rw [if_pos (hI s q τ r h hr)]; exact Rat.le_refl) (step s s' τ q _ _ h hL ⟨?_, ?_, ?_, ?_⟩)
    · intro a t t' τ' ht
      by_cases c : I t
      · simp only [c, if_true]; exact ih a t t' τ' c ht
      · simp only [c, if_false]; exact val_nonneg _ g0' _ _ _
    · exact fun r τ => val_nonneg _ g0' _ _ _
    · intro r
      by_cases c : I r.2
      · simp only [c, if_true]; exact stable_val impl g _ _
      · simp only [c, if_false]; intro τ x; rw [E_zero]
    · refine ⟨fun a => halts (k a), fun a => halts_nonneg _, fun a t τ ht => ?_, fun a t τ ht => val_stuck _ _ _ ht _⟩
      by_cases c : I t
      · simp only [c, if_true]; rw [val_stuck _ _ _ ht]; exact Rat.le_refl
      · simp only [c, if_false]; exact Rat.mul_nonneg (halts_nonneg _) (g0 _)

theorem val_le_right (impl : σ → VQ → PH (VA × σ)) (impl' : σ' → VQ → PH (VA × σ')) (g : σ → Tb → Rat) (g' : σ' → Tb → Rat)
    (I : σ' → Prop) (L : σ → σ' → Prop) (hI : Keeps impl' I) (g1 : ∀ s τ, g s τ ≤ 1) (g0' : ∀ s τ, 0 ≤ g' s τ)
    (hg : ∀ s s' τ, L s s' → g s τ ≤ g' s' τ)
    (step : ∀ s s' τ q (f : VA × σ → Tb → Rat) (f' : VA × σ' → Tb → Rat), I s' → L s s' →
      (∀ a t t' τ, L t t' → f (a, t) τ ≤ f' (a, t') τ) → (∀ r τ, 0 ≤ f' r τ) → ex (impl s q) τ f ≤ ex (impl' s' q) τ f')
    (T : Prog VQ VA α) (s s' τ) (h : I s') (hL : L s s') : val impl g T s τ ≤ val impl' g' T s' τ := by
  induction T generalizing s s' τ with
  | ret x => rw [val_ret, val_ret]; exact hg s s' τ hL
  | coin d k ih => rw [val_coin, val_coin]; exact E_mono _ fun b => ih b s s' τ h hL
  | ask q k ih =>
    rw [val_ask, val_ask]
    refine Rat.le_trans (step s s' τ q _ (fun r τ' => if I r.2 then val impl' g' (k r.1) r.2 τ' else 1) h hL ?_ ?_)
      (ex_mono _ _ fun r hr => by rw [if_pos (hI s' q τ r h hr)]; exact Rat.le_refl)
    · intro a t t' τ' ht
      by_cases c : I t'
      · simp only [c, if_true]; exact ih a t t' τ' c ht
      · simp only [c, if_false]; exact val_le_one _ g1 _ _ _
    · intro r τ
      by_cases c : I r.2
      · simp only [c, if_true]; exact val_nonneg _ g0' _ _ _
      · simp only [c, if_false]; decide

theorem val_zero (impl : σ → VQ → PH (VA × σ)) (g : σ → Tb → Rat) (I : σ → Prop) (hI : Keeps impl I)
    (hg : ∀ s τ, I s → g s τ = 0) (T : Prog VQ VA α) (s τ) (h : I s) : val impl g T s τ = 0 := by
  induction T generalizing s τ with
  | ret x => rw [val_ret]; exact hg s τ h
  | coin d k ih => rw [val_coin, E_congr _ fun b => ih b s τ h, E_zero]
  | ask q k ih =>
    rw [val_ask]; unfold ex
    rw [E_congr_supp (g := fun _ => 0) fun r hr => ih _ _ _ (hI s q τ r h hr), E_zero]

end E2E.PB
