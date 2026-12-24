import Model.AB.Defs
namespace E2E.AB
open Skel Skel.Dist Skel.Prog Classical MM E2E.AL
open E2E.PB hiding val val_ret val_coin val_ask val_nonneg val_le_one stable_val Stuck val_stuck Keeps Cont val_le_cont val_zero guarded supp_guarded ex_guarded
variable {σ σ' α β : Type}

theorem val_ret (impl : σ → VQA → PH (VAA × σ)) (g) (x : α) (s τ) : val impl g (.ret x) s τ = g s τ := by simp [val, via, run]
theorem val_coin (impl : σ → VQA → PH (VAA × σ)) (g) {γ : Type} (d : Dist γ) (k : γ → Prog VQA VAA α) (s τ) :
    val impl g (.coin d k) s τ = d.E fun b => val impl g (k b) s τ := by simp [val, via, run]
theorem val_ask (impl : σ → VQA → PH (VAA × σ)) (g) (q : VQA) (k : VAA → Prog VQA VAA α) (s τ) :
    val impl g (.ask q k) s τ = ex (impl s q) τ fun r τ' => val impl g (k r.1) r.2 τ' := by
  simp [val, via, ex, E_run_bind]
theorem val_nonneg (impl : σ → VQA → PH (VAA × σ)) {g} (hg : ∀ s τ, 0 ≤ g s τ) (T : Prog VQA VAA α) (s τ) :
    0 ≤ val impl g T s τ := E_nonneg _ fun _ => hg _ _
theorem stable_val (impl : σ → VQA → PH (VAA × σ)) (g : σ → Rat) (T : Prog VQA VAA α) (s : σ) :
    Stable (val impl (fun s _ => g s) T s) := fun τ x =>
  run_lazy_presample univY_ne (T.via impl s) τ x fun r => g r.2

def Stuck (impl : σ → VQA → PH (VAA × σ)) (s : σ) : Prop := ∀ q, impl s q = Prog.fail
theorem val_stuck (impl : σ → VQA → PH (VAA × σ)) (g) (T : Prog VQA VAA α) {s} (h : Stuck impl s) (τ) :
    val impl g T s τ = halts T * g s τ := by
  induction T with
  | ret x => rw [val_ret]; simp [halts]
  | ask q k ih => rw [val_ask, h q, ex_fail]; simp [halts]
  | coin d k ih => rw [val_coin, E_congr _ ih, E_mul_right]; rfl

def Keeps (impl : σ → VQA → PH (VAA × σ)) (I : σ → Prop) : Prop :=
  ∀ s q τ r, I s → ((impl s q).run lz τ).Supp r → I r.1.2

structure Cont (impl : σ → VQA → PH (VAA × σ)) (impl' : σ' → VQA → PH (VAA × σ')) (g : σ → Rat) (g' : σ' → Tb → Rat)
    (L : σ → σ' → Tb → Prop) (f : VAA × σ → Tb → Rat) (f' : VAA × σ' → Tb → Rat) : Prop where
  le : ∀ a t t' τ, L t t' τ → f (a, t) τ ≤ f' (a, t') τ
  nn : ∀ r τ, 0 ≤ f' r τ
  stable : ∀ r, Stable (f r)
  halt : ∃ H : VAA → Rat, (∀ a, 0 ≤ H a) ∧ (∀ a t τ, Stuck impl t → f (a, t) τ ≤ H a * g t) ∧
    ∀ a t' τ, Stuck impl' t' → f' (a, t') τ = H a * g' t' τ

theorem val_le_cont (impl : σ → VQA → PH (VAA × σ)) (impl' : σ' → VQA → PH (VAA × σ')) (g : σ → Rat) (g' : σ' → Tb → Rat)
    (I : σ → Prop) (L : σ → σ' → Tb → Prop) (hI : Keeps impl I) (g0 : ∀ s, 0 ≤ g s) (g0' : ∀ s τ, 0 ≤ g' s τ)
    (hg : ∀ s s' τ, I s → L s s' τ → g s ≤ g' s' τ)
    (step : ∀ s s' τ q f f', I s → L s s' τ → Cont impl impl' g g' L f f' → ex (impl s q) τ f ≤ ex (impl' s' q) τ f')
    (T : Prog VQA VAA α) (s s' τ) (h : I s) (hL : L s s' τ) : val impl (fun s _ => g s) T s τ ≤ val impl' g' T s' τ := by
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

theorem val_zero (impl : σ → VQA → PH (VAA × σ)) (g : σ → Tb → Rat) (I : σ → Prop) (hI : Keeps impl I)
    (hg : ∀ s τ, I s → g s τ = 0) (T : Prog VQA VAA α) (s τ) (h : I s) : val impl g T s τ = 0 := by
  induction T generalizing s τ with
  | ret x => rw [val_ret]; exact hg s τ h
  | coin d k ih => rw [val_coin, E_congr _ fun b => ih b s τ h, E_zero]
  | ask q k ih =>
    rw [val_ask]; unfold ex
    rw [E_congr_supp (g := fun _ => 0) fun r hr => ih _ _ _ (hI s q τ r h hr), E_zero]

variable {G : End} {E : Env} {nC : Nat} {cap : Caps} {c : σ → VQA → PH (VAA × σ)} {s : VHA × σ} {q : VQA} {τ : Tb}
theorem ex_guarded (f) : ex (guarded G E nC cap c s q) τ f =
    if LegalA G E nC cap s.1 q then ex (c s.2 q) τ fun r τ' => f (r.1, ((q, r.1) :: s.1, r.2)) τ' else 0 := by
  unfold guarded; split
  · exact ex_map ..
  · exact ex_fail ..
theorem supp_guarded {r} (h : ((guarded G E nC cap c s q).run lz τ).Supp r) : LegalA G E nC cap s.1 q ∧
    ∃ y, ((c s.2 q).run lz τ).Supp y ∧ r = ((y.1.1, ((q, y.1.1) :: s.1, y.1.2)), y.2) := by
  unfold guarded at h; split at h
  · exact ⟨‹_›, supp_pmap h⟩
  · exact (supp_fail h).elim

end E2E.AB
