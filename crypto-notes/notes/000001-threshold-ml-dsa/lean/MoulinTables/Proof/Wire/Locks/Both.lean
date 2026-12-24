import MoulinCores.Proof.Cells

/-! # Couplings in both directions, and two hosts that agree until a bad state -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Function Classical
open MoulinCores (coupled_seq coupled_maps)
open scoped ENNReal
variable {Q Z α β γ δ σ τ : Type} {R : Q → Type} {V : Z → Type}

/-- An exact coupling, read from either side. -/
def Both (Rel : α → β → Prop) (μ : PMF α) (ν : PMF β) : Prop := Coupled Rel 1 0 μ ν ∧ Coupled (fun b a => Rel a b) 1 0 ν μ
namespace Both
variable {Rel Rel' : α → β → Prop} {μ : PMF α} {ν : PMF β}
theorem pure {a : α} {b : β} (r : Rel a b) : Both Rel (PMF.pure a) (PMF.pure b) := ⟨Coupled.pure r, Coupled.pure r⟩
theorem mono (c : Both Rel μ ν) (h : ∀ a b, Rel a b → Rel' a b) : Both Rel' μ ν :=
  ⟨c.1.mono h le_rfl le_rfl, c.2.mono (fun _ _ => h _ _) le_rfl le_rfl⟩
theorem seq {Rel₂ : γ → δ → Prop} {f : α → PMF γ} {g : β → PMF δ} (c : Both Rel μ ν) (h : ∀ a b, Rel a b → Both Rel₂ (f a) (g b)) :
    Both Rel₂ (μ.bind f) (ν.bind g) := ⟨coupled_seq c.1 fun a b r => (h a b r).1, coupled_seq c.2 fun b a r => (h a b r).2⟩
theorem maps (κ : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c, Rel (f c) (g c)) : Both Rel (κ.map f) (κ.map g) :=
  ⟨coupled_maps κ fun c _ => h c, coupled_maps κ fun c _ => h c⟩
theorem map {Rel₂ : γ → δ → Prop} {f : α → γ} {g : β → δ} (c : Both (fun a b => Rel₂ (f a) (g b)) μ ν) : Both Rel₂ (μ.map f) (ν.map g) :=
  ⟨c.1.map, Coupled.map (Rel := fun b a => Rel₂ a b) c.2⟩
theorem of_forall (μ : PMF α) (h : ∀ b ∈ ν.support, ∀ a, Rel a b) : Both Rel μ ν :=
  ⟨Coupled.of_forall μ h, fun F F' _ hF => by
    rw [one_mul, add_zero]; exact mean_le ν fun b hb => le_mean μ fun a _ => hF b a (h b hb a)⟩
end Both

/-- Two hosts that a relation couples until the second reaches a bad state. -/
theorem until_both {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : τ → Prop} {P : Q → Prop}
    (step : ∀ x s t, P x → Rel s t → ¬ Bad t → Both (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (D : Prog Q R Prop) (o : Only P D) {s : σ} {t : τ} (hs : Bad t ∨ Rel s t) :
    mean (lawWith h D s) (fun r => ind r.1) ≤ mean (lawWith h' D t) (fun r => ind r.1 + ind (Bad r.2)) ∧
      mean (lawWith h' D t) (fun r => ind (r.1 ∧ ¬ Bad r.2)) ≤ mean (lawWith h D s) fun r => ind r.1 := by
  have bad (D : Prog Q R Prop) (s t) (b : Bad t) :
      mean (lawWith h D s) (fun r => ind r.1) ≤ mean (lawWith h' D t) (fun r => ind r.1 + ind (Bad r.2)) ∧
        mean (lawWith h' D t) (fun r => ind (r.1 ∧ ¬ Bad r.2)) ≤ mean (lawWith h D s) fun r => ind r.1 :=
    ⟨(mean_ind_le_one _ _).trans (le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) stays D b r hr)).symm.le.trans le_add_self),
      (mean_le _ fun r hr => (ind_neg fun c => c.2 (lawWith_inv (Inv := Bad) stays D b r hr)).le).trans zero_le⟩
  induction D generalizing s t with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact ⟨le_self_add, by by_cases c : a <;> simp [ind, c]; split_ifs <;> simp⟩
  | draw l k ih => simp only [lawWith, mean_bind]; exact ⟨mean_mono l fun b hb => (ih b (o b hb) hs).1, mean_mono l fun b hb => (ih b (o b hb) hs).2⟩
  | ask x k ih =>
    by_cases b : Bad t
    · exact bad _ s t b
    have c := step x s t o.1 (hs.resolve_left b) b
    have next (r : R x × σ) (r' : R x × τ) (e : Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) :
        mean (lawWith h (k r.1) r.2) (fun r => ind r.1) ≤ mean (lawWith h' (k r'.1) r'.2) (fun r => ind r.1 + ind (Bad r.2)) ∧
        mean (lawWith h' (k r'.1) r'.2) (fun r => ind (r.1 ∧ ¬ Bad r.2)) ≤ mean (lawWith h (k r.1) r.2) fun r => ind r.1 := by
      rcases e with e | ⟨e, e'⟩
      · exact ⟨(mean_ind_le_one _ _).trans (le_mean _ fun r hr =>
          (ind_pos (lawWith_inv (Inv := Bad) stays _ e r hr)).symm.le.trans le_add_self),
          (mean_le _ fun y hy => (ind_neg fun c : y.1 ∧ ¬ Bad y.2 => c.2 (lawWith_inv (Inv := Bad) stays _ e y hy)).le).trans zero_le⟩
      · rw [← e]; exact ih _ (o.2 _) (.inr e')
    simp only [lawWith, mean_bind]
    exact ⟨by simpa using c.1 _ _ (fun _ => mean_ind_le_one _ _) fun r r' e => (next r r' e).1,
      by simpa using c.2 _ _ (fun _ => mean_ind_le_one _ _) fun r' r e => (next r r' e).2⟩

variable {ν : (z : Z) → PMF (V z)} {n : ℕ}
/-- Reads of drawn cells. -/
theorem each_drawn {h : (x : Q) → σ → PMF (R x × σ)} (f : Fin n → Prog Q R α) (v : Fin n → α) (s : σ) (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) :
    lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih _ (fun i => v i.succ) fun i => e i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail v) rfl)
/-- Reads of new cells in disjoint domains are independent draws. -/
theorem each_fresh (f : Fin n → Prog Z V α) (μ : PMF α) (D : Fin n → Z → Prop) (Sets : Fin n → α → Tab V → Prop)
    (one : ∀ i K, (∀ c, D i c → K c = none) → Both (fun a r => r.1 = a ∧ Sets i a r.2 ∧ ∀ c, ¬ D i c → r.2 c = K c) μ (lawWith (ro ν) (f i) K))
    (apart : ∀ i j c, D i c → D j c → i = j) (reads : ∀ i a K K', (∀ c, D i c → K' c = K c) → Sets i a K → Sets i a K')
    (K : Tab V) (fresh : ∀ i c, D i c → K c = none) :
    Both (fun v r => r.1 = v ∧ (∀ i, Sets i (v i) r.2) ∧ ∀ c, (∀ i, ¬ D i c) → r.2 c = K c) (each n fun _ => μ) (lawWith (ro ν) (each n f) K) := by
  induction n generalizing K with
  | zero => exact Both.pure ⟨rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq]
    refine (one 0 K (fresh 0)).seq ?_
    rintro a ⟨_, K₁⟩ ⟨rfl, s₁, o₁⟩
    rw [lawWith_seq]
    refine (ih (fun i => f i.succ) (fun i => D i.succ) (fun i => Sets i.succ) (fun i => one i.succ)
      (fun i j c a b => Fin.succ_injective _ (apart _ _ c a b)) (fun i => reads i.succ) K₁
      fun i c d => (o₁ c fun d₀ => Fin.succ_ne_zero i (apart _ _ c d d₀)).trans (fresh _ c d)).seq ?_
    rintro v ⟨_, K₂⟩ ⟨rfl, s₂, o₂⟩
    refine Both.pure ⟨rfl, fun i => ?_, fun c hc => (o₂ c fun i => hc i.succ).trans (o₁ c (hc 0))⟩
    cases i using Fin.cases with
    | zero => exact reads 0 _ K₁ K₂ (fun c d => o₂ c fun i d' => Fin.succ_ne_zero i (apart _ _ c d' d)) s₁
    | succ i => exact s₂ i
/-- Steps in a row under two hosts. -/
theorem each_both {Q' : Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
    (f : Fin n → Prog Q R α) (f' : Fin n → Prog Q' R' α) {Rel : σ → τ → Prop} {Le : τ → τ → Prop} (refl : ∀ t, Le t t)
    (trans : ∀ a b c, Le a b → Le b c → Le a c) (Post : Fin n → α → τ → Prop) (keep : ∀ i a t t', Le t t' → Post i a t → Post i a t')
    (one : ∀ i s t, Rel s t → Both (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2 ∧ Le t r'.2 ∧ Post i r'.1 r'.2) (lawWith h (f i) s) (lawWith h' (f' i) t))
    (s : σ) (t : τ) (e : Rel s t) : Both (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2 ∧ Le t r'.2 ∧ ∀ i, Post i (r'.1 i) r'.2)
      (lawWith h (each n f) s) (lawWith h' (each n f') t) := by
  induction n generalizing s t with
  | zero => exact Both.pure ⟨rfl, e, refl t, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
    refine (one 0 s t e).seq ?_
    rintro ⟨a, s₁⟩ ⟨_, t₁⟩ ⟨rfl, e₁, l₁, p₁⟩
    rw [lawWith_seq, lawWith_seq]
    refine (ih (fun i => f i.succ) (fun i => f' i.succ) (fun i => Post i.succ) (fun i => keep i.succ) (fun i => one i.succ) s₁ t₁ e₁).seq ?_
    rintro ⟨v, s₂⟩ ⟨_, t₂⟩ ⟨rfl, e₂, l₂, p₂⟩
    refine Both.pure ⟨rfl, e₂, trans _ _ _ l₁ l₂, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact keep 0 _ _ _ l₂ p₁
    | succ i => exact p₂ i

end MoulinTables.Wire.Locks
