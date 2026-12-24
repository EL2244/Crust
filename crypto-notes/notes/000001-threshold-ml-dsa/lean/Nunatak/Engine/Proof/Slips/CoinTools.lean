import Common.Tools.Law
import Common.Tools.Prog
/-! # A bad event bounded by a symmetry of the state

General facts for the chance of a false coin. A finite group acts on the states of a host. Away from a test that only few
elements of the group let pass, a step from a shifted state is the shifted step. Then the mean over the group of the chance
of a bad event is at most the count of tests times the chance that one passes. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common
open scoped ENNReal

/-! ## Results on every path -/
section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem lv_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem lv_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem lv_seq {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  lv_bind (lv_true p) fun a _ => hf a
theorem lv_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_and {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem lv_map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P p) (hf : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := lv_bind h hf
theorem lv_ite {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : c → Leaves P a) (hb : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem lv_via {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact lv_seq (g x) fun b => ih b (h b)
end Leaves

/-! ## One program follows another -/
section Follows
variable {Q α β γ δ : Type} {R : Q → Type}
/-- Under every host and from every state of it, a test of the first program's result that is zero on the results of `D` has
at most the mean of a test of the second program's result that is at least as large on results related by `Rel`. -/
def Follows (D : α → Prop) (Rel : α → β → Prop) (p : Prog Q R α) (p' : Prog Q R β) : Prop :=
  ∀ (τ : Type) (g : (x : Q) → τ → PMF (R x × τ)) (t : τ) (Φ : α × τ → ℝ≥0∞) (Φ' : β × τ → ℝ≥0∞),
    (∀ a t, D a → Φ (a, t) = 0) → (∀ a b t, Rel a b → Φ (a, t) ≤ Φ' (b, t)) →
    mean (lawWith g p t) Φ ≤ mean (lawWith g p' t) Φ'
/-- No result is set aside. -/
abbrev Never : α → Prop := fun _ => False
namespace Follows
variable {D : α → Prop} {Rel : α → β → Prop}
theorem pure {a : α} {b : β} (h : Rel a b) : Follows D Rel (Pure.pure a : Prog Q R α) (Pure.pure b) :=
  fun _ _ t _ _ _ hr => by simpa only [lawWith_pure, mean_pure] using hr a b t h
theorem dead {p : Prog Q R α} (h : Leaves D p) (p' : Prog Q R β) : Follows D Rel p p' :=
  fun _ _ t _ _ hd _ => (mean_le _ fun r hr => (hd r.1 r.2 (lawWith_leaves h t r hr)).le).trans zero_le
theorem bind {D' : γ → Prop} {Rel' : γ → δ → Prop} {p : Prog Q R α} {p' : Prog Q R β} {f : α → Prog Q R γ}
    {f' : β → Prog Q R δ} (h : Follows Never Rel p p') (hf : ∀ a b, Rel a b → Follows D' Rel' (f a) (f' b)) :
    Follows D' Rel' (p >>= f) (p' >>= f') := fun τ g t Φ Φ' hd hr => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact h τ g t (fun r => mean (lawWith g (f r.1) r.2) Φ) (fun r => mean (lawWith g (f' r.1) r.2) Φ')
    (fun _ _ e => e.elim) fun a b t' e => hf a b e τ g t' Φ Φ' hd hr
theorem refl (p : Prog Q R α) : Follows Never Eq p p :=
  fun _ _ _ _ _ _ hr => mean_mono _ fun r _ => hr r.1 r.1 r.2 rfl
/-- The same first part on both sides. -/
theorem seq {D' : γ → Prop} {Rel' : γ → δ → Prop} (p : Prog Q R α) {f : α → Prog Q R γ} {f' : α → Prog Q R δ}
    (hf : ∀ a, Follows D' Rel' (f a) (f' a)) : Follows D' Rel' (p >>= f) (p >>= f') :=
  bind (refl p) fun a _ e => e ▸ hf a
theorem mono {D' : α → Prop} {Rel' : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Follows D Rel p p')
    (hd : ∀ a, D a → D' a) (hr : ∀ a b, Rel a b → Rel' a b) : Follows D' Rel' p p' :=
  fun τ g t Φ Φ' d r => h τ g t Φ Φ' (fun a t e => d a t (hd a e)) fun a b t e => r a b t (hr a b e)
/-- What holds on every result of the second program may join the relation. -/
theorem strengthen {P : β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Follows D Rel p p') (l : Leaves P p') :
    Follows D (fun a b => Rel a b ∧ P b) p p' := fun τ g t Φ Φ' hd hr => by
  refine (h τ g t Φ (fun r => if P r.1 then Φ' r else ⊤) hd fun a b t e => ?_).trans
    (mean_mono _ fun r h' => (if_pos (lawWith_leaves l t r h')).le)
  by_cases hb : P b
  · simp only [if_pos hb]; exact hr a b t ⟨e, hb⟩
  · simp only [if_neg hb]; exact le_top
theorem map {D' : γ → Prop} {Rel' : γ → δ → Prop} {p : Prog Q R α} {p' : Prog Q R β} {f : α → γ} {f' : β → δ}
    (h : Follows Never Rel p p') (hf : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Follows D' Rel' (f <$> p) (f' <$> p') :=
  bind h fun a b e => pure (hf a b e)
/-- A uniform draw through a bijection is a uniform draw. -/
theorem sample_equiv [Fintype α] [Nonempty α] (e : α ≃ α) :
    Follows Never (fun a b => a = e b) (sample (unif α) : Prog Q R α) (sample (unif α)) := fun _ g t Φ Φ' _ hr => by
  rw [mean_lawWith_sample, mean_lawWith_sample, ← mean_unif_equiv e]
  exact mean_mono _ fun b _ => hr _ b t rfl
theorem ite {c : Prop} [Decidable c] {p q : Prog Q R α} {p' q' : Prog Q R β} (h : c → Follows D Rel p p')
    (h' : ¬ c → Follows D Rel q q') : Follows D Rel (if c then p else q) (if c then p' else q') := by
  split; exacts [h ‹_›, h' ‹_›]
end Follows
end Follows

/-! ## The bound -/
section Shift
variable {Q σ G α : Type} {R : Q → Type} [AddGroup G] [Fintype G]
/-- **A bad event bounded by a symmetry.** The group `G` acts on the states of the host by `S`, and keeps the invariant and
liveness. A state that is neither live nor caught leads only to such states. From a live state of the invariant, a step whose
test does not pass is never caught; a step from the shifted state, when neither test passes, has on live results at most the
mass of the shifted step; and the test passes from the shifted state for a share of the group of at most `δ` at a marked
call, and for none at another. Then a program with at most `n` marked calls ends caught, in the mean over the shifts of its
first state, with chance at most `n δ`. -/
theorem mean_shift_le (h : (x : Q) → σ → PMF (R x × σ)) (S : G → σ → σ) (Live Caught Inv : σ → Prop)
    (Pass : Q → σ → Prop) (c : Q → Bool) (δ : ℝ≥0∞) (add : ∀ d e u, S e (S d u) = S (d + e) u)
    (inv : ∀ d u, Inv u → Inv (S d u)) (live : ∀ d u, Live (S d u) ↔ Live u) (lc : ∀ u, Live u → ¬ Caught u)
    (dead : ∀ x u, ¬ Live u ∧ ¬ Caught u → ∀ r ∈ (h x u).support, ¬ Live r.2 ∧ ¬ Caught r.2)
    (keep : ∀ x u, Inv u → Live u → ∀ r ∈ (h x u).support, Live r.2 → Inv r.2)
    (free : ∀ x u, Inv u → Live u → ¬ Pass x u → ∀ r ∈ (h x u).support, ¬ Caught r.2)
    (track : ∀ x u d, Inv u → Live u → ¬ Pass x u → ¬ Pass x (S d u) → ∀ Φ : R x × σ → ℝ≥0∞,
      (∀ r, ¬ Live r.2 → Φ r = 0) → mean (h x (S d u)) Φ ≤ mean (h x u) fun r => Φ (r.1, S d r.2))
    (rare : ∀ x u, Inv u → Live u → mean (unif G) (fun d => ind (Pass x (S d u))) ≤ (c x).toNat * δ)
    (p : Prog Q R α) {n : ℕ} (hp : Law.Calls c p n) {u : σ} (hi : Inv u) (hl : Live u) :
    mean (unif G) (fun d => mean (lawWith h p (S d u)) fun r => ind (Caught r.2)) ≤ n * δ := by
  induction p generalizing n u with
  | ret a =>
    refine (mean_le _ fun d _ => ?_).trans zero_le
    exact (mean_pure _ _).le.trans (ind_neg (lc _ ((live d u).2 hl))).le
  | draw l k ih =>
    calc _ = mean l fun b => mean (unif G) fun d => mean (lawWith h (k b) (S d u)) fun r => ind (Caught r.2) := by
          rw [← mean_comm]; exact congrArg _ (funext fun d => mean_bind _ _ _)
      _ ≤ _ := mean_le _ fun b hb => ih b (hp b hb) hi hl
  | ask x k ih =>
    let V : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (k r.1) r.2) fun r => ind (Caught r.2)
    have V1 : ∀ r, V r ≤ 1 := fun r => mean_ind_le_one _ _
    let Φ : R x × σ → ℝ≥0∞ := fun r => if Live r.2 then V r else 0
    have VΦ : ∀ r, ¬ Caught r.2 → V r ≤ Φ r := fun r hc => by
      by_cases hr : Live r.2
      · exact (if_pos hr).ge
      · refine le_trans (le_of_eq ?_) zero_le
        exact (mean_ind_eq_zero _ _).2 fun a ha =>
          (lawWith_inv (Inv := fun u => ¬ Live u ∧ ¬ Caught u) dead (k r.1) ⟨hr, hc⟩ a ha).2
    have cn : ((c x).toNat : ℝ≥0∞) * δ ≤ n * δ := by gcongr; exact_mod_cast hp.1
    show mean (unif G) (fun d => mean ((h x (S d u)).bind fun r => lawWith h (k r.1) r.2) _) ≤ _
    simp only [mean_bind]
    show mean (unif G) (fun d => mean (h x (S d u)) V) ≤ _
    by_cases all : ∀ d, Pass x (S d u)
    · refine le_trans ?_ ((rare x u hi hl).trans cn)
      exact mean_mono _ fun d _ => (mean_le_one _ V1).trans (ind_pos (all d)).ge
    obtain ⟨d₁, h₁⟩ := not_forall.1 all
    have i₁ := inv d₁ u hi
    have l₁ := (live d₁ u).2 hl
    rw [← mean_unif_equiv (Equiv.addLeft d₁)]
    simp only [Equiv.coe_addLeft, ← add]
    generalize S d₁ u = u₁ at h₁ i₁ l₁
    calc _ ≤ mean (unif G) fun e => mean (h x u₁) (fun r => Φ (r.1, S e r.2)) + ind (Pass x (S e u₁)) := by
          refine mean_mono _ fun e _ => ?_
          by_cases he : Pass x (S e u₁)
          · exact (mean_le_one _ V1).trans ((ind_pos he).ge.trans le_add_self)
          · refine le_trans ?_ le_self_add
            refine le_trans (mean_mono _ fun r hr => VΦ r (free x _ (inv e _ i₁) ((live e _).2 l₁) he r hr)) ?_
            exact track x u₁ e i₁ l₁ h₁ he Φ fun r hr => if_neg hr
      _ = mean (h x u₁) (fun r => mean (unif G) fun e => Φ (r.1, S e r.2)) +
            mean (unif G) fun e => ind (Pass x (S e u₁)) := by rw [mean_add, mean_comm]
      _ ≤ (n - (c x).toNat : ℕ) * δ + (c x).toNat * δ := by
          refine add_le_add (mean_le _ fun r hr => ?_) (rare x u₁ i₁ l₁)
          by_cases hr' : Live r.2
          · refine le_trans (mean_mono _ fun e _ => ?_) (ih r.1 (hp.2 r.1) (keep x u₁ i₁ l₁ r hr hr') hr')
            exact (if_pos ((live e r.2).2 hr')).le
          · exact (mean_le _ fun e _ => (if_neg (fun l => hr' ((live e r.2).1 l))).le).trans zero_le
      _ = n * δ := by rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]
end Shift
end Nunatak.Engine.Coin
