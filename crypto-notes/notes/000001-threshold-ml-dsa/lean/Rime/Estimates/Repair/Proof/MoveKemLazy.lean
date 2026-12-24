import Common.Tools.Prog
import Rime.Proof.Tools.PrimLaw
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Common Rime.Tool.Hyb
open scoped ENNReal
variable {Z Z' W α α' β β' : Type} {V : Z → Type} {V' : Z' → Type} {U : W → Type}
  (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
def LC (p : Prog Z V α) (T : Tab V) (p' : Prog Z' V' α') (T' : Tab V') (I : α → Tab V → α' → Tab V' → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a t a' t', I a t a' t' → F (a, t) ≤ F' (a', t')) → avg (lazyT ν p T) F ≤ avg (lazyT ν' p' T') F'
variable {ν ν'} {p : Prog Z V α} {p' : Prog Z' V' α'} {T : Tab V} {T' : Tab V'} {I : α → Tab V → α' → Tab V' → Prop}
  {J : β → Tab V → β' → Tab V' → Prop}
theorem LC.pure {a : α} {a' : α'} (h : I a T a' T') : LC ν ν' (Pure.pure a) T (Pure.pure a') T' I := fun F F' le => by
  rw [lazyT_pure, lazyT_pure, avg_pure, avg_pure]; exact le _ _ _ _ h
theorem LC.bind {f : α → Prog Z V β} {f' : α' → Prog Z' V' β'} (h : LC ν ν' p T p' T' I)
    (k : ∀ a t a' t', I a t a' t' → LC ν ν' (f a) t (f' a') t' J) : LC ν ν' (p >>= f) T (p' >>= f') T' J := fun F F' le => by
  rw [lazyT_bind, lazyT_bind, avg_bind', avg_bind']
  exact h _ _ fun a t a' t' i => k a t a' t' i F F' le
theorem LC.map {f : α → β} {f' : α' → β'} (h : LC ν ν' p T p' T' I) (k : ∀ a t a' t', I a t a' t' → J (f a) t (f' a') t') :
    LC ν ν' (f <$> p) T (f' <$> p') T' J :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun a t a' t' i => .pure (k a t a' t' i)
theorem LC.mono {I' : α → Tab V → α' → Tab V' → Prop} (h : LC ν ν' p T p' T' I)
    (k : ∀ a t a' t', I a t a' t' → I' a t a' t') : LC ν ν' p T p' T' I' :=
  fun F F' le => h F F' fun a t a' t' i => le a t a' t' (k a t a' t' i)
theorem LC.draw {γ : Type} (q : PMF γ) {k : γ → Prog Z V α} {k' : γ → Prog Z' V' α'}
    (h : ∀ b ∈ q.support, LC ν ν' (k b) T (k' b) T' I) : LC ν ν' (.draw q k) T (.draw q k') T' I := fun F F' le => by
  rw [lazyT_draw, lazyT_draw, avg_bind', avg_bind']
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b ∈ q.support
  · exact mul_le_mul' le_rfl (h b hb F F' le)
  · simp [(PMF.mem_support_iff q b).not.mp hb |> not_not.mp]
theorem LC.set {z : Z} {z' : Z'} {v : V z} {v' : V' z'} {I : V z → Tab V → V' z' → Tab V' → Prop} (h : T z = Option.some v)
    (h' : T' z' = Option.some v') (i : I v T v' T') : LC ν ν' (call z) T (call z') T' I := fun F F' le => by
  rw [show (call z : Prog Z V _) = .ask z .ret from rfl, show (call z' : Prog Z' V' _) = .ask z' .ret from rfl,
    lazyT_ask_some _ h, lazyT_ask_some _ h', lazyT_ret, lazyT_ret, avg_pure, avg_pure]
  exact le _ _ _ _ i
theorem LC.fresh {z : Z} {z' : Z'} {f : V' z' → V z} {I : V z → Tab V → V' z' → Tab V' → Prop} (h : T z = none)
    (h' : T' z' = none) (law : (ν' z').map f = ν z)
    (i : ∀ v', I (f v') (update T z (Option.some (f v'))) v' (update T' z' (Option.some v'))) :
    LC ν ν' (call z) T (call z') T' I := fun F F' le => by
  rw [show (call z : Prog Z V _) = .ask z .ret from rfl, show (call z' : Prog Z' V' _) = .ask z' .ret from rfl,
    lazyT_ask_none _ h, lazyT_ask_none _ h', avg_bind', avg_bind', ← law, avg_map]
  exact avg_mono _ fun v' => by simp only [lazyT_ret, avg_pure]; exact le _ _ _ _ (i v')
def Kept (m : Z → Bool) (T : Tab V) (T' : Tab (Two V U)) (x : α) (t : Tab V) (x' : α) (t' : Tab (Two V U)) : Prop :=
  x = x' ∧ (∀ z, m z = false → t z = t' (.inl z)) ∧ (∀ z, m z = true → t z = T z ∧ t' (.inl z) = T' (.inl z)) ∧
    ∀ w, t' (.inr w) = T' (.inr w)
theorem LC.left {μ : (w : W) → PMF (U w)} (m : Z → Bool) (q : Prog Z V α) (T : Tab V) (T' : Tab (Two V U))
    (a : Law.Calls m q 0) (ag : ∀ z, m z = false → T z = T' (.inl z)) :
    LC ν (laws ν μ) q T (q.via fun z => call (Sum.inl z)) T' (Kept m T T') := by
  induction q generalizing T T' with
  | ret x => exact .pure ⟨rfl, ag, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | draw q k ih => exact .draw q fun b hb => ih b T T' (a b hb) ag
  | ask z k ih =>
    have mz : m z = false := by simpa using a.1
    have e := ag z mz
    show LC ν (laws ν μ) (call z >>= k) T ((call (Sum.inl z) : Prog _ (Two V U) _) >>= fun r => (k r).via _) T' _
    have step (t : Tab V) (t' : Tab (Two V U)) (v : V z) (ht : ∀ y, m y = false → t y = t' (.inl y))
        (hn : ∀ y, m y = true → t y = T y ∧ t' (.inl y) = T' (.inl y)) (hr : ∀ w, t' (.inr w) = T' (.inr w)) :
        LC ν (laws ν μ) (k v) t ((k v).via fun z => call (Sum.inl z)) t' (Kept m T T') :=
      (ih v t t' (by simpa [mz] using a.2 v) ht).mono fun x t₁ x' t₁' ⟨ex, h1, h2, h3⟩ => ⟨ex, h1,
        fun y h => by rw [(h2 y h).1, (h2 y h).2, (hn y h).1, (hn y h).2]; exact ⟨rfl, rfl⟩,
        fun w => (h3 w).trans (hr w)⟩
    cases hz : T z with
    | some v =>
      have hz' : T' (.inl z) = Option.some v := e ▸ hz
      exact (LC.set (ν := ν) (ν' := laws ν μ) (z' := Sum.inl z) (I := fun v₁ t v₁' t' => v = v₁ ∧ v = v₁' ∧ T = t ∧ T' = t')
        hz hz' ⟨rfl, rfl, rfl, rfl⟩).bind fun _ _ _ _ ⟨e1, e2, e3, e4⟩ => by
          subst e1 e2 e3 e4; exact step T T' v ag (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl
    | none =>
      have hz' : T' (.inl z) = none := e ▸ hz
      refine (LC.fresh (ν := ν) (ν' := laws ν μ) (z' := Sum.inl z) (f := id) (I := fun v₁ t v₁' t' => v₁ = v₁' ∧
        t = update T z (Option.some v₁) ∧ t' = update T' (.inl z) (Option.some v₁')) hz hz' (PMF.map_id _)
        fun v => ⟨rfl, rfl, by convert rfl⟩).bind fun _ _ _ _ ⟨e1, e2, e3⟩ => ?_
      subst e1 e2 e3
      refine step _ _ _ (fun y h => ?_) (fun y h => ?_) fun w => update_of_ne (by simp) ..
      · by_cases hy : y = z
        · subst hy; simp
        · rw [update_of_ne hy, update_of_ne (by simpa using hy)]; exact ag y h
      · have hy : y ≠ z := fun hy => by subst hy; simp [mz] at h
        exact ⟨update_of_ne hy .., update_of_ne (by simpa using hy) ..⟩
end Rime.Estimates.Repair.Moves.Kem
