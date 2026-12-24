import Rime.Estimates.Proof.Bound.RowBase
import Rime.Estimates.Proof.ExpandA.Plan
import Rime.Estimates.Proof.KeyGeneration.EndShapeTac
import Rime.Model.FewerAttempts
open Common.Hop
noncomputable section
namespace Rime.Estimates.Wide
open Classical Function Shared.Games Common Rime.Estimates.Keygen Rime.Estimates.Bound
variable {α β : Type}
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {bad : Q → Prop} {bad' : Q' → Prop}
theorem off_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Off bad p) (h' : ∀ a, Off bad (f a)) : Off bad (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem off_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Off bad (f i)) : Off bad (each k f) := by
  induction k with
  | zero => trivial
  | succ k ih => exact off_bind (h 0) fun _ => off_bind (ih fun i => h i.succ) fun _ => trivial
theorem off_via {p : Prog Q R α} {τ : (x : Q) → Prog Q' R' (R x)} (h : Off bad p) (u : ∀ x, ¬ bad x → Off bad' (τ x)) :
    Off bad' (p.via τ) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact off_bind (p := τ x) (u x h.1) fun r => ih r (h.2 r)
theorem spends_via {c : Q → Bool} {c' : Q' → Bool} {τ : (x : Q) → Prog Q' R' (R x)} {k : ℕ}
    (hτ : ∀ x, Law.Calls c' (τ x) (k * (c x).toNat)) {p : Prog Q R α} {n : ℕ} {P : α → Prop}
    (h : Law.Spends c p n fun a _ => P a) : Law.Spends c' (p.via τ) (k * n) fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have e : k * n = k * (c x).toNat + k * (n - (c x).toNat) := by rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]
    have g (m : ℕ) (q : Prog Q' R' (R x)) (u : Law.Calls c' q m) :
        Law.Spends c' (q.bind fun r => (f r).via τ) (m + k * (n - (c x).toNat)) fun a _ => P a := by
      induction q generalizing m with
      | ret r => exact spends_mono (ih r (h.2 r)) (by omega)
      | draw d j jh => exact fun b hb => jh b m (u b hb)
      | ask y j jh => exact ⟨u.1.trans (by omega), fun r => spends_mono (jh r _ (u.2 r)) (by have := u.1; omega)⟩
    rw [e]; exact g _ _ (hτ x)
end
theorem expand_calls {Z : Type} {V : Z → Type} {c : Z → Bool} {rd : Spot → Prog Z V Stream} {n : ℕ} (h : ∀ p, Law.Calls c (rd p) n)
    (rho : Key) : Law.Calls c (expandA rd rho) (6 * (5 * n)) :=
  calls_each fun _ => calls_each fun _ => Shape.calls_map (h _)
section
variable {Y Z : Type} {RY : Y → Type} {V : Z → Type} {c : Homes V}
theorem via_off {rho₀ : Key} {p : Prog (Y ⊕ Z) (Two RY V) α} (h : Off (fun y => ∃ z, y = .inr z ∧ (c z).isSome) p) :
    p.via (streamed c rho₀) = right (V₀ := fun _ : Spot => Full) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask y k ih =>
    have e := funext fun r => ih r (h.2 r)
    rcases y with y | z
    · exact congrArg (Prog.ask _) e
    · have n : c z = none := Option.not_isSome_iff_eq_none.1 fun u => h.1 ⟨z, rfl, u⟩
      show (streamed c rho₀ (.inr z)).bind _ = _
      rw [streamed, n]
      exact congrArg (Prog.ask _) e
theorem streamed_calls (m : Y ⊕ Spot ⊕ Z → Bool) (n : ℕ) (h : ∀ z, (m (.inr z)).toNat ≤ n) (rho₀ : Key) (z : Z) :
    Law.Calls m (streamed (R := RY) c rho₀ (.inr z)) (30 * n) := by
  rw [streamed]
  cases (c z).filter _ with
  | none => exact ⟨(h _).trans (by omega), fun _ => trivial⟩
  | some x =>
    exact Shape.calls_map (Law.calls_mono (expand_calls (n := n) (fun _ => by exact ⟨h _, fun _ => trivial⟩) x.1) (by omega))
theorem streamed_all (o : Y → Bool) (rho₀ : Key) (y : Y ⊕ Z) :
    Law.Calls (Sum.elim o fun _ => true) (streamed (R := RY) c rho₀ y) (30 * (Sum.elim o (fun _ => true) y).toNat) := by
  rcases y with y | z
  · exact ⟨by simp only [Sum.elim_inl]; omega, fun _ => trivial⟩
  · exact streamed_calls _ 1 (fun _ => le_rfl) rho₀ z
theorem streamed_below (o : Y → Bool) (rho₀ : Key) (y : Y ⊕ Z) :
    Law.Calls (onBelow o) (streamed (R := RY) c rho₀ y) (1 * (onBelow o y).toNat) := by
  rcases y with y | z
  · exact ⟨by simp, fun _ => trivial⟩
  · exact streamed_calls _ 0 (fun _ => le_rfl) rho₀ z
theorem patch_calls (m : Y ⊕ Spot ⊕ Z → Bool) {k : ℕ} (u : ∀ z, (m (.inr z)).toNat ≤ k) (rho A) :
    Law.Calls m (patch (R := RY) (V := V) rho A) (k * 30) :=
  Law.calls_mono (n := 6 * (5 * k)) (calls_each fun _ => calls_each fun _ => by exact ⟨u _, fun _ => trivial⟩) (by omega)
end
section
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
theorem spends_after {t : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} {P : β → Prop} (u : Law.Calls c t m)
    (h : ∀ a, Law.Spends c (f a) n fun b _ => P b) : Law.Spends c (t >>= f) (m + n) fun b _ => P b := by
  induction t generalizing m with
  | ret a => exact spends_mono (h a) (by omega)
  | draw d j jh => exact fun b hb => jh b (u b hb)
  | ask y j jh => exact ⟨u.1.trans (by omega), fun r => spends_mono (jh r (u.2 r)) (by have := u.1; omega)⟩
theorem spends_fmap {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : Law.Spends c p n fun a _ => P (f a)) :
    Law.Spends c (f <$> p) n fun b _ => P b := by
  induction p generalizing n with
  | ret a => exact h
  | draw d j jh => exact fun b hb => jh b (h b hb)
  | ask y j jh => exact ⟨h.1, fun r => jh r (h.2 r)⟩
end
end Rime.Estimates.Wide
