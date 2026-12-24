import Gyre.Async.Quantum.Proof.Attackers.Below
noncomputable section
namespace Quantum
open Classical Function Common
variable {I U Q A G Z α α' β γ : Type} {R : Q → Type} {RA : A → Type} {RG : G → Type} {V : Z → Type}
variable {w : Code' U A RA α' G RG β} {a : A → Bool} {pass : Bool → (x : A) → Prog G RG (RA x)} {f c l l' : ℕ}

theorem spends_left (ok : w.Ok a pass f c l l') (hp : ∀ b x, a x → Bills (pass b x) 1 fun _ => True) (hc : 1 ≤ c)
    (μ : G → Bool) {J B : ℕ} {P : γ → ℕ → Prop} {q : Prog (A ⊕ Z) (Two RA V) γ} {n m j : ℕ} {t : w.σ}
    (u : Law.Spends Sum.isLeft q n P) (ht : w.Inv t j) (hJ : j + n ≤ J) (hm : c * n + B ≤ m) :
    Law.Spends (Sum.elim μ fun _ => false) (q.serve (beside w.host) t) m fun r m' => ∃ n j,
      P r.1 n ∧ w.Inv r.2 j ∧ j + n ≤ J ∧ c * n + B ≤ m' := by
  induction q generalizing n m j t with
  | ret y => exact ⟨n, j, u, ht, hJ, hm⟩
  | draw p k ih => exact fun b hb => ih b (u b hb) ht hJ hm
  | ask x k ih =>
    rcases x with x | z
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel u.1).symm⟩
      refine spends_bind.2 (spends_imp ((ok.step hp hc x ht).up.spends _ (X := c * n + B) (by
        rw [Nat.mul_succ] at hm; omega)) fun r m' v => ih r.1 (n := n) (u.2 r.1) v.1 (by omega) v.2)
    · exact ⟨Nat.zero_le _, fun v => ih v (n := n) (u.2 v) ht hJ hm⟩
variable {K : Keeps R RA}
theorem under_left (ok : w.Ok a pass f c l l') (hp : ∀ b x, a x → Bills (pass b x) 1 fun _ => True) (hc : 1 ≤ c)
    (v : U → Wrap K I α α') {o : Q → Bool} (μ : G → Bool) {J : ℕ} (p : Prog Q R α) {u : U} {s : (v u).σ} {t : w.σ}
    {n j m : ℕ} (h : (v u).Own o Sum.isLeft p s n) (ht : w.Inv t j) (hJ : j + n ≤ J) (hm : c * n + (l + l' * J) ≤ m) :
    (w.under pass v).Own o (Sum.elim μ fun _ => false) p ⟨u, s, t⟩ m := by
  induction p generalizing s t n j m with
  | ret y =>
    refine ⟨h.1, calls_of_spends (P := fun _ _ => True) (spends_bind.2 (spends_imp (spends_left ok hp hc μ
      (spends_of_calls' h.2) ht hJ hm) fun r m' ⟨_, j', _, h, hj, hm'⟩ => ?_))⟩
    have := Nat.mul_le_mul_left l' (show j' ≤ J by omega)
    exact spends_imp ((ok.last r.1 r.2 j' h).up.spends _ (X := 0) (by omega)) fun _ _ _ => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) ht hJ hm
  | ask x k ih =>
    by_cases hx : o x
    · have v₁ := (if_pos hx).mp h
      exact (if_pos hx).mpr ⟨v₁.1, fun r => ih r (v₁.2 r) ht hJ hm⟩
    · exact (if_neg hx).mpr (spends_map'.2 (spends_imp (spends_left ok hp hc μ ((if_neg hx).mp h) ht hJ hm)
        fun r m' ⟨_, _, h₁, h, hj, hm'⟩ => ih _ h₁ h hj hm'))
end Quantum
