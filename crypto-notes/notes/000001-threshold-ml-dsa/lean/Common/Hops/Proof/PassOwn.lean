import Common.Hops.Statement.Layers
/-! # Counts of a layer's own calls -/
noncomputable section
namespace Common.Hop.Pass
open Classical Function
variable {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type}

theorem spends_up {c : Q → Bool} {p : Prog Q R β} {P P' : β → ℕ → Prop} {n n' : ℕ} (h : Law.Spends c p n P) (l : n ≤ n')
    (up : ∀ b m m', P b m → m + (n' - n) = m' → P' b m') : Law.Spends c p n' P' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (h.add d).imp fun b m ⟨j, e, e'⟩ => up b j m e (by omega)
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool}
theorem mine_mono {p : Prog Q R α} {s : L.σ} {n n' : ℕ} (h : L.Mine o c p s n) (l : n ≤ n') : L.Mine o c p s n' := by
  induction p generalizing s n n' with
  | ret a => exact Law.calls_mono h l
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    unfold Layer.Mine at h ⊢
    split_ifs at h ⊢
    · exact fun r => ih r (h r) l
    · exact spends_up h l fun b m m' e e' => ih _ e (by omega)
theorem mine_of_steps {Inv : L.σ → Prop} {w : ℕ} (u : L.Steps o c Inv w) {p : Prog Q R α} {s : L.σ} {N : ℕ}
    (h : Law.Calls (!o ·) p N) (i : Inv s) : L.Mine o c p s (w * (N + 1)) := by
  induction p generalizing s N with
  | ret a => exact Law.calls_mono (u.last a s i) (Nat.le_mul_of_pos_right _ N.succ_pos)
  | draw q k ih => exact fun b hb => ih b (h b hb) i
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => by simpa [hx] using ih r (h2 r) i
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact spends_up (u.host x s hx i) (Nat.le_mul_of_pos_right _ (by omega)) fun b m m' e e' =>
        mine_mono (ih _ (h2 _) e) (by simp only [Nat.add_sub_cancel, Nat.mul_add] at e' ⊢; omega)
theorem mine_of_budget {left : L.σ → ℕ → ℕ} {N₀ n : ℕ} (u : L.Budget o c left N₀ n) {p : Prog Q R α} {s : L.σ} {N : ℕ}
    (h : Law.Calls (!o ·) p N) : L.Mine o c p s (left s N) := by
  induction p generalizing s N with
  | ret a => exact u.last a s N
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => by simpa [hx] using ih r (h2 r)
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact (u.host x s N hx).imp fun b m e => mine_mono (ih _ (h2 _)) e
theorem owns : Owns := by
  intro I Q α I' Q' α' R R' L o c A N h
  refine ⟨fun Inv w u i => ?_, fun left n u i => ?_, fun n n' l u i => ?_⟩
  · exact spends_up (u.first i) (Nat.le_mul_of_pos_right _ (by omega)) fun b m m' e e' =>
      mine_mono (mine_of_steps u (h _) e) (by simp only [Nat.mul_add] at e' ⊢; omega)
  · exact (u.first i).imp fun b m e => mine_mono (mine_of_budget u (h _)) e
  · exact spends_up (u i) l fun b m m' e e' => mine_mono e (by omega)
end Common.Hop.Pass
