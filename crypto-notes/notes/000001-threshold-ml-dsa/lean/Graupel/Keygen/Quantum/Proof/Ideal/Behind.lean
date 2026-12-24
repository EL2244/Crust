import Graupel.Proof.Top.NumSolvers
/-! # The own calls of a layer behind another layer -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common Common.Hop
open Graupel.Proof.Solver (oracles messages spends_right)
open Graupel.Solver (Counted)
variable {I Q α I' Q' α' I'' Q'' α'' Z β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {D : Layer I R α I' R' α'} {L : Layer I' R' α' I'' R'' α''} {c' : ℕ → ℕ}

theorem spends_all {ι : Type 1} [Nonempty ι] {c : Q → Bool} {p : Prog Q R β} {n : ℕ} {P : ι → β → ℕ → Prop}
    (h : ∀ i, Law.Spends c p n (P i)) : Law.Spends c p n fun b m => ∀ i, P i b m := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b fun i => h i b hb
  | ask x k ih => exact ⟨(h (Classical.arbitrary ι)).1, fun r => ih r fun i => (h i).2 r⟩
variable (L o' o'') in
/-- From the state t the layer makes at most n calls of its own around each program with at most b messages. -/
def Enough (b : ℕ) (t : L.σ) (n : ℕ) : Prop := ∀ p : {p : Prog Q' R' α' // Law.Calls (!o' ·) p b}, L.Mine o' (oracles o'') p.1 t n
variable [Nonempty α'] {K : ℕ}
instance (b : ℕ) : Nonempty {p : Prog Q' R' α' // Law.Calls (!o' ·) p b} := ⟨⟨.ret (Classical.arbitrary _), trivial⟩⟩
theorem Enough.step {b n t x} (h : Enough o' o'' L (b + 1) t n) (hx : ¬ o' x) :
    Law.Spends (oracles o'') (L.host x t) n fun r m => Enough o' o'' L b r.2 m :=
  spends_all fun p => (if_neg hx).mp (h ⟨.ask x fun _ => p.1, by simp [hx], fun _ => by simpa [hx] using p.2⟩)
theorem inner_spends (pr : L.Profile o' o'' c') (one : 1 ≤ K) (two : c' 1 ≤ K) {p : Prog (Q' ⊕ Z) (Two R' V) β} {P P' : β → ℕ → Prop}
    {a b n N : ℕ} {t : L.σ} (u : Law.Spends (oracles o') p a P) (v : Law.Spends (messages o') p b P') (ht : Enough o' o'' L b t n)
    (l : K * a + n ≤ N) : Law.Spends (oracles o'') (p.serve (L.inner V) t) N fun r j =>
      ∃ a b n, P r.1 a ∧ P' r.1 b ∧ Enough o' o'' L b r.2 n ∧ K * a + n ≤ j := by
  induction p generalizing a b n N t with
  | ret y => exact ⟨a, b, n, u, v, ht, l⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) ht l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine spends_right ?_
      have u1 : (o' x).toNat ≤ a := u.1
      have u2 : ∀ r, Law.Spends _ (g r) (a - (o' x).toNat) P := u.2
      have v1 : (!o' x).toNat ≤ b := v.1
      have v2 : ∀ r, Law.Spends _ (g r) (b - (!o' x).toNat) P' := v.2
      cases hx : o' x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' v1
        exact Pass.spends_up (ht.step (by simp [hx])) (by omega) fun r _ j hr lj => ih r.1 (u2 r.1) (v2 r.1) hr (by omega)
      · obtain ⟨f, eq, w⟩ := pr x t hx
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
        rw [Nat.mul_succ] at l
        rw [eq, Law.spends_map]
        exact Law.spends_of_calls (Pass.weigh_plain (w 1)).calls (by omega) fun r j lj => ih r (u2 r) (v2 r) ht
          (by rw [Nat.add_sub_cancel]; omega)
    · have u1 : 1 ≤ a := u.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [Nat.mul_succ] at l
      exact ⟨show 1 ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) ht (show K * a + n ≤ N - 1 by omega)⟩
/-- If L makes at most n calls of its own around each program with b messages, so it does behind D. -/
theorem own_behind (pr : L.Profile o' o'' c') (one : 1 ≤ K) (two : c' 1 ≤ K) {A : I → Prog Q R α} {a b n : ℕ}
    (u : D.Own o (oracles o') A a) (v : D.Own o (messages o') A b) (h : ∀ B, Sends o' B b → L.Own o' (oracles o'') B n) :
    (D.comp L).Own o (oracles o'') A (K * a + n) := by
  have mine (p : Prog Q R α) : ∀ s t a b n N, D.Mine o (oracles o') p s a → D.Mine o (messages o') p s b → Enough o' o'' L b t n →
      K * a + n ≤ N → (D.comp L).Mine o (oracles o'') p (s, t) N := by
    induction p with
    | ret y =>
      exact fun s t a b n N u v ht l => Law.calls_bind.2 ((inner_spends pr one two (Law.calls_iff.1 u) (Law.calls_iff.1 v) ht l).imp
        fun r j ⟨_, _, _, _, _, hr, lj⟩ => Law.calls_iff.2 (spends_right (Law.calls_iff.1
          (Law.calls_mono (hr ⟨.ret r.1, trivial⟩) (by omega)))))
    | draw q g ih => exact fun s t a b n N u v ht l y hy => ih y s t a b n N (u y hy) (v y hy) ht l
    | ask x g ih =>
      intro s t a b n N u v ht l
      unfold Layer.Mine at u v
      show (if o x then _ else _)
      split_ifs at u v ⊢
      · exact fun r => ih r s t a b n N (u r) (v r) ht l
      · exact Law.spends_map.2 ((inner_spends pr one two u v ht l).imp fun r j ⟨a, b, n, u, v, hr, lj⟩ => ih _ _ _ a b n j u v hr lj)
  intro i
  have start : Law.Spends (oracles o'') (L.first i) n fun y m => Enough o' o'' L b y.2 m :=
    spends_all fun p => h (fun _ => p.1) (fun _ => p.2) i
  refine Law.spends_bind.2 (spends_right (Pass.spends_up start (Nat.le_add_left ..) fun y m j hy lj => ?_))
  exact Law.spends_map.2 ((inner_spends pr one two (u y.1) (v y.1) hy (by omega)).imp
    fun r j ⟨a, b, n, u, v, hr, lj⟩ => mine _ _ _ a b n j u v hr lj)
/-- The counts of L pass to its place behind a layer that makes j private calls, and then forwards a call or makes one more. -/
theorem counted_behind {A : I → Prog Q R α} {a b n j k : ℕ} (pr : D.Profile o o' (max · j)) (one : 1 ≤ k)
    (u : D.Own o (oracles o') A a) (v : D.Own o (messages o') A b) (h : ∀ B, Sends o' B b → Counted L o' o'' B k n) :
    Counted (D.comp L) o o'' A (max k j) (k * a + n) := by
  obtain ⟨⟨c, p, e⟩, -⟩ := h (fun _ => .ret (Classical.arbitrary _)) fun _ => trivial
  exact ⟨⟨_, Pass.profile_comp pr p, by simp only [e]⟩, own_behind p one e.le u v fun B s => (h B s).2⟩
end Graupel.Keygen.Quantum
