import Graupel.Adaptive.Quantum.Proof.Tools
/-! # The weight of a layer's own calls, through a chain of layers -/
noncomputable section
namespace Graupel.Falls
open Classical Function Common Common.Hop Graupel.Proof
open Graupel.Proof.Whole (sided Pays byMark)
variable {I Q α β I' Q' α' I'' Q'' α'' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type}

theorem Spent.more {w : Q → ℕ} {p : Prog Q R α} {n n' : ℕ} {A B : α → ℕ → Prop} (h : Spent w p n A) (l : n ≤ n')
    (up : ∀ a m m', A a m → m + (n' - n) ≤ m' → B a m') : Spent w p n' B := by
  induction p generalizing n n' with
  | ret a => exact up a n n' h (by omega)
  | draw d f ih => exact fun b hb => ih b (h b hb) l up
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega) fun a m m' u v => up a m m' u (by have := h.1; omega)⟩
theorem Spent.map {w : Q → ℕ} {p : Prog Q R α} {f : α → β} {n : ℕ} {B : β → ℕ → Prop} (h : Spent w p n fun a m => B (f a) m) :
    Spent w (f <$> p) n B := h.bind fun _ _ u => u
theorem spent_right {w : Q → ℕ} {e n : ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} {A} (h : Spent (sided w e) p n A) :
    Spent (sided w e) (right (V₀ := V₀) p) n A := by
  induction p generalizing n with
  | ret a => exact h
  | draw d f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spent_of_spends {c : Q → Bool} {w : Q → ℕ} (le : ∀ y, w y ≤ (c y).toNat) {p : Prog Q R α} {n n' : ℕ} {A : α → Prop}
    {B : α → ℕ → Prop} (h : Law.Spends c p n fun a _ => A a) (l : n ≤ n') (up : ∀ a m, A a → n' ≤ m + n → B a m) : Spent w p n' B := by
  induction p generalizing n n' with
  | ret a => exact up a n' h (Nat.le_add_right ..)
  | draw d f ih => exact fun b hb => ih b (h b hb) l up
  | ask x f ih =>
    have := le x; have := h.1
    exact ⟨by omega, fun r => ih r (h.2 r) (by omega) fun a m u v => up a m u (by omega)⟩
variable (L : Layer I R α I' R' α') (o : Q → Bool) (w' : Q' ⊕ L.Z → ℕ)
/-- Layer.Mine and Layer.Own, with a weight on each call. -/
def Mines : Prog Q R α → L.σ → ℕ → Prop
  | .ret a, s, n => Whole.Costs w' (L.last a s) n
  | .draw p k, s, n => ∀ b ∈ p.support, Mines (k b) s n
  | .ask x k, s, n => if o x then ∀ r, Mines (k r) s n else Spent w' (L.host x s) n fun r m => Mines (k r.1) r.2 m
def Owns (A : I → Prog Q R α) (n : ℕ) : Prop := ∀ i, Spent w' (L.first i) n fun y m => Mines L o w' (A y.1) y.2 m
/-- Each call x costs at most w x, where φ is set aside for later steps. The first step costs a and the last step b. -/
structure Funded (w : Q → ℕ) (w' : Q' ⊕ L.Z → ℕ) (Inv : L.σ → Prop) (φ : L.σ → ℕ) (a b : ℕ) : Prop where
  first : ∀ i k, Spent w' (L.first i) (a + k) fun y m => Inv y.2 ∧ φ y.2 + k ≤ m
  host : ∀ x s k n, Inv s → φ s + k + w x ≤ n → Spent w' (L.host x s) n fun r m => Inv r.2 ∧ φ r.2 + k ≤ m
  last : ∀ y s, Inv s → Whole.Costs w' (L.last y s) b
variable {L o w'} {A : I → Prog Q R α} {n : ℕ}
theorem Owns.own (h : Owns L o w' A n) {c : Q' ⊕ L.Z → Bool} (le : ∀ y, (c y).toNat ≤ w' y) {N : ℕ} (l : n ≤ N) : L.Own o c A N := by
  have mine (p : Prog Q R α) : ∀ s n, Mines L o w' p s n → L.Mine o c p s n := by
    induction p with
    | ret a => exact fun s n u => Whole.Costs.calls u le
    | draw d f ih => exact fun s n u y hy => ih y s n (u y hy)
    | ask x f ih =>
      intro s n u
      unfold Layer.Mine; unfold Mines at u
      split_ifs at u ⊢
      · exact fun r => ih r s n (u r)
      · exact u.spends le le_rfl fun r m m' e l => Pass.mine_mono (ih r.1 r.2 m e) l
  exact fun i => (h i).spends le l fun y m m' e l => Pass.mine_mono (mine _ _ m e) l
/-- Inv m s n says that n pays for m more messages. -/
theorem owns_run (Inv : ℕ → L.σ → ℕ → Prop) {M : ℕ}
    (host : ∀ x m s n, ¬ o x → Inv (m + 1) s n → Spent w' (L.host x s) n fun r j => Inv m r.2 j)
    (last : ∀ a m s n, Inv m s n → Whole.Costs w' (L.last a s) n) (sends : Sends o A M)
    (first : ∀ i, Spent w' (L.first i) n fun y j => Inv M y.2 j) : Owns L o w' A n := by
  have mine (p : Prog Q R α) : ∀ m s n, Law.Calls (!o ·) p m → Inv m s n → Mines L o w' p s n := by
    induction p with
    | ret a => exact fun m s n _ v => last a m s n v
    | draw d f ih => exact fun m s n u v y hy => ih y m s n (u y hy) v
    | ask x f ih =>
      intro m s n ⟨u1, u2⟩ v
      unfold Mines
      split_ifs with hx
      · exact fun r => ih r m s n (by simpa [hx] using u2 r) v
      · simp only [hx, Bool.not_false, Bool.toNat_true] at u1 u2
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' u1
        exact (host x m s n hx v).mono fun r j e => ih r.1 m r.2 j (u2 r.1) e
  exact fun i => (first i).mono fun y j e => mine _ M _ j (sends y.1) e
variable {w : Q → ℕ} {Inv : L.σ → Prop} {φ : L.σ → ℕ} {a b : ℕ}
theorem Funded.owns (h : Funded L w w' Inv φ a b) {m p : ℕ} (sends : Sends o A m) (l : ∀ x, ¬ o x → w x ≤ p) :
    Owns L o w' A (a + (p * m + b)) :=
  owns_run (fun m s n => Inv s ∧ φ s + (p * m + b) ≤ n)
    (fun x m s n hx v => h.host x s _ n v.1 (by have := l x hx; have := v.2; rw [Nat.mul_succ] at this; omega))
    (fun y _ s _ v => (h.last y s v.1).mono (by omega)) sends fun i => h.first i _
theorem _root_.Graupel.Proof.Whole.Pays.funded {w' : Q' → ℕ} {e : ℕ} (h : Pays L w' e w a b) :
    Funded L w (sided w' e) (fun _ => True) (fun _ => 0) a b :=
  ⟨fun i k => spent_of (h.first i) (leaves_true _) (by omega) fun _ _ _ _ => ⟨trivial, by omega⟩,
    fun x s _ _ _ _ => spent_of (h.host x s) (leaves_true _) (by omega) fun _ _ _ _ => ⟨trivial, by omega⟩, fun y s _ => h.last y s⟩
/-- A layer whose routines weigh 1 and whose other steps make at most k oracle calls. -/
theorem funded_steps {o' : Q' → Bool} {c : ℕ → ℕ} {k e : ℕ} (pr : L.Profile o o' c) (one : c 1 ≤ 1) (le : e ≤ 1)
    (st : L.Steps o (Sum.elim o' fun _ => true) Inv k) : Funded L (byMark o 1 k) (sided (byMark o' 1 0) e) Inv (fun _ => 0) k k := by
  have low : ∀ y : Q' ⊕ L.Z, sided (byMark o' 1 0) e y ≤ (Sum.elim o' (fun _ => true) y).toNat := by
    rintro (y | y)
    · show byMark o' 1 0 y ≤ (o' y).toNat; unfold byMark; cases o' y <;> rfl
    · exact le
  refine ⟨fun i j => spent_of_spends low (st.first i) (by omega) fun _ _ u _ => ⟨u, by omega⟩, fun x s j n v l => ?_,
    fun y s v => (Whole.costs_of_calls (d := 1) (st.last y s v) fun y => by simpa using low y).mono (by omega)⟩
  unfold byMark at l
  split_ifs at l with hx
  · obtain ⟨f, eq, wf⟩ := pr x s hx
    rw [eq]
    exact Spent.map (spent_of (Whole.costs_weigh (wf 1) le) (leaves_true _) (by omega) fun _ _ _ _ => ⟨v, by omega⟩)
  · exact spent_of_spends low (st.host x s hx v) (by omega) fun _ _ u _ => ⟨u, by omega⟩
variable {L' : Layer I' R' α' I'' R'' α''} {u : Q' → ℕ} {u' : Q'' → ℕ} {e : ℕ} {Inv : L'.σ → Prop} {φ : L'.σ → ℕ}
theorem Funded.inner (h : Funded L' u (sided u' e) Inv φ a b) {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P : β → ℕ → Prop} {d N : ℕ} {t : L'.σ}
    (s : Spent (sided u e) p n P) (ht : Inv t) (l : φ t + n + d ≤ N) :
    Spent (sided u' e) (p.serve (L'.inner V₀) t) N fun r j => ∃ n, P r.1 n ∧ Inv r.2 ∧ φ r.2 + n + d ≤ j := by
  induction p generalizing n N t with
  | ret y => exact ⟨n, s, ht, l⟩
  | draw q g ih => exact fun y hy => ih y (s y hy) ht l
  | ask y g ih =>
    rcases y with x | z
    · have s1 : u x ≤ n := s.1
      exact (spent_right (h.host x t (n - u x + d) N ht (by omega))).bind fun r j v => ih r.1 (s.2 r.1) v.1 (by
        show φ r.2 + (n - u x) + d ≤ j; have := v.2; omega)
    · have s1 : e ≤ n := s.1
      exact ⟨show e ≤ N by omega, fun r => ih r (s.2 r) ht (show φ t + (n - e) + d ≤ N - e by omega)⟩
theorem Owns.comp (g : Owns L o (sided u e) A n) (h : Funded L' u (sided u' e) Inv φ a b) :
    Owns (L.comp L') o (sided u' e) A (a + (n + b)) := by
  have mine (p : Prog Q R α) : ∀ s t n N, Mines L o (sided u e) p s n → Inv t → φ t + n + b ≤ N →
      Mines (L.comp L') o (sided u' e) p (s, t) N := by
    induction p with
    | ret y =>
      exact fun s t n N v ht l => Spent.costs (P := fun _ _ => True) ((h.inner (spent_of v (leaves_true _) le_rfl
        (P := fun _ _ => True) fun _ _ _ _ => trivial) ht l).bind fun r j ⟨_, _, hr, lj⟩ =>
          spent_right (spent_of (h.last r.1 r.2 hr) (leaves_true _) (by omega) fun _ _ _ _ => trivial))
    | draw q f ih => exact fun s t n N v ht l y hy => ih y s t n N (v y hy) ht l
    | ask x f ih =>
      intro s t n N v ht l
      unfold Mines at v
      split_ifs at v with hx
      · exact (if_pos hx).mpr fun r => ih r s t n N (v r) ht l
      · exact (if_neg hx).mpr (Spent.map ((h.inner v ht l).mono fun r j ⟨n, v, hr, lj⟩ => ih _ _ _ n j v hr lj))
  exact fun i => (spent_right (h.first i (n + b))).bind fun y j v =>
    Spent.map ((h.inner (d := b) (g y.1) v.1 (by have := v.2; omega)).mono fun r j ⟨n, v, hr, lj⟩ => mine _ _ _ n j v hr lj)
end Graupel.Falls
