import GyreHelped.Engine.Statement.Draws
import GyreHelped.Engine.Proof.Leaves
import Common.Tools.Prog
/-! # Costs of draws and calls -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- On every path the draws, by their bits, and the calls, by their weights `w`, cost at most `n`. -/
def Cost (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw μ k, n => ∃ b ≤ n, μ.support.encard ≤ 2 ^ b ∧ ∀ x, Cost w (k x) (n - b)
  | .ask x k, n => w x ≤ n ∧ ∀ r, Cost w (k r) (n - w x)
variable {w : Q → ℕ} {w' : Q' → ℕ}
theorem Cost.mono {c : Prog Q R α} {n m : ℕ} (h : Cost w c n) (e : n ≤ m) : Cost w c m := by
  induction c generalizing n m with
  | ret a => trivial
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, by omega, hs, fun x => ih x (h x) (by omega)⟩
  | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (by omega)⟩
theorem Cost.pure (a : α) (n : ℕ) : Cost w (Pure.pure a : Prog Q R α) n := trivial
theorem Cost.bind {c : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Cost w c n) (hf : ∀ a, Cost w (f a) m) :
    Cost w (c >>= f) (n + m) := by
  induction c generalizing n with
  | ret a => exact (hf a).mono (Nat.le_add_left ..)
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, by omega, hs, fun x => (ih x (h x)).mono (by omega)⟩
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem Cost.free {c : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} (h : Cost w c 0) (hf : ∀ a, Cost w (f a) m) :
    Cost w (c >>= f) m := (h.bind hf).mono (by omega)
theorem Cost.map {c : Prog Q R α} {n : ℕ} (h : Cost w c n) (f : α → β) : Cost w (f <$> c) n :=
  (h.bind (m := 0) fun _ => trivial)
theorem Cost.call (x : Q) {n : ℕ} (h : w x ≤ n) : Cost w (Common.call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem Cost.sample {μ : PMF α} {b : ℕ} (h : μ.support.encard ≤ 2 ^ b) : Cost w (Common.sample μ : Prog Q R α) b :=
  ⟨b, le_rfl, h, fun _ => trivial⟩
theorem Cost.each {n a : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Cost w (f i) a) : Cost w (Common.each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Cost.mono (n := a + (n * a + 0)) ?_ (by nlinarith)
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _ _
theorem Cost.mapM {a : ℕ} {f : β → Prog Q R α} (h : ∀ i, Cost w (f i) a) (l : List β) : Cost w (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    refine Cost.mono (n := a + (l.length * a + 0)) ?_ (by rw [List.length_cons]; nlinarith)
    exact (h x).bind fun _ => ih.bind fun _ => .pure _ _
theorem Cost.foldlM {f : β → α → Prog Q R β} (h : ∀ k a, Cost w (f k a) 0) (l : List α) (k : β) : Cost w (l.foldlM f k) 0 := by
  induction l generalizing k with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (h k x).free ih
theorem Cost.serve {c : Prog Q R α} {n : ℕ} (h : Cost w c n) {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hg : ∀ x s, Cost w' (g x s) (w x)) (s : σ) : Cost w' (c.serve g s) n := by
  induction c generalizing n s with
  | ret a => trivial
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x) s⟩
  | ask x k ih => exact ((hg x s).bind fun r => ih r.1 (h.2 r.1) r.2).mono (by have := h.1; omega)
theorem Cost.left {c : Prog Q R α} {n : ℕ} (h : Cost w c n) :
    Cost (Sum.elim w fun _ => 0) (c.via fun x => Common.call (R := Two R V) (.inl x)) n := by
  induction c generalizing n with
  | ret a => trivial
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x)⟩
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Cost.draws {c : Prog Q R α} {n : ℕ} (h : Cost w c n) : Draws c n := by
  induction c generalizing n w with
  | ret a => trivial
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x)⟩
  | ask x k ih => exact fun r => ih r ((h.2 r).mono (Nat.sub_le ..))
theorem Cost.of_draws {c : Prog Q R α} {n : ℕ} (h : Draws c n) : Cost (fun _ => 0) c n := by
  induction c generalizing n with
  | ret a => trivial
  | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x)⟩
  | ask x k ih => exact ⟨Nat.zero_le _, fun r => ih r (h r)⟩
theorem Cost.add_calls {c : Prog Q R α} {n m : ℕ} (h : Cost w c n) {o : Q → Bool} (ho : c.Calls o m) (k : ℕ) :
    Cost (fun x => w x + k * (o x).toNat) c (n + k * m) := by
  induction c generalizing n m with
  | ret a => trivial
  | draw μ f ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, by omega, hs, fun x => (ih x (h x) (ho x)).mono (by omega)⟩
  | ask x f ih =>
    have h1 := h.1
    have h2 := Nat.mul_le_mul_left k ho.1
    exact ⟨by dsimp only; omega, fun r => (ih r (h.2 r) (ho.2 r)).mono (by dsimp only; rw [Nat.mul_sub]; omega)⟩
/-- Private oracles cost the bits of each entry at each call. -/
theorem Cost.aside {ν : (z : Z) → PMF (V z)} {u : Z → ℕ} (hν : ∀ z, (ν z).support.encard ≤ 2 ^ u z)
    {c : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ} (h : Cost (Sum.elim w u) c n) : Cost w (Common.aside ν c) n := by
  refine (h.serve (fun x T => ?_) _).map _
  rcases x with x | z
  · exact (Cost.call x le_rfl).map _
  · simp only [keeps]
    split
    · trivial
    · exact (Cost.sample (hν z)).map _

theorem exists_leaf (hR : ∀ x, Nonempty (R x)) {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) : ∃ a, P a := by
  induction c with
  | ret a => exact ⟨a, h⟩
  | draw μ k ih => exact ih _ (h μ.support_nonempty.some)
  | ask x k ih => exact ih _ (h (hR x).some)
theorem leaves_both {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw μ k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
/-- Passes each call on, and notes the entries that are read. -/
def note : (x : Q ⊕ Z) → Finset Z → Prog (Q ⊕ Z) (Two R V) (Two R V x × Finset Z)
  | .inl x, S => (·, S) <$> call (R := Two R V) (.inl x)
  | .inr z, S => (·, insert z S) <$> call (R := Two R V) (.inr z)
theorem note_grows (c : Prog (Q ⊕ Z) (Two R V) α) (S : Finset Z) : Leaves (fun y => S ⊆ y.2) (c.serve note S) := by
  induction c generalizing S with
  | ret a => exact Subset.refl S
  | draw μ k ih => exact fun b => ih b S
  | ask x k ih =>
    rcases x with x | z
    · exact fun r => ih r S
    · exact fun r => leaves_mono (ih r (insert z S)) fun y hy => (subset_insert z S).trans hy
/-- Private oracles cost the bits of each entry once. -/
theorem Cost.once (hR : ∀ x, Nonempty (Two R V x)) {ν : (z : Z) → PMF (V z)} {u : Z → ℕ}
    (hν : ∀ z, (ν z).support.encard ≤ 2 ^ u z) {c : Prog (Q ⊕ Z) (Two R V) α} {n k : ℕ} (h : Cost (Sum.elim w fun _ => 0) c n)
    {S : Finset Z} (hk : Leaves (fun y => ∑ z ∈ y.2, u z ≤ k + ∑ z ∈ S, u z) (c.serve note S)) {T : (z : Z) → Option (V z)}
    (hT : ∀ z, z ∈ S ↔ T z ≠ none) : Cost w (c.serve (keeps ν) T) (n + k) := by
  induction c generalizing n k S T with
  | ret a => trivial
  | draw μ f ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, by omega, hs, fun x => (ih x (h x) (hk x) hT).mono (by omega)⟩
  | ask x f ih =>
    rcases x with x | z
    · have h1 : w x ≤ n := h.1
      exact ⟨by omega, fun r => (ih r (h.2 r) (hk r) hT).mono (by show n - w x + k ≤ _; omega)⟩
    · have hk' : ∀ r, Leaves (fun y => ∑ z ∈ y.2, u z ≤ k + ∑ z ∈ S, u z) ((f r).serve note (insert z S)) := hk
      show Cost w ((keeps ν (.inr z) T).bind _) _
      cases e : T z with
      | some v =>
        have hz : z ∈ S := (hT z).2 (by simp [e])
        simp only [keeps, e]
        have := hk' v
        rw [insert_eq_of_mem hz] at this
        exact ih v (h.2 v) this hT
      | none =>
        have hz : z ∉ S := fun a => (hT z).1 a e
        obtain ⟨y, hy, hy'⟩ := exists_leaf hR (leaves_both (hk' (hR (.inr z)).some) (note_grows _ _))
        have := sum_le_sum_of_subset (f := u) hy'
        rw [sum_insert hz] at this
        simp only [keeps, e]
        refine ⟨u z, by omega, hν z, fun v => (ih v (k := k - u z) (h.2 v)
          (leaves_mono (hk' v) fun y hy => by rw [sum_insert hz]; omega)
          (T := update T z (some v)) fun x => ?_).mono (by show n - 0 + _ ≤ _; omega)⟩
        by_cases hx : x = z
        · subst hx; simp
        · simp [hx, hT x]

theorem encard_le [Finite α] (μ : PMF α) {k : ℕ} (h : Nat.card α ≤ q ^ k) : μ.support.encard ≤ 2 ^ (23 * k) := by
  have h1 : q ^ k ≤ 2 ^ (23 * k) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num [q]) k
  refine (Set.encard_le_encard (Set.subset_univ _)).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_natCard]
  exact_mod_cast h.trans h1
end GyreHelped.Engine.Lazy
