import Glaze.Game.Statement.Streams
import Common.Tools.Same
/-! # Values drawn first and fed in order -/
noncomputable section
namespace Glaze.Game.Streams
open Common Classical Function
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path at most `n` draws have the type `β`, and each of them is a draw from `l`. -/
def Takes (l : PMF β) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw (β := γ) p k, n => if β = γ then HEq l p ∧ 0 < n ∧ ∀ b, Takes l (k b) (n - 1) else ∀ b, Takes l (k b) n
  | .ask _ k, n => ∀ r, Takes l (k r) n
theorem takes_self {l p : PMF β} {k : β → Prog Q R α} {n} : Takes l (.draw p k) n ↔ l = p ∧ 0 < n ∧ ∀ b, Takes l (k b) (n - 1) := by
  simp only [Takes, if_true, heq_eq_eq]
theorem takes_other {l : PMF β} {p : PMF γ} {k : γ → Prog Q R α} {n} (h : β ≠ γ) : Takes l (.draw p k) n ↔ ∀ b, Takes l (k b) n := by
  simp only [Takes, if_neg h]

/-! ## Rewriting -/
section
variable (v : ℕ → β) (m : ℕ)
theorem feed_self (p : PMF β) (k : β → Prog Q R α) : feed v (.draw p k) m = feed v (k (v m)) (m + 1) := by
  rw [feed, dif_pos rfl]
theorem feed_other (h : β ≠ γ) (p : PMF γ) (k : γ → Prog Q R α) : feed v (.draw p k) m = .draw p fun b => feed v (k b) m := by
  rw [feed, dif_neg h]
theorem feed_pure (a : α) : feed v (pure a : Prog Q R α) m = pure a := rfl
theorem feed_call_bind (x : Q) (f : R x → Prog Q R α) : feed v (call x >>= f) m = call x >>= fun r => feed v (f r) m := rfl
theorem feed_sample_bind (l : PMF β) (f : β → Prog Q R α) : feed v (sample l >>= f) m = feed v (f (v m)) (m + 1) := feed_self ..
theorem feed_sample (l : PMF β) : feed v (sample l : Prog Q R β) m = pure (v m) := feed_self ..
theorem feed_other_bind (h : β ≠ γ) (l : PMF γ) (f : γ → Prog Q R α) :
    feed v (sample l >>= f) m = sample l >>= fun b => feed v (f b) m := feed_other v m h ..
theorem feed_ite (c : Prop) [Decidable c] (p p' : Prog Q R α) : feed v (if c then p else p') m = if c then feed v p m else feed v p' m := by
  split <;> rfl
theorem feed_map (f : α → γ) (p : Prog Q R α) : feed v (f <$> p) m = f <$> feed v p m := by
  induction p generalizing m with
  | ret a => rfl
  | @draw δ l k ih =>
    by_cases h : β = δ
    · subst h; exact (feed_self ..).trans ((ih ..).trans (congrArg _ (feed_self ..).symm))
    · exact (feed_other v m h ..).trans ((congrArg _ (funext fun b => ih b m)).trans (congrArg (f <$> ·) (feed_other v m h ..)).symm)
  | ask x k ih => exact congrArg _ (funext fun r => ih r m)
theorem feed_noDraw_bind {p : Prog Q R α} (h : NoDraw p) (f : α → Prog Q R γ) : feed v (p >>= f) m = p >>= fun a => feed v (f a) m := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => exact congrArg _ (funext fun r => ih r (h r))
theorem feed_shift (p : Prog Q R α) : feed v p (m + 1) = feed (fun j => v (j + 1)) p m := by
  induction p generalizing m with
  | ret a => rfl
  | @draw δ l k ih =>
    by_cases h : β = δ
    · subst h; rw [feed_self, feed_self, ih]
    · rw [feed_other _ _ h, feed_other _ _ h]; simp only [ih]
  | ask x k ih => exact congrArg _ (funext fun r => ih r m)
theorem feed_via {g : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, NoDraw (g x)) (p : Prog Q R α) : feed v (p.via g) m = (feed v p m).via g := by
  induction p generalizing m with
  | ret a => rfl
  | @draw δ l k ih =>
    by_cases e : β = δ
    · subst e; exact (feed_self ..).trans ((ih ..).trans (congrArg _ (feed_self ..).symm))
    · exact (feed_other v m e ..).trans ((congrArg _ (funext fun b => ih b m)).trans (congrArg (Prog.via g) (feed_other v m e ..)).symm)
  | ask x k ih => exact (feed_noDraw_bind v m (h x) _).trans (congrArg _ (funext fun r => ih r m))
end

/-! ## Counting draws -/
namespace Takes
variable {l : PMF β} {p : Prog Q R α} {n m : ℕ}
theorem mono (h : Takes l p n) (le : n ≤ m) : Takes l p m := by
  induction p generalizing n m with
  | ret a => trivial
  | @draw δ q k ih =>
    by_cases e : β = δ
    · subst e; obtain ⟨a, b, c⟩ := takes_self.1 h
      exact takes_self.2 ⟨a, by omega, fun x => ih x (c x) (by omega)⟩
    · exact (takes_other e).2 fun x => ih x ((takes_other e).1 h x) le
  | ask x k ih => exact fun r => ih r (h r) le
theorem pure (a : α) (n : ℕ) : Takes l (pure a : Prog Q R α) n := trivial
theorem bind {f : α → Prog Q R γ} (h : Takes l p n) (hf : ∀ a, Takes l (f a) m) : Takes l (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (hf a).mono (Nat.le_add_left ..)
  | @draw δ q k ih =>
    by_cases e : β = δ
    · subst e; obtain ⟨a, b, c⟩ := takes_self.1 h
      exact takes_self.2 ⟨a, by omega, fun x => (ih x (c x)).mono (by omega)⟩
    · exact (takes_other e).2 fun x => ih x ((takes_other e).1 h x)
  | ask x k ih => exact fun r => ih r (h r)
theorem bind_le {f : α → Prog Q R γ} {c : ℕ} (h : Takes l p n) (hf : ∀ a, Takes l (f a) m) (le : n + m ≤ c) : Takes l (p >>= f) c :=
  (h.bind hf).mono le
theorem map {f : α → γ} (h : Takes l p n) : Takes l (f <$> p) n := h.bind (m := 0) fun _ => trivial
theorem call (x : Q) (n : ℕ) : Takes l (call x : Prog Q R (R x)) n := fun _ => trivial
theorem sample (l : PMF β) : Takes l (sample l : Prog Q R β) 1 := takes_self.2 ⟨rfl, Nat.one_pos, fun _ => trivial⟩
theorem other (h : β ≠ γ) (q : PMF γ) (n : ℕ) : Takes l (Common.sample q : Prog Q R γ) n := (takes_other h).2 fun _ => trivial
theorem ite {c : Prop} [Decidable c] {p' : Prog Q R α} (h : Takes l p n) (h' : Takes l p' n) : Takes l (if c then p else p') n := by
  split <;> assumption
theorem each {c : ℕ} {f : Fin c → Prog Q R α} (h : ∀ j, Takes l (f j) n) : Takes l (each c f) (c * n) := by
  induction c with
  | zero => trivial
  | succ c ih => exact (h 0).bind_le (fun _ => (ih fun j => h j.succ).bind (m := 0) fun _ => trivial) (by rw [Nat.succ_mul]; omega)
theorem of_noDraw (h : NoDraw p) (n : ℕ) : Takes l p n := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem noDraw_bind {f : α → Prog Q R γ} (h : NoDraw p) (hf : ∀ a, Takes l (f a) n) : Takes l (p >>= f) n :=
  (of_noDraw h 0).bind_le hf (Nat.zero_add n).le
theorem via {g : (x : Q) → Prog Q' R' (R x)} (h : Takes l p n) (hg : ∀ x, Takes l (g x) 0) : Takes l (p.via g) n := by
  induction p generalizing n with
  | ret a => trivial
  | @draw δ q k ih =>
    by_cases e : β = δ
    · subst e; obtain ⟨a, b, c⟩ := takes_self.1 h
      exact takes_self.2 ⟨a, b, fun x => ih x (c x)⟩
    · exact (takes_other e).2 fun x => ih x ((takes_other e).1 h x)
  | ask x k ih => exact (hg x).bind_le (fun r => ih r (h r)) (Nat.zero_add n).le
/-- Feeding other values adds no draw. -/
theorem feed (h : Takes l p n) (v : ℕ → γ) (m : ℕ) : Takes l (feed v p m) n := by
  induction p generalizing n m with
  | ret a => trivial
  | @draw δ q k ih =>
    have all (b) : Takes l (k b) n := by
      by_cases e : β = δ
      · subst e; exact ((takes_self.1 h).2.2 b).mono (Nat.sub_le ..)
      · exact (takes_other e).1 h b
    by_cases c : γ = δ
    · subst c; rw [feed_self]; exact ih _ (all _) _
    rw [feed_other _ _ c]
    by_cases e : β = δ
    · subst e; obtain ⟨a, b, d⟩ := takes_self.1 h
      exact takes_self.2 ⟨a, b, fun x => ih x (d x) m⟩
    · exact (takes_other e).2 fun x => ih x (all x) m
  | ask x k ih => exact fun r => ih r (h r) m
/-- A program with no draw and at most `n` marked calls, each answered by at most one draw. The calls lie in `A`. -/
theorem serve_on {o : Q → Bool} {A : Q → Prop} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (hH : ∀ x, A x → ∀ s, Takes l (H x s) (o x).toNat)
    (d : NoDraw p) (a : p.Calls (fun x => decide (¬ A x)) 0) (c : p.Calls o n) (s : σ) : Takes l (p.serve H s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact d.elim
  | ask x k ih =>
    have i : A x := by_contra fun i => by simpa [i] using a.1
    exact (hH x i s).bind_le (fun r => ih r.1 (d r.1) (by simpa using a.2 r.1) (c.2 r.1) r.2) (by have := c.1; omega)
theorem serve {o : Q → Bool} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (hH : ∀ x s, Takes l (H x s) (o x).toNat)
    (d : NoDraw p) (c : p.Calls o n) (s : σ) : Takes l (p.serve H s) n :=
  serve_on (A := fun _ => True) (fun x _ => hH x) d (by simpa using Prog.Calls.none p 0) c s
end Takes

/-! ## What a program reads of the values -/
variable {l : PMF β} {p : Prog Q R α} {n : ℕ}
theorem feed_congr (h : Takes l p n) {v v' : ℕ → β} {m : ℕ} (e : ∀ j < n, v (m + j) = v' (m + j)) : feed v p m = feed v' p m := by
  induction p generalizing n m with
  | ret a => rfl
  | @draw δ q k ih =>
    by_cases c : β = δ
    · subst c; obtain ⟨-, b, d⟩ := takes_self.1 h
      rw [feed_self, feed_self, show v m = v' m from e 0 b]
      exact ih _ (d _) fun j lt => by simpa only [Nat.add_assoc] using e (1 + j) (by omega)
    · rw [feed_other _ _ c, feed_other _ _ c]
      exact congrArg _ (funext fun b => ih b ((takes_other c).1 h b) e)
  | ask x k ih => exact congrArg _ (funext fun r => ih r (h r) e)
theorem feed_zero_bind (h : Takes l p 0) (v : ℕ → β) (m : ℕ) (f : α → Prog Q R γ) : feed v (p >>= f) m = p >>= fun a => feed v (f a) m := by
  induction p with
  | ret a => rfl
  | @draw δ q k ih =>
    by_cases c : β = δ
    · subst c; exact absurd (takes_self.1 h).2.1 (lt_irrefl 0)
    · exact (feed_other v m c ..).trans (congrArg _ (funext fun b => ih b ((takes_other c).1 h b)))
  | ask x k ih => exact congrArg _ (funext fun r => ih r (h r))
theorem feed_zero (h : Takes l p 0) (v : ℕ → β) (m : ℕ) : feed v p m = p := by
  simpa only [feed_pure, bind_pure] using feed_zero_bind h v m pure
theorem feed_noDraw (v : ℕ → β) (m : ℕ) (h : NoDraw p) : feed v p m = p := by
  simpa only [feed_pure, bind_pure] using feed_noDraw_bind v m h pure
/-- **Values drawn first and fed in order are the draws of the program.** -/
theorem feed_same' (h : Takes l p n) {f : (Fin n → β) → ℕ → β} (e : ∀ x (j : Fin n), f x j = x j) :
    (sample (each n fun _ => l) >>= fun x => feed (f x) p 0).Same p := by
  induction p generalizing n with
  | ret a => exact Prog.Same.sample_const _ _
  | @draw δ q k ih =>
    by_cases c : β = δ
    · subst c; obtain ⟨rfl, b, d⟩ := takes_self.1 h
      obtain _ | n := n
      · exact absurd b (lt_irrefl 0)
      refine (Prog.Same.sample_bind l _ _).trans (.right (sample l) fun a => (Prog.Same.sample_bind _ _ _).trans ?_)
      refine (Prog.Same.right _ fun w => (Prog.Same.sample_pure _ _).trans (.of_eq ?_)).trans
        (ih a (d a) (f := fun w j => f (Fin.cons a w) (j + 1)) fun w j => e (Fin.cons a w) j.succ)
      rw [feed_self, feed_shift, show f (Fin.cons a w) 0 = a from e (Fin.cons a w) 0]
    · simp only [feed_other _ _ c]
      exact (Prog.Same.sample_swap _ q _).trans (.right (sample q) fun b => ih b ((takes_other c).1 h b) e)
  | ask x k ih => exact (Prog.Same.sample_comm _ (call x) _).trans (.call_right x fun r => ih r (h r) e)
theorem feed_same [Zero β] (h : Takes l p n) : (sample (each n fun _ => l) >>= fun x => feed (along x) p 0).Same p :=
  feed_same' h fun _ j => dif_pos j.2
theorem feed_one (h : Takes l p 1) : (sample l >>= fun a => feed (fun _ => a) p 0).Same p := by
  refine .trans (.symm ?_) (feed_same' h (f := fun x _ => x 0) fun x j => by rw [Subsingleton.elim j 0])
  exact (Prog.Same.sample_bind l _ _).trans (.right (sample l) fun a =>
    (Prog.Same.sample_bind _ _ _).trans ((Prog.Same.sample_pure _ _).trans (.sample_pure _ _)))
/-- Uniform functions are independent uniform values. -/
theorem unif_each [Fintype β] [Nonempty β] (n : ℕ) [Fintype (Fin n → β)] : Common.unif (Fin n → β) = each n fun _ => Common.unif β := by
  have c : Fintype.card (Fin n → β) = Fintype.card β ^ n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  ext x
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, c, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

end Glaze.Game.Streams
