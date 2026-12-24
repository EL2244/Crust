import Gyre.Keyed.Proof.Inv
/-! # Code that signs nothing -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical
variable {p : Setup} {π : Primitives} {α β : Type}

def Quiet (c : Code p π α) : Prop := c.Calls Reader.signs 0
namespace Quiet
theorem pure (a : α) : Quiet (pure a : Code p π α) := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Quiet c) (hf : ∀ a, Quiet (f a)) : Quiet (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem map {c : Code p π α} (f : α → β) (h : Quiet c) : Quiet (f <$> c) := h.bind fun _ => pure _
theorem ask (x : In p π) : Quiet (ask x) := ⟨le_rfl, fun _ => trivial⟩
theorem sample (l : PMF α) : Quiet (sample l : Code p π α) := fun _ => trivial
theorem closed (c : Prog Empty Nil α) : Quiet (closed c : Code p π α) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact x.elim
theorem ite {c : Prop} [Decidable c] {a b : Code p π α} (ha : Quiet a) (hb : Quiet b) : Quiet (if c then a else b) := by
  split <;> assumption
theorem elim {o : Option β} {a : Code p π α} {f : β → Code p π α} (ha : Quiet a) (hf : ∀ b, Quiet (f b)) : Quiet (o.elim a f) := by
  cases o; exacts [ha, hf _]
theorem each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem foldlM {f : α → β → Code p π α} (h : ∀ a b, Quiet (f a b)) (l : List β) (a : α) : Quiet (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact pure _
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).bind ih
theorem mapM {f : β → Code p π α} (h : ∀ b, Quiet (f b)) (l : List β) : Quiet (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => pure _
variable (enc : Text p π → Bytes)
theorem signedBy (i m s) : Quiet (signedBy enc i m s) := elim (pure _) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem link (i l) : Quiet (use (.link i l) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem decaps (i l) : Quiet (use (.decaps i l) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem enrol (i a b) : Quiet (use (.enrol i a b) : Code p π _) := ⟨le_rfl, fun _ => trivial⟩
theorem tagsOn (x : Proc p π) (sid y) : Quiet (tagsOn x sid y) := each fun _ => elim (pure _) fun _ => (ask _).bind fun _ => (ask _).map _
theorem valid (x : Proc p π) (sid y τ) : Quiet (valid enc x sid y τ) :=
  map _ (each fun i => by split; exacts [(ask _).bind fun _ => (ask _).map _, signedBy .., pure _])
theorem part (x : Proc p π) (sid V G v a) : Quiet (part x sid V G v a) :=
  foldlM (fun _ _ => (ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _) _ _
theorem masked (b c) (sid : Batch p π) (i l κ k) : Quiet (masked b c sid i l κ k) := (ask _).map _
theorem unmask (x : Proc p π) (sid i w a) : Quiet (unmask x sid i w a) := by
  rw [unmask_eq, unmaskAt]
  exact ite ((pure _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _)
    ((decaps ..).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _)
theorem checkList (n) (x : Proc p π) (M e a b c) : Quiet (checkList enc n x M e a b c) := by
  refine (each fun _ => elim (pure _) fun _ => signedBy ..).bind fun _ => (each fun _ => signedBy ..).bind fun _ =>
    bind (each fun l => ?_) fun _ => pure _
  split; exacts [pure _, link ..]
variable {τ : Type} {z : Seeds p.N π} {ρ : Reader z τ}
theorem old {c : Code p π α} (q : Quiet c) {t a t'} (h : ρ.Runs c t a t') {i m} (s : ρ.Signed t' i m) : ρ.Signed t i m := by
  simpa only [Reader.Signed, h.quiet q] using s
end Quiet
end Gyre.Keyed
