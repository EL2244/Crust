import MoulinCores.Statement.Rules

/-! # Code that keeps the rules, with a condition on its result and the last record -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β σ : Type} {N : Counts}

/-- `Obeys`, where each result meets `P` with the record at the end. -/
def Keeps (N : Counts) (P : α → Seen p → Prop) : Code p α → Seen p → Prop
  | .ret a, s => P a s
  | .draw _ k, s => ∀ b, Keeps N P (k b) s
  | .ask (.inl _) k, s => ∀ r, Keeps N P (k r) s
  | .ask (.inr x) k, s => s.Allows N x ∧ ∀ r, Keeps N P (k r) (s.note x r)

namespace Keeps
theorem obeys {P : α → Seen p → Prop} {c : Code p α} {s : Seen p} (h : Keeps N P c s) : Obeys N c s := by
  induction c generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mono {P P' : α → Seen p → Prop} (hP : ∀ a s, P a s → P' a s) {c : Code p α} {s : Seen p} (h : Keeps N P c s) :
    Keeps N P' c s := by
  induction c generalizing s with
  | ret a => exact hP _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem and {P P' : α → Seen p → Prop} {c : Code p α} {s : Seen p} (h : Keeps N P c s) (h' : Keeps N P' c s) :
    Keeps N (fun a s => P a s ∧ P' a s) c s := by
  induction c generalizing s with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r) (h' r)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem bind_iff {P : β → Seen p → Prop} (c : Code p α) (f : α → Code p β) (s : Seen p) :
    Keeps N P (c.bind f) s ↔ Keeps N (fun a s => Keeps N P (f a) s) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b s
  | ask x k ih => cases x with
    | inl x => exact forall_congr' fun r => ih r s
    | inr x => exact and_congr_right' (forall_congr' fun r => ih r _)
@[simp] theorem seq_iff {P : β → Seen p → Prop} (c : Code p α) (f : α → Code p β) (s : Seen p) :
    Keeps N P (c >>= f) s ↔ Keeps N (fun a s => Keeps N P (f a) s) c s := bind_iff c f s
@[simp] theorem map_iff {P : β → Seen p → Prop} (c : Code p α) (f : α → β) (s : Seen p) :
    Keeps N P (f <$> c) s ↔ Keeps N (fun a s => P (f a) s) c s := bind_iff c _ s
@[simp] theorem pure_iff {P : α → Seen p → Prop} (a : α) (s : Seen p) : Keeps N P (pure a) s ↔ P a s := Iff.rfl
@[simp] theorem hash_iff {P : Out → Seen p → Prop} (x : Bytes) (s : Seen p) : Keeps N P (hash x) s ↔ ∀ r, P r s := Iff.rfl
@[simp] theorem vault_iff {x : Ask p} {P : x.Reply → Seen p → Prop} (s : Seen p) :
    Keeps N P (vault x) s ↔ s.Allows N x ∧ ∀ r, P r (s.note x r) := Iff.rfl
theorem ite_iff {P : α → Seen p → Prop} (c : Prop) [Decidable c] (a b : Code p α) (s : Seen p) :
    Keeps N P (if c then a else b) s ↔ (c → Keeps N P a s) ∧ (¬ c → Keeps N P b s) := by
  split_ifs with h <;> simp [h]
/-- A host whose steps keep a relation between its state and the record keeps it along each run. -/
theorem serve {Q : Type} {R : Q → Type} (I : σ → Seen p → Prop) (h : (x : Q) → σ → Code p (R x × σ))
    (step : ∀ x t s, I t s → Keeps N (fun o s => I o.2 s) (h x t) s) (A : Prog Q R α) (t : σ) (s : Seen p) (i : I t s) :
    Keeps N (fun o s => I o.2 s) (A.serve h t) s := by
  induction A generalizing t s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b t s i
  | ask x k ih => exact (bind_iff _ _ _).2 ((step x t s i).mono fun o s i => ih o.1 o.2 s i)
end Keeps

end MoulinCores
