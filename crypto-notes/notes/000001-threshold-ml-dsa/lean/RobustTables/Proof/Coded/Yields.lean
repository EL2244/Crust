import RobustTables.Proof.Coded.Plan

/-! # Results on the paths that can occur -/
noncomputable section
namespace RobustTables.Coded
open Common Function Classical
variable {Z Z' α β σ : Type} {V : Z → Type} {V' : Z' → Type} {P P' : α → Prop} {S : β → Prop}

namespace Yields
theorem pure {a : α} (h : P a) : Yields P (Pure.pure a : Prog Z V α) := h
@[simp] theorem pure_iff {a : α} : Yields P (Pure.pure a : Prog Z V α) ↔ P a := Iff.rfl
theorem mono {x : Prog Z V α} (h : Yields P x) (i : ∀ a, P a → P' a) : Yields P' x := by
  induction x with
  | ret a => exact i a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact fun v => ih v (h v)
/-- A test that each value meets. -/
theorem of_forall (x : Prog Z V α) (h : ∀ a, P a) : Yields P x := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact fun v => ih v
theorem trivial (x : Prog Z V α) : Yields (fun _ => True) x := of_forall x fun _ => True.intro
theorem and {x : Prog Z V α} (h : Yields P x) (h' : Yields P' x) : Yields (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem bind_iff {x : Prog Z V α} {f : α → Prog Z V β} : Yields S (x >>= f) ↔ Yields (fun a => Yields S (f a)) x := by
  induction x with
  | ret a => exact Iff.rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask z k ih => exact forall_congr' fun v => ih v
theorem bind {x : Prog Z V α} {f : α → Prog Z V β} (h : Yields P x) (hf : ∀ a, P a → Yields S (f a)) : Yields S (x >>= f) :=
  bind_iff.2 (h.mono hf)
/-- A bind whose first part is not read. -/
theorem bind_all (x : Prog Z V α) {f : α → Prog Z V β} (hf : ∀ a, Yields S (f a)) : Yields S (x >>= f) := bind_iff.2 (of_forall x hf)
theorem map_iff {x : Prog Z V α} {g : α → β} : Yields S (g <$> x) ↔ Yields (fun a => S (g a)) x := bind_iff
theorem map {x : Prog Z V α} {g : α → β} (h : Yields P x) (hg : ∀ a, P a → S (g a)) : Yields S (g <$> x) := map_iff.2 (h.mono hg)
theorem map_all (x : Prog Z V α) {g : α → β} (hg : ∀ a, S (g a)) : Yields S (g <$> x) := map_iff.2 (of_forall x hg)
theorem call_iff {z : Z} {T : V z → Prop} : Yields T (Common.call z : Prog Z V (V z)) ↔ ∀ v, T v := Iff.rfl
theorem call {z : Z} {T : V z → Prop} (h : ∀ v, T v) : Yields T (Common.call z : Prog Z V (V z)) := h
theorem sample_iff {l : PMF α} : Yields P (Common.sample l : Prog Z V α) ↔ ∀ a ∈ l.support, P a := Iff.rfl
theorem sample {l : PMF α} (h : ∀ a ∈ l.support, P a) : Yields P (Common.sample l : Prog Z V α) := h
theorem ite {c : Prop} [Decidable c] {x y : Prog Z V α} (hx : c → Yields P x) (hy : ¬ c → Yields P y) : Yields P (if c then x else y) := by
  split
  exacts [hx ‹_›, hy ‹_›]
theorem elim {o : Option β} {x : Prog Z V α} {f : β → Prog Z V α} (hx : o = none → Yields P x) (hf : ∀ b, o = some b → Yields P (f b)) :
    Yields P (o.elim x f) := by
  cases o with
  | none => exact hx rfl
  | some b => exact hf b rfl
theorem via {x : Prog Z V α} (h : Yields P x) (g : (z : Z) → Prog Z' V' (V z)) : Yields P (x.via g) := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact bind_all (g z) fun v => ih v (h v)
theorem lift {W : Z' → Type} {x : Prog Z V α} (h : Yields P x) : Yields P (RobustTables.lift (V := W) x) := h.via _
/-- The result of a served program. -/
theorem serve {x : Prog Z V α} (h : Yields P x) (g : (z : Z) → σ → Prog Z' V' (V z × σ)) (s : σ) : Yields (fun r => P r.1) (x.serve g s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask z k ih => exact bind_all (g z s) fun r => ih r.1 (h r.1) r.2
/-- An invariant of the state of the host. -/
theorem serve_inv {I : σ → Prop} {g : (z : Z) → σ → Prog Z' V' (V z × σ)} (hg : ∀ z s, I s → Yields (fun r => I r.2) (g z s)) (x : Prog Z V α) {s : σ}
    (hs : I s) : Yields (fun r => I r.2) (x.serve g s) := by
  induction x generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b _ => ih b hs
  | ask z k ih => exact bind (hg z s hs) fun r hr => ih r.1 hr
theorem of_leaves {x : Prog Z V α} (h : Leaves P x) : Yields P x := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
/-- Each result in the support of a run meets the test. -/
theorem law {x : Prog Z V α} (h : Yields P x) (g : (z : Z) → σ → PMF (V z × σ)) (s : σ) : ∀ r ∈ (lawWith g x s).support, P r.1 := by
  induction x generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hl) s r hb
  | ask z k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (h _) _ r hb
/-- Continuations that are equal on what the first part yields, under each host. -/
theorem right {x : Prog Z V α} {f f' : α → Prog Z V β} (h : Yields P x) (e : ∀ a, P a → (f a).Same (f' a)) : (x >>= f).Same (x >>= f') := fun τ g s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (h.law g s r hr) τ g r.2
theorem map_congr {x : Prog Z V α} {g g' : α → β} (h : Yields P x) (e : ∀ a, P a → g a = g' a) : (g <$> x).Same (g' <$> x) :=
  right (f := fun a => Pure.pure (g a)) (f' := fun a => Pure.pure (g' a)) h fun a ha => .of_eq (by rw [e a ha])
theorem mapM {l : List α} {f : α → Prog Z V β} (h : ∀ a ∈ l, Yields S (f a)) : Yields (fun r => ∀ b ∈ r, S b) (l.mapM f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons]
    refine bind (h a (by simp)) fun b hb => bind (ih fun c hc => h c (by simp [hc])) fun r hr => ?_
    simpa using ⟨hb, hr⟩
end Yields

theorem yieldsRight : YieldsRight := fun _ _ _ _ _ _ _ _ h e => h.right e

end RobustTables.Coded
