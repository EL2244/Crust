import Refine.MoulinHelpedSealed.Inner.Stands
/-! # Loops whose bodies agree up to maps -/
noncomputable section
namespace Refine.Helped.Shut
open Aeneas Aeneas.Std Aeneas.Std.WP Result Aeneas.Data.Coinductive
variable {α β σ σ' : Type}

unseal Result in
theorem flat {x y : Result α} (h : Lean.Order.PartialOrder.rel x y) : x = .div ∨ x = y := by
  rcases (ITree.le_unfold (E := RustEffect) (R := α) x y).mp h with e | ⟨r, a, b⟩ | ⟨i, k, k', a, b, -⟩
  · exact .inl e
  · exact .inr (a.trans b.symm)
  · cases i
    exact .inr (a.trans ((congrArg _ (funext fun o => o.elim)).trans b.symm))
unseal Result in
theorem div_le (y : Result α) : Lean.Order.PartialOrder.rel (Result.div : Result α) y := (ITree.le_unfold (E := RustEffect) (R := α) ITree.div y).mpr (.inl rfl)
theorem le_div {y : Result α} (h : Lean.Order.PartialOrder.rel y Result.div) : y = .div := (flat h).elim id id
theorem admits {P : Result α → Prop} (h : P .div) : Lean.Order.admissible P := fun c hc all => by
  by_cases e : ∀ y, c y → y = .div
  · rw [le_div (Lean.Order.csup_le hc fun y m => e y m ▸ Lean.Order.PartialOrder.rel_refl)]; exact h
  · push Not at e
    obtain ⟨y, m, ne⟩ := e
    rw [← (flat (Lean.Order.le_csup hc m)).resolve_left ne]; exact all y m
theorem map_eq (f : α → β) (x : Result α) : f <$> x = x >>= fun a => ok (f a) := rfl
theorem map_ok (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := bind_tc_ok ..
theorem map_then {γ : Type} (f : β → γ) (x : Result α) (k : α → Result β) : f <$> (x >>= k) = x >>= fun a => f <$> k a := bind_assoc_eq ..
theorem then_map {γ : Type} (f : α → β) (x : Result α) (k : β → Result γ) : (f <$> x) >>= k = x >>= fun a => k (f a) :=
  (bind_assoc_eq ..).trans (congrArg _ (funext fun _ => bind_tc_ok ..))
theorem map_ite (f : α → β) (c : Prop) [Decidable c] (x y : Result α) : f <$> (if c then x else y) = if c then f <$> x else f <$> y := by split <;> rfl
theorem bind_vis_eq {γ : Type} (i k) (f : α → Result γ) (g : β → Result γ) (k') : (Result.vis i k >>= f) = (Result.vis i k' >>= g) := by
  rw [bind_tc_vis, bind_tc_vis]; cases i; exact congrArg _ (funext fun o => o.elim)
theorem of_bind {x : Result α} {f : α → Result β} {b} (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_tc_ok ..).symm.trans h⟩
  | div => have := congrArg Result.match ((bind_tc_div ..).symm.trans h); simp at this
  | vis e k => have := congrArg Result.match ((bind_tc_vis ..).symm.trans h); simp at this
/-- Two continuations that agree on the value that a call returns. -/
theorem bind_ok_congr {x : Result α} {f g : α → Result β} (h : ∀ a, x = ok a → f a = g a) : x >>= f = x >>= g := by
  cases x with
  | ret a => rw [bind_tc_ok, bind_tc_ok]; exact h a rfl
  | div => rw [bind_tc_div, bind_tc_div]
  | vis i k => exact bind_vis_eq ..
/-- The maps on the state and on the result, as one map on a turn of the loop. -/
def turn {β' : Type} (φ : σ → σ') (ψ : β → β') : ControlFlow σ β → ControlFlow σ' β'
  | .cont x => .cont (φ x) | .done y => .done (ψ y)
theorem loop_map {β' : Type} (body : σ → Result (ControlFlow σ β)) (body' : σ' → Result (ControlFlow σ' β')) (φ : σ → σ') (ψ : β → β')
    (h : ∀ x, body' (φ x) = turn φ ψ <$> body x) (x : σ) : loop body' (φ x) = ψ <$> loop body x := by
  refine Lean.Order.PartialOrder.rel_antisymm ?_ ?_
  · refine loop.fixpoint_induct body' (fun f => ∀ x, Lean.Order.PartialOrder.rel (f (φ x)) (ψ <$> loop body x)) ?_ ?_ x
    · exact Lean.Order.admissible_pi _ fun x => Lean.Order.admissible_apply (fun _ (z : Result β') => Lean.Order.PartialOrder.rel z (ψ <$> loop body x)) (φ x) (admits (div_le _))
    · intro f ih x
      rw [loop.eq_def body]
      show Lean.Order.PartialOrder.rel (body' (φ x) >>= _) (ψ <$> (body x >>= _))
      rw [h, then_map, map_then]
      cases body x with
      | ret r => rw [bind_tc_ok, bind_tc_ok]; cases r with
        | cont y => exact ih y
        | done y => rw [map_ok]; exact Lean.Order.PartialOrder.rel_refl
      | div => rw [bind_tc_div]; exact div_le _
      | vis i k => exact bind_vis_eq i k _ _ k ▸ Lean.Order.PartialOrder.rel_refl
  · refine loop.fixpoint_induct body (fun f => ∀ x, Lean.Order.PartialOrder.rel (ψ <$> f x) (loop body' (φ x))) ?_ ?_ x
    · exact Lean.Order.admissible_pi_apply (fun x (z : Result β) => Lean.Order.PartialOrder.rel (ψ <$> z) (loop body' (φ x))) fun x => admits (by rw [map_eq, bind_tc_div]; exact div_le _)
    · intro f ih x
      rw [loop.eq_def body']
      show Lean.Order.PartialOrder.rel (ψ <$> (body x >>= _)) (body' (φ x) >>= _)
      rw [h, then_map, map_then]
      cases body x with
      | ret r => rw [bind_tc_ok, bind_tc_ok]; cases r with
        | cont y => exact ih y
        | done y => rw [map_ok]; exact Lean.Order.PartialOrder.rel_refl
      | div => rw [bind_tc_div]; exact div_le _
      | vis i k => exact bind_vis_eq i k _ _ k ▸ Lean.Order.PartialOrder.rel_refl
/-- What holds of the mapped result holds of the result under the map. -/
theorem transfer {f : Result α} {g : Result β} {φ : α → β} {Q : β → Prop} (e : g = φ <$> f) (h : g ⦃ Q ⦄) : f ⦃ z => Q (φ z) ⦄ := by
  obtain ⟨b, eb, q⟩ := spec_imp_exists h
  obtain ⟨a, ea, u⟩ := of_bind (x := f) (f := fun a => ok (φ a)) (e.symm.trans eb)
  rw [ea, spec_ok, Result.ok_injective u]; exact q
/-! ## Two calls, step by step -/
theorem both {α β γ : Type} {φ : β → γ} {x x' : Result α} {k : α → Result β} {k' : α → Result γ} (h : x' = x) (g : ∀ a, k' a = φ <$> k a) :
    x' >>= k' = φ <$> (x >>= k) := by rw [h, map_then]; exact congrArg _ (funext g)
theorem both_pair {α α' β γ : Type} {φ : β → γ} {x x' : Result (α × α')} {k : α → α' → Result β} {k' : α → α' → Result γ} (h : x' = x)
    (g : ∀ a b, k' a b = φ <$> k a b) : x' >>= Std.uncurry k' = φ <$> (x >>= Std.uncurry k) := both h fun ⟨a, b⟩ => g a b
theorem both_map {α α' β γ : Type} {φ : β → γ} {ψ : α → α'} {x : Result α} {x' : Result α'} {k : α → Result β} {k' : α' → Result γ} (h : x' = ψ <$> x)
    (g : ∀ a, k' (ψ a) = φ <$> k a) : x' >>= k' = φ <$> (x >>= k) := by rw [h, map_then, then_map]; exact congrArg _ (funext g)
theorem both_ite {β γ : Type} {φ : β → γ} {c : Prop} [Decidable c] {a b : Result β} {a' b' : Result γ} (h : c → a' = φ <$> a) (g : ¬ c → b' = φ <$> b) :
    (if c then a' else b') = φ <$> (if c then a else b) := by split; exacts [h ‹_›, g ‹_›]
theorem same_map {α α' β : Type} {ψ : α → α'} {x : Result α} {x' : Result α'} {k : α → Result β} {k' : α' → Result β} (h : x' = ψ <$> x)
    (g : ∀ a, k' (ψ a) = k a) : x' >>= k' = x >>= k := by rw [h, then_map]; exact congrArg _ (funext g)
theorem ends {β γ : Type} {φ : β → γ} {a : β} {b : γ} (h : φ a = b) : ok b = φ <$> (ok a : Result β) := by rw [map_ok, h]
theorem both_un {α α' β γ : Type} {φ : β → γ} {p : α × α'} {k : α → α' → Result β} {k' : α → α' → Result γ}
    (g : ∀ a b, k' a b = φ <$> k a b) : Std.uncurry k' p = φ <$> Std.uncurry k p := g p.1 p.2
end Refine.Helped.Shut
