import Common.Tools.Law

/-! # Ends of a program on draws that can occur -/
noncomputable section
namespace LargeTables.Run.Over
open Common
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P P' : α → Prop}

/-- Each end of the program, on draws in the support and any answers, meets P. -/
def Lands (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Lands P (k b)
  | .ask _ k => ∀ v, Lands P (k v)
namespace Lands
theorem pure {a : α} (h : P a) : Lands (R := R) P (Pure.pure a) := h
theorem bind {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : Lands P c) (hf : ∀ a, P a → Lands P' (f a)) : Lands P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun v => ih v (h v)
theorem all (c : Prog Q R α) (h : ∀ a, P a) : Lands P c := by
  induction c with
  | ret a => exact h a
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem mono {c : Prog Q R α} (h : Lands P c) (i : ∀ a, P a → P' a) : Lands P' c := by
  rw [← bind_pure c]; exact h.bind i
theorem and {c : Prog Q R α} (h : Lands P c) (h' : Lands P' c) : Lands (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact fun v => ih v (h v) (h' v)
theorem map {P' : β → Prop} {c : Prog Q R α} {f : α → β} (h : Lands (fun a => P' (f a)) c) : Lands P' (f <$> c) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ e => e
theorem after {P' : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Lands P' (f a)) : Lands P' (c >>= f) :=
  (all (P := fun _ => True) c fun _ => trivial).bind fun a _ => h a
theorem sample {l : PMF α} (h : ∀ a ∈ l.support, P a) : Lands (R := R) P (Common.sample l) := h
theorem via {c : Prog Q R α} (h : Lands P c) (k : (x : Q) → Prog Q' R' (R x)) : Lands P (c.via k) := by
  induction c with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact after (k x) fun v => ih v (h v)
theorem serve {c : Prog Q R α} (h : Lands P c) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Lands (fun r => P r.1) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb) s
  | ask x f ih => exact after (k x s) fun r => ih r.1 (h r.1) r.2
/-- A host that keeps an invariant keeps it through a run. -/
theorem keeps {I : σ → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, I s → Lands (fun r => I r.2) (k x s)) (c : Prog Q R α) {s : σ} (hs : I s) :
    Lands (fun r => I r.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw p f ih => exact fun b _ => ih b hs
  | ask x f ih => exact (hk x s hs).bind fun r hr => ih r.1 hr
theorem mem {c : Prog Q R α} (h : Lands P c) (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) : ∀ r ∈ (lawWith g c s).support, P r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; exact hr ▸ h
  | draw p f ih =>
    intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b (h b hb) s r hr
  | ask x f ih =>
    intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr; exact ih b.1 (h b.1) b.2 r hr
theorem of_leaves {c : Prog Q R α} (h : Leaves P c) : Lands P c := by
  induction c with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
end Lands
theorem serve_bind (c : Prog Q R α) (f : α → Prog Q R β) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (c >>= f).serve k s = c.serve k s >>= fun r => (f r.1).serve k r.2 := by
  induction c generalizing s with
  | ret a => rfl
  | draw p g ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x g ih =>
    show (k x s >>= fun r => (g r.1 >>= f).serve k r.2) = (k x s >>= fun r => (g r.1).serve k r.2) >>= _
    rw [bind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)

end LargeTables.Run.Over
