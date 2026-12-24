import RobustTables.Statement.Progress
import Common.Tools.Prog

/-! # Ends of programs under a rule on the answers

A predicate for all ends of a program, along draws inside their supports and answers that meet a rule, with its laws for binds, hosts and fixed oracles. -/
noncomputable section
namespace RobustTables.Witness.Silent
open Common Function Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : (x : Q) → R x → Prop} {P : α → Prop} {P' : β → Prop}

/-- Each result meets `P`, on paths whose draws lie in their supports and whose answers meet `ok`. -/
def Holds (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Holds ok P (k b)
  | .ask x k => ∀ r, ok x r → Holds ok P (k r)
/-- No rule on the answers. -/
abbrev free : (x : Q) → R x → Prop := fun _ _ => True

namespace Holds
theorem any (c : Prog Q R α) (h : ∀ a, P a) : Holds ok P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact fun r _ => ih r
theorem bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Holds ok P c) (hf : ∀ a, P a → Holds ok P' (f a)) : Holds ok P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r hr => ih r (h r hr)
theorem seq (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Holds ok P' (f a)) : Holds ok P' (c >>= f) :=
  (any (P := fun _ => True) c fun _ => trivial).bind fun a _ => hf a
theorem pure {a : α} (h : P a) : Holds ok P (Pure.pure a : Prog Q R α) := h
theorem map {c : Prog Q R α} {f : α → β} (h : Holds ok (fun a => P' (f a)) c) : Holds ok P' (f <$> c) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ ha => ha
theorem mono {P₂ : α → Prop} {c : Prog Q R α} (h : Holds ok P c) (i : ∀ a, P a → P₂ a) : Holds ok P₂ c := by
  rw [← bind_pure c]; exact h.bind i
theorem call (x : Q) : Holds ok (ok x) (Common.call x : Prog Q R (R x)) := fun _ h => h
theorem sample (l : PMF α) : Holds ok (· ∈ l.support) (Common.sample l : Prog Q R α) := fun _ h => h
theorem of_leaves {c : Prog Q R α} (h : Leaves P c) : Holds ok P c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun r _ => ih r (h r)
/-- A host whose answers meet the rule. -/
theorem serve {ok' : (x : Q') → R' x → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Holds ok' (fun r => ok x r.1) (h x s))
    {c : Prog Q R α} (hc : Holds ok P c) (s : σ) : Holds ok' (fun r => P r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw l k ih => exact fun b hb => ih b (hc b hb) s
  | ask x k ih => exact (hh x s).bind fun r hr => ih r.1 (hc r.1 hr) r.2
theorem served {ok' : (x : Q') → R' x → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {c : Prog Q R α} (hc : Holds free P c) (s : σ) :
    Holds ok' (fun r => P r.1) (c.serve h s) := serve (fun _ _ => any _ fun _ => trivial) hc s
theorem aside {V : Q' → Type} (ν : (z : Q') → PMF (V z)) {c : Prog (Q ⊕ Q') (Two R V) α} (hc : Holds free P c) : Holds free P (Common.aside ν c) :=
  map (served _ hc _)
theorem fixed (g : (x : Q) → R x) {c : Prog Q R α} (hc : Holds free P c) : ∀ a ∈ (Common.fixed g c).support, P a := by
  induction c with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact hc
  | draw l k ih => intro a ha; obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (hc b hb) a ha
  | ask x k ih => exact ih _ (hc _ trivial)
end Holds

end RobustTables.Witness.Silent
