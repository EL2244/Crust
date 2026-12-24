import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Keygen
open Classical Function Common
open scoped ENNReal
variable {Z Z' α β γ δ ι : Type} {V : Z → Type} {V' : Z' → Type} {c : Z → Bool}
inductive Twin (c : Z → Bool) (Rl : α → β → Prop) : Prog Z V α → Prog Z V β → Prop
  | ret {a b} : Rl a b → Twin c Rl (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ x ∈ p.support, Twin c Rl (k x) (k' x)) → Twin c Rl (.draw p k) (.draw p k')
  | ask (z : Z) {k k'} : c z = false → (∀ v, Twin c Rl (k v) (k' v)) → Twin c Rl (.ask z k) (.ask z k')
variable {Rl : α → β → Prop} {Rl' : γ → δ → Prop} {p : Prog Z V α} {p' : Prog Z V β}
theorem Twin.bind (h : Twin c Rl p p') {f : α → Prog Z V γ} {f' : β → Prog Z V δ} (h' : ∀ a b, Rl a b → Twin c Rl' (f a) (f' b)) :
    Twin c Rl' (p >>= f) (p' >>= f') := by
  induction h with
  | ret r => exact h' _ _ r
  | draw q _ ih => exact .draw q ih
  | ask z e _ ih => exact .ask z e ih
theorem Twin.mono (h : Twin c Rl p p') {Rl₂ : α → β → Prop} (m : ∀ a b, Rl a b → Rl₂ a b) : Twin c Rl₂ p p' := by
  induction h with
  | ret r => exact .ret (m _ _ r)
  | draw q _ ih => exact .draw q ih
  | ask z e _ ih => exact .ask z e ih
theorem Twin.map (h : Twin c Rl p p') {f : α → γ} {f' : β → δ} (h' : ∀ a b, Rl a b → Rl' (f a) (f' b)) :
    Twin c Rl' (f <$> p) (f' <$> p') := h.bind fun a b r => .ret (h' a b r)
theorem twin_pure {a : α} {b : β} (r : Rl a b) : Twin c Rl (pure a : Prog Z V α) (pure b) := .ret r
theorem Twin.then {p : Prog Z V α} (h : Twin c Eq p p) {f : α → Prog Z V γ} {f' : α → Prog Z V δ}
    (h' : ∀ a, Twin c Rl' (f a) (f' a)) : Twin c Rl' (p >>= f) (p >>= f') := h.bind fun a _ e => e ▸ h' a
theorem Twin.over {p : Prog Z V α} (h : Twin c Eq p p) {f : α → γ} {f' : α → δ} (h' : ∀ a, Rl' (f a) (f' a)) :
    Twin c Rl' (f <$> p) (f' <$> p) := h.map fun a _ e => e ▸ h' a
theorem twin_ite {b : Prop} [Decidable b] {q : Prog Z V α} {q' : Prog Z V β} (h : b → Twin c Rl p p') (h' : ¬ b → Twin c Rl q q') :
    Twin c Rl (if b then p else q) (if b then p' else q') := by split_ifs with e; exacts [h e, h' e]

theorem fixed_via (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
end Rime.Estimates.Keygen
