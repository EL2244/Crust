import Sylvanite.Proof.Math.Oracle.Loop
import Sylvanite.Spec.Cost.Machine
/-! Programs that agree except where the first gives up. -/
namespace Sylvanite.Comp
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The second program is the first, except below points from which all results of the first are `bad`. -/
inductive Extends (bad : α → Prop) : Comp Q R α → Comp Q R α → Prop
  | cut {c c'} : (∀ a, c.Gives a → bad a) → Extends bad c c'
  | pure (a) : Extends bad (.pure a) (.pure a)
  | query (q) {k k'} : (∀ r, Extends bad (k r) (k' r)) → Extends bad (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k k'} : (∀ b, Extends bad (k b) (k' b)) → Extends bad (.sample p k) (.sample p k')

namespace Extends
variable {bad : α → Prop} {bad' : β → Prop} {c c' : Comp Q R α}

theorem refl (c : Comp Q R α) : Extends bad c c := by
  induction c with
  | pure a => exact .pure a
  | query q k ih => exact .query q ih
  | sample p k ih => exact .sample p ih

theorem eq (h : Extends bad c c') (r : ∀ q, Nonempty (R q)) (g : ∀ a, c.Gives a → ¬ bad a) : c' = c := by
  induction h with
  | cut h => obtain ⟨a, e⟩ := exists_gives r _; exact (g a e (h a e)).elim
  | pure a => rfl
  | query q _ ih => exact congrArg _ (funext fun x => ih x fun a e => g a ⟨x, e⟩)
  | sample p _ ih => exact congrArg _ (funext fun x => ih x fun a e => g a ⟨x, e⟩)

theorem bind {k k' : α → Comp Q R β} (h : Extends bad c c') (b : ∀ a, bad a → ∀ x, (k a).Gives x → bad' x)
    (hk : ∀ a, Extends bad' (k a) (k' a)) : Extends bad' (c >>= k) (c' >>= k') := by
  induction h with
  | cut h => exact .cut fun x e => let ⟨a, e, g⟩ := gives_bind.1 e; b a (h a e) x g
  | pure a => exact hk a
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem then' (c : Comp Q R α) {k k' : α → Comp Q R β} (hk : ∀ a, Extends bad' (k a) (k' a)) :
    Extends bad' (c >>= k) (c >>= k') := (refl (bad := fun _ => False) c).bind nofun hk

theorem map (h : Extends bad c c') (f : α → β) (b : ∀ a, bad a → bad' (f a)) : Extends bad' (f <$> c) (f <$> c') :=
  h.bind (fun a e _ g => (show f a = _ from g) ▸ b a e) fun _ => .pure _

theorem gives_sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} {dead : σ → Prop}
    (keep : ∀ q s, dead s → ∀ o, (h q s).Gives o → dead o.2) {s o} (g : (c.sim h s).Gives o) :
    c.Gives o.1 ∧ (dead s → dead o.2) := by
  induction c generalizing s with
  | pure a => cases (show (a, s) = o from g); exact ⟨rfl, id⟩
  | query q k ih => obtain ⟨x, e, g⟩ := gives_bind.1 g; exact ⟨⟨_, (ih _ g).1⟩, fun d => (ih _ g).2 (keep q s d x e)⟩
  | sample p k ih => obtain ⟨b, g⟩ := g; exact ⟨⟨b, (ih b g).1⟩, (ih b g).2⟩

theorem sim {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} {dead : σ → Prop} (e : Extends bad c c')
    (keep : ∀ q s, dead s → ∀ o, (h q s).Gives o → dead o.2) (hh : ∀ q s, Extends (dead ·.2) (h q s) (h' q s)) (s) :
    Extends (fun o => bad o.1 ∨ dead o.2) (c.sim h s) (c'.sim h' s) := by
  induction e generalizing s with
  | cut b => exact .cut fun o g => .inl (b _ (gives_sim keep g).1)
  | pure a => exact .pure _
  | query q _ ih => exact (hh q s).bind (fun _ d _ g => .inr ((gives_sim keep g).2 d)) fun o => ih o.1 o.2
  | sample p _ ih => exact .sample p fun b => ih b s

theorem subst (e : Extends bad c c') (g : ∀ q, Comp Q' R' (R q)) : Extends bad (c.subst g) (c'.subst g) := by
  have gives : ∀ {c : Comp Q R α} {a}, (c.subst g).Gives a → c.Gives a := fun {c a} h => by
    induction c with
    | pure a => exact h
    | query q k ih => obtain ⟨x, -, h⟩ := gives_bind.1 h; exact ⟨x, ih x h⟩
    | sample p k ih => exact h.imp ih
  induction e with
  | cut b => exact .cut fun a h => b a (gives h)
  | pure a => exact .pure _
  | query q _ ih => exact then' _ ih
  | sample p _ ih => exact .sample p ih
end Extends

/-- Up to refusals. -/
abbrev Ext (c c' : Comp Q R (Option α)) := Extends (· = none) c c'

theorem Ext.stop (c : Comp Q R (Option α)) : Ext (.pure none) c := .cut fun _ e => Eq.symm e

theorem Ext.omap {c c' : Comp Q R (Option α)} (h : Ext c c') (f : α → β) : Ext (Option.map f <$> c) (Option.map f <$> c') :=
  h.map _ (by rintro _ rfl; rfl)

theorem Bound.gives {w} {c : Comp Q R α} {t p a} (b : c.Bound w t p) (g : c.Gives a) : p a := by
  induction c generalizing t with
  | pure x => exact (show x = a from g) ▸ b
  | query q k ih => exact g.elim fun x => ih x (b.2 x)
  | sample d k ih => exact g.elim fun x => ih x (b x)

end Sylvanite.Comp
