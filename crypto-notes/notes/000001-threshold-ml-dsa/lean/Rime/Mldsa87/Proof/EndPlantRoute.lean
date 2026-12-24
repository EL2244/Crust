import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Figures.Bridge
open Common
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Function Shared.Games Common
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

def Within (S : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Within S (k b)
  | .ask z k => S z ∧ ∀ v, Within S (k v)
theorem within_pure {S : Z → Prop} (a : α) : Within S (pure a : Prog Z V α) := trivial
theorem within_call {S : Z → Prop} {z : Z} (h : S z) : Within S (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem within_bind {S : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Within S p) (h' : ∀ a, Within S (f a)) :
    Within S (p >>= f) := by
  show Within S (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem within_map {S : Z → Prop} {p : Prog Z V α} (f : α → β) (h : Within S p) : Within S (f <$> p) :=
  within_bind h fun _ => trivial
theorem within_each {S : Z → Prop} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Within S (f i)) : Within S (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact within_bind (h 0) fun _ => within_bind (ih fun i => h i.succ) fun _ => trivial
theorem nodraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  show NoDraw (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
theorem nodraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact nodraw_bind (h 0) fun _ => nodraw_bind (ih fun i => h i.succ) fun _ => trivial

theorem lazyT_off {S : Z → Prop} {p : Prog Z V α} (h : Within S p) {T : Tab V} :
    ∀ r ∈ (lazyT ν p T).support, ∀ y, ¬ S y → r.2 y = T y := by
  induction p generalizing T with
  | ret a => intro r hr y _; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  | draw q k ih =>
    intro r hr y hy; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) r hb y hy
  | ask z k ih =>
    intro r hr y hy
    cases c : T z with
    | some v => rw [lazyT_ask_some k c] at hr; exact ih v (h.2 v) r hr y hy
    | none =>
      rw [lazyT_ask_none k c, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      rw [ih v (h.2 v) r hv y hy, update_of_ne (by rintro rfl; exact hy h.1)]
theorem lazy_on {S : Z → Prop} {p : Prog Z V α} (h : Within S p) {T T' : Tab V} (e : ∀ y, S y → T y = T' y) :
    lazy ν p T = lazy ν p T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b) e)
  | ask z k ih =>
    have ez := e z h.1
    cases c : T z with
    | some v => rw [lazy_ask_some k c, lazy_ask_some k (ez ▸ c)]; exact ih v (h.2 v) e
    | none =>
      rw [lazy_ask_none k c, lazy_ask_none k (ez ▸ c)]
      refine congrArg _ (funext fun v => ih v (h.2 v) fun y hy => ?_)
      by_cases d : y = z
      · subst d; rw [update_self, update_self]
      · rw [update_of_ne d, update_of_ne d, e y hy]

theorem lazy_route (r : (z : Z) → Prog Z' V' (V z)) (home : Z' → Z → Prop) (nd : ∀ z, NoDraw (r z))
    (inside : ∀ z, Within (home · z) (r z)) (uniq : ∀ y z z', home y z → home y z' → z = z')
    (law : ∀ z, lazy ν' (r z) (fun _ => none) = ν z) (p : Prog Z V α) :
    lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none := by
  let Inv (T : Tab V) (T' : Tab V') : Prop := (∀ z v, T z = some v → ∀ T'', Common.Ext T' T'' → lazyT ν' (r z) T'' = .pure (v, T'')) ∧
    ∀ z, T z = none → ∀ y, home y z → T' y = none
  suffices key : ∀ (p : Prog Z V α) T T', Inv T T' → lazy ν' (p.via r) T' = lazy ν p T from
    key p _ _ ⟨fun _ _ h => (by cases h), fun _ _ _ _ => rfl⟩
  intro p
  induction p with
  | ret a => intro T T' _; rfl
  | draw q k ih => intro T T' i; exact congrArg q.bind (funext fun b => ih b T T' i)
  | ask z k ih =>
    intro T T' i
    show lazy ν' ((r z).bind fun v => (k v).via r) T' = _
    rw [show (r z).bind (fun v => (k v).via r) = (r z >>= fun v => (k v).via r) from rfl, lazy_bind]
    cases c : T z with
    | some v => rw [i.1 z v c T' (Ext.refl _), PMF.pure_bind, lazy_ask_some k c]; exact ih v T T' i
    | none =>
      rw [lazy_ask_none k c]
      have step : ∀ q ∈ (lazyT ν' (r z) T').support,
          lazy ν' ((k q.1).via r) q.2 = lazy ν (k q.1) (update T z (some q.1)) := fun q hq => ih q.1 _ _ ⟨fun z' v e T'' x => by
        by_cases d : z' = z
        · subst d; rw [update_self, Option.some.injEq] at e; subst e; exact again (nd z') hq x
        · rw [update_of_ne d] at e; exact i.1 z' v e T'' ((grows _ T' q hq).trans x),
        fun z' e y hy => by
          by_cases d : z' = z
          · subst d; simp at e
          · rw [update_of_ne d] at e
            rw [lazyT_off (inside z) q hq y fun h => d (uniq y z' z hy h)]; exact i.2 z' e y hy⟩
      rw [bind_congr_on step, show (fun a : V z × Tab V' => lazy ν (k a.1) (update T z (some a.1))) =
        (fun v => lazy ν (k v) (update T z (some v))) ∘ Prod.fst from rfl, ← PMF.bind_map, ← lazy_eq_map,
        lazy_on (inside z) (T' := fun _ => none) fun y hy => i.2 z c y hy, law]
theorem fixed_via (r : (z : Z) → Prog Z' V' (V z)) {g : (y : Z') → V' y} {G : (z : Z) → V z}
    (h : ∀ z, fixed g (r z) = .pure (G z)) (p : Prog Z V α) : fixed g (p.via r) = fixed G p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih =>
    show fixed g ((r z).bind fun v => (k v).via r) = _
    rw [show (r z).bind (fun v => (k v).via r) = (r z >>= fun v => (k v).via r) from rfl, Hop.fixed_bind, h, PMF.pure_bind]
    exact ih (G z)
end Rime.Mldsa87.Ideal
