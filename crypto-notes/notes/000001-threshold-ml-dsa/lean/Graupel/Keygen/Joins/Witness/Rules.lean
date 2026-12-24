import Graupel.Keygen.Joins.Witness.Won
/-! # The new rules of the forms -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (sure_bind sure_map sure_all)

theorem split_over {O D α : Type} {RO : O → Type} {F : Later O RO D α} {ρ : Routing O RO} (r : Routes ρ)
    (h : ∀ y y' : Stored D, y.secrets.table ≠ y'.secrets.table → ∀ a G, On G (F.last a (F.store y' (F.store y F.init))) id) :
    Split (F.over ρ) := fun y y' ne a g => On.support (P := id) (sure_map.2 (on_keeps (P := id) _ _ _ fun v _ =>
  let ⟨G, u, _⟩ := r.2 g v; Graupel.Control.Sure.via u (h y y' ne a G)))
theorem on_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z') → V' z} {r : (z : Z) → Prog Z' V' (V z)} {P : α → Prop}
    {p : Prog Z V α} (h : Leaves P p) : On g (p.via r) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact sure_bind.2 (sure_all _ fun b => ih b (h b))
theorem leaves_or {Z : Type} {V : Z → Type} {s : Prop} (h : s) (p : Prog Z V Prop) : Leaves id ((s ∨ ·) <$> p) := by
  induction p with
  | ret a => exact .inl h
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem formRules : FormRules := fun _ _ _ _ _ _ _ _ _ _ P _ _ _ _ =>
  ⟨fun _ _ ne _ _ => On.support (P := id) (sure_map.2 (on_keeps (P := id) _ _ _ fun _ _ =>
      on_via (leaves_or (.inr ⟨insert_nonempty .., ne.symm⟩) _))),
    fun l i _ _ h => if_neg fun m => let ⟨y, a, b⟩ := (form_stores (P := P) l).2.2 i m; h y a b⟩
theorem flatRules : FlatRules := fun _ F T N C _ =>
  ⟨split_over (routes_beside _) fun _ _ ne _ _ => sure_map.2 (sure_all _ fun _ => .inl (.inr ⟨insert_nonempty .., ne.symm⟩)),
    fun l i _ _ h => if_neg fun m => let ⟨y, a, b⟩ := (flat_stores (F := F) (T := T) (N := N) (C := C) l).2 i m; h y a b⟩
theorem resharingRules : ResharingRules := fun _ _ _ F C _ c _ win out => by
  refine ⟨split_over (routes_beside _) fun _ _ ne _ _ b m => ?_, fun k _ _ => ⟨fun l i h => if_neg fun m => ?_, fun _ => if_neg fun m => ?_⟩⟩
  · obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
    exact sure_map.2 (sure_all _ fun _ => .inl (.inr ⟨insert_nonempty .., ne.symm⟩))
  · obtain ⟨y, a, b⟩ := (line_stores (F := F) (C := C) (c := c) (win := win) (out := out) k l).2.2 i (m.2 rfl)
    exact h y a b
  · exact not_nonempty_empty m.1
theorem pr_never {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, On g p Not) : (Env.random ν).Pr p = 0 := by
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (not_not.1 fun m => ?_))
  obtain ⟨t, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact Graupel.Control.sure_random ν p t (fun g _ => h g) r m (e ▸ trivial)
theorem noClash : NoClash := fun _ _ _ F _ Λ _ _ _ _ B h => pr_never _ fun _ => sure_bind.2 (sure_map.2 (sure_all _ fun r => by
  obtain ⟨_, _ | _ | _, _ | _, _⟩ := r <;> first | exact fun u => u.1 rfl | exact fun u => h _ _ _ u.2))
end Graupel.Keygen.Joins.Control
