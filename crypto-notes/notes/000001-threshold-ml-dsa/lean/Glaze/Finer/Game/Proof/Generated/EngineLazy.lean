import Glaze.Finer.Game.Statement.WiredEngine
import Glaze.Finer.Game.Proof.Engine.Translate
-- A copy of `Glaze.Game.Proof.Generated.EngineLazy` for cells of 11 bits and more signers.
/-! # Coins of many keys that are dealt before the first take -/
noncomputable section
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Function Classical
open MoulinUnaided.Joined (Comm)
open OnEngine (put clear dealOne put_self put_ne put_put put_comm take_dealOne make_eq dealOne_none clear_clear comm_still comm_sample map_sample)
attribute [local irreducible] Prog.Same
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

abbrev Purse (Γ : Setting) := Ident Γ.ρ → Ideal Γ
def oneAt (w : Ident Γ.ρ × B32) (c : Purse Γ) : PMF (Purse Γ) := (dealOne C w.2 (c w.1)).map (update c w.1)
def allAt : List (Ident Γ.ρ × B32) → Purse Γ → PMF (Purse Γ) | [], c => .pure c | w :: L, c => (oneAt C w c).bind (allAt L)
def onCoins {π : Suite Γ.ρ} (κ : Purse Γ → PMF (Purse Γ)) (z : Register π) : PMF (Register π) := (κ z.coins).map fun c => { z with coins := c }
variable {C} {α : Type}
theorem lift_one {g : Ideal Γ → PMF (α × Ideal Γ)} (x : Ident Γ.ρ)
    (h : ∀ id z, ((g z).bind fun r => (dealOne C id r.2).map (r.1, ·)) = (dealOne C id z).bind g) (w) (c : Purse Γ) :
    (((g (c x)).map fun r => (r.1, update c x r.2)).bind fun r => (oneAt C w r.2).map (r.1, ·)) =
      (oneAt C w c).bind fun c => (g (c x)).map fun r => (r.1, update c x r.2) := by
  obtain ⟨y, id⟩ := w
  simp only [oneAt, PMF.bind_map, PMF.map_comp, comp_def]
  by_cases e : y = x
  · subst e
    have := congrArg (PMF.map fun r : α × Ideal Γ => (r.1, update c y r.2)) (h id (c y))
    simpa only [PMF.map_bind, PMF.map_comp, comp_def, update_self, update_idem] using this
  · simp only [update_of_ne e, update_of_ne (Ne.symm e), update_comm e]
    exact PMF.bind_comm ..
theorem comm_allAt {f : Purse Γ → PMF (α × Purse Γ)}
    (h : ∀ w c, ((f c).bind fun r => (oneAt C w r.2).map (r.1, ·)) = (oneAt C w c).bind f) :
    ∀ L c, ((f c).bind fun r => (allAt C L r.2).map (r.1, ·)) = (allAt C L c).bind f
  | [], c => by simp only [allAt, PMF.pure_map, PMF.pure_bind]; exact PMF.bind_pure _
  | w :: L, c => by
    rw [allAt, PMF.bind_bind, ← funext (comm_allAt h L)]
    simp only [← PMF.bind_bind, ← h]
    simp only [allAt, PMF.map_bind, PMF.bind_map, PMF.bind_bind, comp_def]
variable {π : Suite Γ.ρ} {O : Type} {RO : O → Type}
/-- A call that changes no coins, and whose effect does not read them. -/
theorem comm_pure (κ : Purse Γ → PMF (Purse Γ)) {a : Register π → α} {f : Register π → Register π} (z : Register π)
    (ha : ∀ c, a { z with coins := c } = a z) (hf : ∀ c, f { z with coins := c } = { f z with coins := c }) (hc : (f z).coins = z.coins) :
    Comm (RO := RO) (onCoins κ) (fun z => pure (a z, f z)) z := by
  simp only [Comm, pure_bind, onCoins, hc]
  refine .trans ?_ (Prog.Same.sample_map ..).symm
  refine .trans ?_ (.of_eq (congrArg _ (funext fun c => congrArg pure (congrArg₂ Prod.mk (ha c) (hf c)).symm)))
  simpa only [bind_pure_comp, Functor.map_map] using (map_sample (RO := RO) (κ z.coins) _).symm.map (fun r : Register π => (a z, r))
theorem comm_register (L) (bad : Party Γ.ρ → Prop) (c : Option (Party Γ.ρ)) (x : Ask₆ π) (z : Register π)
    (h : (∃ i ∉ C, c = some i) ∨ ¬ x matches .coins ..) : Comm (RO := RO) (onCoins (allAt C L)) (register bad c x) z := by
  cases x with
  | enrol vk ek => exact comm_pure _ z (fun _ => rfl) (fun _ => by dsimp only; split_ifs; rfl; cases c <;> rfl) (by split_ifs; rfl; cases c <;> rfl)
  | describe => exact comm_pure _ z (fun _ => rfl) (fun _ => rfl) rfl
  | live x => exact comm_pure _ z (fun _ => rfl) (fun _ => by split_ifs <;> rfl) (by split_ifs <;> rfl)
  | coins x y =>
    obtain ⟨i, hi, rfl⟩ := h.resolve_right (by simp)
    let g := ideal₂ bad (some i) y.1
    let f (z : Register π) : PMF (y.1.Ans × Register π) := if x ∈ z.live then (g (z.coins x)).map fun r => (r.1, { z with coins := update z.coins x r.2 })
      else (g {}).map (·.1, z)
    have e (z) : (register (R := RO) bad (some i) (.coins x y) z).Same (sample (f z)) := by
      simp only [register, f]; split_ifs <;> exact map_sample ..
    refine .trans (Prog.Same.left (e z) _) (.trans (comm_sample (f := f) ?_) (Prog.Same.right _ fun z => (e z).symm))
    simp only [f, onCoins, PMF.bind_map, PMF.map_comp, comp_def]
    split_ifs with l
    · have one (id z) : ((g z).bind fun r => (dealOne C id r.2).map (r.1, ·)) = (dealOne C id z).bind g := by
        obtain ⟨y, hy⟩ := y
        cases y <;> first | exact take_dealOne hi .. | cases hy
        simp only [g]; rw [funext (make_eq _ _ _ _ _), PMF.pure_bind]; rfl
      have := congrArg (PMF.map fun r : y.1.Ans × Purse Γ => (r.1, ({ z with coins := r.2 } : Register π)))
        (comm_allAt (lift_one x one) L z.coins)
      simpa only [PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def] using this
    · simp only [PMF.bind_map, comp_def]; exact PMF.bind_comm ..
theorem allAt_none {x id} : ∀ {L} {c c' : Purse Γ}, c' ∈ (allAt C L c).support → ((c' x).coins id = none ↔ (c x).coins id = none)
  | [], _, _, h => by cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  | w :: _, c, _, h => by
    obtain ⟨_, h₁, h₂⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
    refine (allAt_none h₂).trans ?_
    by_cases e : x = w.1
    · subst e; rw [update_self]; exact dealOne_none hz
    · rw [update_of_ne e]
theorem allAt_put {x id} (p : Coins Γ) (u) : ∀ L (c : Purse Γ), (c x).coins id = none →
    allAt C L (update c x (put (c x) id (clear C p u))) = (allAt C L c).map fun c => update c x (put (c x) id (clear C p u))
  | [], _, _ => by rw [allAt, allAt, PMF.pure_map]
  | w :: L, c, h => by
    have keep {c'} (h' : c' ∈ (oneAt C w c).support) : (c' x).coins id = none :=
      (allAt_none (L := [w]) ((PMF.mem_support_bind_iff _ _ _).2 ⟨c', h', (PMF.mem_support_pure_iff _ _).2 rfl⟩)).2 h
    rw [allAt, allAt, PMF.map_bind, bind_congr_support _ fun c' h' => (allAt_put p u L c' (keep h')).symm]
    obtain ⟨y, id'⟩ := w
    simp only [oneAt, PMF.bind_map, comp_def]
    by_cases e : y = x
    · subst e
      have := OnEngine.dealAll_put (C := C) p u [id'] (c y) h
      simp only [OnEngine.dealAll, PMF.bind_pure] at this
      rw [update_self, show dealOne C id' _ = _ from this]
      simp only [PMF.bind_map, comp_def, update_self, update_idem]
    · simp only [update_of_ne e, update_of_ne (Ne.symm e), update_comm e]
theorem allAt_new {x id} {p : Coins Γ} (hp : p.shares = none) (L) {c : Purse Γ} (h : (c x).coins id = none) :
    allAt C ((x, id) :: L) (update c x (put (c x) id p)) =
      (allAt C L c).bind fun c' => p.deal.map fun u => update c' x (put (c' x) id (clear C p u)) := by
  simp only [allAt, oneAt, dealOne, update_self, put_self, hp, Option.elim_some, Option.elim_none, PMF.bind_map, comp_def, put_put,
    update_idem, allAt_put p _ L c h]
  exact PMF.bind_comm ..

end Glaze.Game.Generated.Engined
