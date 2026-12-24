import Ml87.Glaze.Centred.Game.Proof.Engine.Defs
-- A copy of `Glaze.Centred.Game.Proof.Engine.Gives` at the constants of ML-DSA-87.
/-! # The redraw gives the honest members what the ideal coins deal -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Results Setup Account Secrets Heard Var Sh share part prior)
open MoulinUnaided.Engine (Consistent honestPart)

/-- A value modulo `P` as a score. -/
def scoreOf : Fp →+ Score where
  toFun x := x.val
  map_zero' := by simp
  map_add' x y := by simp only [ZMod.natCast_val]; exact ZMod.cast_add (by norm_num) x y
/-- Place `i` of the values of a list of formulas. -/
def placeOf (l : List Form) (i : ℕ) : (Form → Fp) →+ Score where
  toFun g := scoreOf ((l.map g).getD i 0)
  map_zero' := by cases h : l[i]? <;> simp [h]
  map_add' g g' := by cases h : l[i]? <;> simp [h]
/-- The coin of an attempt is additive in the values of the formulas. -/
def coinOn (l : List Form) (k : ℕ) : (Form → Fp) →+ Coin where
  toFun g := coinAt (l.map g) k
  map_zero' := by
    have h (i) : ((((l.map 0).getD i (0 : Fp)).val : ℕ) : Score) = 0 := (placeOf l i).map_zero
    simp only [coinAt, h]; rfl
  map_add' g g' := by
    have h (i) : ((((l.map (g + g')).getD i (0 : Fp)).val : ℕ) : Score) =
      (((l.map g).getD i (0 : Fp)).val : ℕ) + (((l.map g').getD i (0 : Fp)).val : ℕ) := (placeOf l i).map_add g g'
    simp only [coinAt, h]; rfl
theorem coinAt_past {y : List Fp} {k : ℕ} (h : y.length ≤ 23 * k) : coinAt y k = 0 := by
  have e (v) : y.getD (23 * k + v) 0 = 0 := List.getD_eq_default _ _ (by omega)
  simp only [coinAt, e, ZMod.val_zero, Nat.cast_zero]; rfl

section
variable {G : Setup}
theorem on_zero (f : Form) : f.on 0 = 0 := by simp [Moulin.Engine.Form.on]
theorem on_rest {ι : Type} (f : Form) (T : Finset ι) (v : Var → Fp) (x : ι → Var → Fp) :
    f.on (v - ∑ o ∈ T, x o) + ∑ o ∈ T, f.on (x o) = f.on v := by
  simp only [Moulin.Engine.Form.on, Pi.sub_apply, Finset.sum_apply, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm, sub_add_cancel]
attribute [local irreducible] Moulin.Engine.Form.on
theorem share_eq (P : Finset (Moulin.Engine.Party G)) (j) (s : Sh G) :
    share P j s = s.1 (some j) + if ∀ i ∈ P, j ≤ i then s.2 else 0 := by
  unfold share; split_ifs <;> rfl
theorem part_eq (o) (s : Sh G) : part o s = s.1 o := rfl
theorem name_other (a : Account G) (u : Secrets) (f : Form) {o} (h : o ≠ some a.h) : (a.name u f).1 o = f.on (a.σ o) :=
  congrArg f.on (if_neg h)
/-- The shares of the members and of the coordinator sum to the value. -/
theorem shares_sum (a : Account G) (u : Secrets) (hh : a.h ∈ a.t.old) (hz : ∀ j ∉ a.t.old, a.σ (some j) = 0) (f : Form) :
    ∑ j ∈ a.t.old, share a.t.old j (a.name u f) + f.on (a.σ none) = f.on (a.L.exact u.1) + f.2 := by
  have ne : a.t.old.Nonempty := ⟨_, hh⟩
  have c : ∑ j ∈ a.t.old, (if ∀ i ∈ a.t.old, j ≤ i then (a.name u f).2 else 0) = f.2 := by
    rw [sum_eq_single_of_mem (a.t.old.min' ne) (min'_mem _ _), if_pos fun i hi => min'_le _ i hi]
    exacts [rfl, fun j hj n => if_neg fun h => n (le_antisymm (h _ (min'_mem _ _)) (min'_le _ _ hj))]
  have s : ∑ j ∈ a.t.old, (a.name u f).1 (some j) = ∑ j, (a.name u f).1 (some j) := sum_subset (subset_univ _) fun j _ hj => by
    rw [name_other a u f (o := some j) fun e => hj (Option.some.inj e ▸ hh), hz j hj, on_zero]
  have t : ∑ o, (a.name u f).1 o = f.on (a.L.exact u.1) := by
    rw [← add_sum_erase _ _ (mem_univ (some a.h)), sum_congr rfl fun o ho => name_other a u f (ne_of_mem_erase ho), ← filter_ne']
    exact (congrArg (f.on · + _) (if_pos rfl)).trans (on_rest ..)
  rw [Fintype.sum_option, name_other a u f (o := none) nofun] at t
  simp only [share_eq]
  rw [sum_add_distrib, c, s, ← t, add_right_comm, add_comm (f.on (a.σ none))]
/-- The share of another holder does not read the secrets. -/
theorem share_other (a : Account G) (u u' : Secrets) {j} (h : j ≠ a.h) (f : Form) :
    share a.t.old j (a.name u' f) = share a.t.old j (a.name u f) := by
  rw [share_eq, share_eq, name_other a u f (by simpa using h), name_other a u' f (by simpa using h),
    show (a.name u' f).2 = f.2 from rfl, show (a.name u f).2 = f.2 from rfl]
theorem rounds_length (r : Request) (cells) (ls t) {h₀ last : Heard G} {seen out}
    (h : (r.rounds cells ls t).Ran h₀ seen (some out) last) : out.held.length = 23 * r.A := by
  induction ls generalizing t h₀ seen with
  | nil => obtain ⟨-, e, -⟩ := h; cases e; simp
  | cons l ls ih => obtain ⟨_, _, _, _, -, -, h⟩ := h; exact ih _ h
/-- A layout that gives outputs has an accepted request, and 23 outputs for each attempt. -/
theorem ran_layout (r : Request) (ok : Prop) {cells g} {h₀ last : Heard G} {seen out}
    (h : ((r.layout ok G).run cells g).Ran h₀ seen (some out) last) : ok ∧ out.held.length = 23 * r.A := by
  simp only [Request.layout, Request.program] at h
  split_ifs at h with h1 h2
  · exact ⟨h1, rounds_length r cells _ _ h⟩
  all_goals cases h.2.1
end

variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ}
theorem consistent_ok {w} {a : Account (setup Γ C R)} {u out} (hc : Consistent layout w a u out) :
    (#a.t.old = (Γ.row (order a.t).row).T' ∧ (Row.request (Γ.row (order a.t).row) (order a.t).size).Accepted) ∧ out.held.length = 23 * (order a.t).size := by
  have h := hc.2.1.2.2.2.2.2
  rw [hc.1] at h
  exact ran_layout _ _ h

theorem gives (hV : Values) : Gives := fun Γ C R w a u out hc => by
  have len := (consistent_ok hc).2
  have hh := (mem_sdiff.1 hc.2.1.2.2.2.1).1
  have hz := fun j hj => (hc.2.1.2.2.2.2.1 j hj).1
  have D : (named a u out).deal = (each (order a.t).size fun _ => (Γ.row (order a.t).row).values).map fun x k =>
      if h : k < (order a.t).size then update ((named a u out).named k) a.h
        (x ⟨k, h⟩ - ∑ l ∈ a.t.old, (named a u out).named k l) else 0 := rfl
  rw [D, ← hV Γ C R w a u out hc, PMF.map_comp, PMF.map_comp]
  congr 1
  funext u' k i
  show coinAt (if i ∈ a.t.old \ C then out.held.map fun f => share a.t.old i (a.name u' f) else []) k = if i ∈ a.t.old \ C then _ else 0
  split_ifs with hi hk
  rotate_left
  · exact coinAt_past (by rw [List.length_map, len]; exact Nat.mul_le_mul_left _ (not_lt.1 hk))
  · exact coinAt_past (Nat.zero_le _)
  have N (l) : (named a u out).named k l =
      coinOn out.held k fun f => if l = a.h then f.on (a.σ none) else share a.t.old l (a.name u' f) := by
    refine congrArg (coinOn out.held k) (funext fun f => ?_)
    split_ifs with e
    exacts [(part_eq ..).trans (name_other a u f (o := none) nofun), (share_other a u u' e f).symm]
  by_cases e : i = a.h
  · subst e
    rw [update_self, sum_congr rfl fun l _ => N l, ← map_sum]
    refine Eq.trans ?_ ((coinOn out.held k).map_sub ..)
    refine congrArg (coinOn out.held k) (funext fun f => ?_)
    rw [Pi.sub_apply, Finset.sum_apply, ← shares_sum a u' hh hz, ← add_sum_erase _ _ hh, ← add_sum_erase _ _ hh, if_pos rfl,
      sum_congr rfl fun l hl => if_neg (ne_of_mem_erase hl), add_assoc, add_comm (f.on (a.σ none)), add_sub_cancel_right]
  · rw [update_of_ne e, N]
    exact congrArg (coinOn out.held k) (funext fun f => (if_neg e).symm)

end Glaze.Game.OnEngine
