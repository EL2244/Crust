import Moulin.Proof.Majority.Roster.FlatWorldPart
import MoulinUnaided.Proof.Whole.Flat.PlanWorld
import MoulinUnaided.Proof.Whole.Flat.WorldTask
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Sides
open Classical Finset Function
open Moulin.Engine.Maj.Sides (renum Aim Renames Ren on_some find?_rel)
variable {G : Setup}

section
variable (t : Moulin.Engine.Task G) (n : ℕ)
theorem renum_nearAll (l : List (Common G)) : nearAll (renum t n) l = nearAll t l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [nearAll, ih]; congr 1; generalize l.length = k; unfold Common.near; split <;> simp
theorem near_renum (l : List (Common G)) : Digest.near (renum t n, l) = (renum t n, (Digest.near (t, l)).2) := by
  rcases t with ⟨_ | _ | _⟩ <;> try rfl
  exact congrArg _ (renum_nearAll ⟨.hand ..⟩ n l)
theorem near_task (d : Digest G) : d.near.1 = d.1 := by unfold Digest.near; split <;> rfl
theorem held_task (d : Digest G) (j) : (d.held j).1 = d.1 := by unfold Digest.held; split; exacts [rfl, near_task d]
theorem held_renum (l : List (Common G)) (j) : Digest.held (renum t n, l) j = (renum t n, (Digest.held (t, l) j).2) := by
  simp only [Digest.held, renum_old]; split; exacts [rfl, near_renum ..]
theorem ridNear_renum (l : List (Common G)) : (Digest.rid (renum t n, l)).near = (renum t n, (Digest.rid (t, l)).near.2) :=
  near_renum t n _
theorem ridNear_task (d : Digest G) : d.rid.near.1 = d.1 := near_task _
theorem nearAll_nil {l : List (Common G)} : nearAll t l = [] ↔ l = [] := by cases l <;> simp [nearAll]
theorem ridNear_nil (d : Digest G) : d.rid.near.2 = [] ↔ d.2 = [] := by
  unfold Digest.near Digest.rid; split <;> simp [nearAll_nil]
end

variable {f : Moulin.Engine.Task G → Option (Moulin.Engine.Task G)} (hf : Ren f) {w w' : World G} (h : Part f w w') {t' : Moulin.Engine.Task G}
section
variable {d : Digest G} (e : f d.1 = some t')
include hf e in
theorem cut_iff (k : Digest G → Digest G) (k₁ : ∀ d, (k d).1 = d.1)
    (k₂ : ∀ t n l, k (renum t n, l) = (renum t n, (k (t, l)).2)) {d₀ : Digest G} {u} (e₀ : f d₀.1 = some u) :
    k (u, d₀.2) = k (t', d.2) ↔ k d₀ = k d := by
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  obtain ⟨n₀, rfl⟩ := hf.1 _ _ e₀
  rw [k₂, k₂]
  constructor
  · intro x
    have y := hf.2 _ _ _ e₀ (e.trans (congrArg some (congrArg Prod.fst x).symm))
    have z : (k d₀).2 = (k d).2 := (congrArg Prod.snd x :)
    calc k d₀ = ((k d₀).1, (k d₀).2) := rfl
      _ = k d := by rw [z, k₁, y, ← k₁ d]
  · intro x
    have y : d₀.1 = d.1 := by rw [← k₁ d₀, x, k₁]
    have z : renum d₀.1 n₀ = renum d.1 n := Option.some.inj (e₀.symm.trans (y ▸ e))
    rw [z]; exact congrArg (Prod.mk _) (congrArg Prod.snd x)
include hf h e in
theorem find_tag (k : Digest G → Digest G) (k₁ : ∀ d, (k d).1 = d.1)
    (k₂ : ∀ t n l, k (renum t n, l) = (renum t n, (k (t, l)).2)) (x : Echo) (j) :
    (w'.tags.find? fun τ => τ.party = j ∧ τ.echo = x ∧ k τ.dg = k (t', d.2)) =
      (w.tags.find? fun τ => τ.party = j ∧ τ.echo = x ∧ k τ.dg = k d).map fun τ => { τ with dg := (t', τ.dg.2) } := by
  rw [h.tags, List.find?_filterMap]
  have same (τ : Tag G) (hk : k τ.dg = k d) : f τ.dg.1 = some t' := by rw [← k₁, hk, k₁, e]
  have : (fun τ : Tag G => ((f τ.dg.1).map fun t => { τ with dg := (t, τ.dg.2) }).any
      fun τ : Tag G => decide (τ.party = j ∧ τ.echo = x ∧ k τ.dg = k (t', d.2))) =
      fun τ => decide (τ.party = j ∧ τ.echo = x ∧ k τ.dg = k d) := funext fun τ => by
    cases e₀ : f τ.dg.1 with
    | none => exact (decide_eq_false fun y => by rw [same τ y.2.2] at e₀; cases e₀).symm
    | some u => simp only [Option.map_some, Option.any_some, cut_iff hf e k k₁ k₂ e₀]
  rw [this]
  cases y : w.tags.find? fun τ => τ.party = j ∧ τ.echo = x ∧ k τ.dg = k d with
  | none => rfl
  | some τ => have z := List.find?_some y; simp [same τ (of_decide_eq_true z).2.2]
include hf h e
theorem Part.tag (x j) : w'.tag x (t', d.2) j = (w.tag x d j).map fun τ => { τ with dg := (t', τ.dg.2) } :=
  find_tag hf h e (·.held j) (held_task · j) (fun t n l => held_renum t n l j) x j
theorem Part.nearTag (x j) : w'.nearTag x (t', d.2) j = (w.nearTag x d j).map fun τ => { τ with dg := (t', τ.dg.2) } :=
  find_tag hf h e (·.near) near_task near_renum x j
theorem Part.tagged (x) : w'.Tagged x (t', d.2) ↔ w.Tagged x d := by
  simp only [World.Tagged, h.tag hf e, Option.isSome_map]
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  simp
theorem Part.nearTagged (x) : w'.NearTagged x (t', d.2) ↔ w.NearTagged x d := by
  simp only [World.NearTagged, h.nearTag hf e, Option.isSome_map]
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  simp
theorem Part.tests (i x) : w'.Tests i x (t', d.2) ↔ w.Tests i x d := by
  simp only [World.Tests, h.tagged hf e, h.nearTagged hf e]
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  simp
theorem Part.coin (x) : w'.coin x (t', d.2) = w.coin x d := by
  simp only [World.coin, h.tag hf e]
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  simp only [renum_old]
  cases (honest d.1.old).head? with
  | none => rfl
  | some i => simp only [Option.bind_some]; cases w.tag x d i <;> rfl
end
include hf h in
theorem find_run {d : Digest G} (e : f d.1 = some t') (k : Digest G → Digest G) (k₁ : ∀ d, (k d).1 = d.1)
    (k₂ : ∀ t n l, k (renum t n, l) = (renum t n, (k (t, l)).2)) (k₃ : ∀ a : Run G, a.dg.2 = [] → k a.dg ≠ k (t', d.2)) (j) :
    (w'.runs.find? fun a => a.party = j ∧ k a.dg = k (t', d.2)) = (w.runs.find? fun a => a.party = j ∧ k a.dg = k d).map (retask · t') := by
  have same {a : Run G} (x : k a.dg = k d) : f a.dg.1 = some t' := by rw [← k₁, x, k₁, e]
  rcases find?_rel h.runs (p := fun a => a.party = j ∧ k a.dg = k d) (p' := fun a => a.party = j ∧ k a.dg = k (t', d.2)) (fun a b r => by
      cases e₀ : f a.dg.1 with
      | none =>
        rw [e₀] at r
        refine (decide_eq_false fun y => k₃ b r.1 y.2).trans (decide_eq_false fun y => ?_).symm
        rw [same y.2] at e₀; cases e₀
      | some u =>
        rw [e₀] at r
        cases (r : b = _)
        exact decide_eq_decide.2 (and_congr_right fun _ => cut_iff hf e k k₁ k₂ e₀)) with ⟨x, y⟩ | ⟨a, b, r, ha, x, y⟩
  · rw [x, y]; rfl
  · rw [same (of_decide_eq_true ha).2] at r
    rw [x, y, show b = _ from r]; rfl
include hf h in
theorem Part.run {d : Digest G} (e : f d.1 = some t') (hd : d.2 ≠ []) (j) : w'.run (t', d.2) j = (w.run d j).map (retask · t') :=
  find_run hf h e id (fun _ => rfl) (fun _ _ _ => rfl) (fun a x y => hd (by rw [← x]; exact (congrArg Prod.snd y).symm)) j
variable {ρ : Rules G} (hρ : ∀ y n, ρ.lay (renum y n) = ρ.lay y) (S : Crs G)
include hf h in
theorem Part.holds {d : Digest G} (e : f d.1 = some t') (hd : d.2 ≠ []) : w'.holds (t', d.2) = w.holds d := funext fun j => by
  have r := find_run hf h e (·.rid.near) ridNear_task ridNear_renum (fun a x y =>
    hd ((ridNear_nil (t', d.2)).1 (by rw [← y]; exact (ridNear_nil _).2 x))) j
  have q (i) : w'.nearTag .one (Digest.rid (t', d.2)) i = _ := h.nearTag hf (d := d.rid) e .one i
  simp only [World.holds, r, q]
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  simp only [renum_new, renum_old]
  split
  · cases List.find? _ w.runs <;> rfl
  · exact sum_congr rfl fun i _ => by cases w.nearTag .one d.rid i <;> rfl
include hf h hρ in
theorem Part.entry {a : Run G} (e : f a.dg.1 = some t') (hd : a.dg.2 ≠ []) :
    w'.entry ρ S (retask a t') = (w.entry ρ S a).map fun x => { x with t := t' } := by
  have kept (j) : (w'.run (t', a.dg.2) j).bind (·.kept) = (w.run a.dg j).bind (·.kept) := by
    rw [h.run hf e hd]; cases w.run a.dg j <;> rfl
  simp only [World.entry, retask, h.holds hf e hd, kept]
  obtain ⟨n, rfl⟩ := hf.1 _ _ e
  rw [scene_renum ρ hρ, share_mark]
  cases a.kept with
  | none => rfl
  | some k => cases x : k.out <;> simp [x]
end MoulinUnaided.Engine.Shared.Sides
