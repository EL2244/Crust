import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Centred.Statement.Offered
-- A copy of `Glaze.Centred.Proof.Plants.SessionsSteps` at the constants of ML-DSA-87.
/-! # Steps under a key read no `u₀`, and the verdict of the game -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R}

section Layers
def resetVault (u : Pair) (v : Vault Γ) : Vault Γ := { v with key := ⟨v.key.piece, update v.key.estimate ∅ u⟩ }
def resetInner (u : Pair) (s : State₂ Γ) : State₂ Γ := ((s.1.1, s.1.2.1, resetVault u s.1.2.2), s.2)
/-- The state with `u` in place of the estimate of the empty group. -/
def reset (u : Pair) (s : (scheme₇ D).State) : (scheme₇ D).State := (((resetInner u s.1.1.1, s.1.1.2), s.1.2), s.2)
variable (h : Unweighted Γ.Δ) (u : Pair)
include h
theorem rest_reset (d : Deal Γ.ρ) (S i) : Γ.Δ.rest ⟨d.piece, update d.estimate ∅ u⟩ S i = Γ.Δ.rest d S i := by
  have e : (Deal.heldBy ⟨d.piece, update d.estimate ∅ u⟩ i).estimate = update (d.heldBy i).estimate ∅ u := by
    funext G
    by_cases z : G = ∅
    · subst z; simp [Deal.heldBy]
    · simp [Deal.heldBy, z]
  rw [Dealer.rest, e, h]; rfl
theorem operate_reset (k : Public) (i) (x : Op Γ) (v : Vault Γ × D.Store) :
    (fun r => (r.1, resetVault u r.2.1, r.2.2)) <$> D.operate k i x v = D.operate k i x (resetVault u v.1, v.2) := by
  cases x with
  | join id S B =>
    simp only [Draws.operate, resetVault, rest_reset h, map_bind]
    refine congrArg _ (funext fun b => ?_)
    split
    · simp only [map_bind]
      refine congrArg _ (funext fun d => ?_)
      split
      · simp only [map_bind, map_pure]
      · rfl
    · rfl
  | commit id S B b => simp only [Draws.operate, resetVault, rest_reset h, map_bind, map_pure]
  | score id S B n c =>
    simp only [Draws.operate, resetVault, rest_reset h, map_bind]
    refine congrArg _ (funext fun b => ?_)
    split
    · simp only [Functor.map_map]
    · rfl
  | respond id S n ct c os => simp only [Draws.operate, map_bind, map_pure]; rfl
  | «open» id b w => rfl
  | _ => simp only [Draws.operate, Game.operate, Functor.map_map]
theorem inner_reset (i run sent x) (s : State₂ Γ) (t : D.Store) :
    D.inner i run (sent, x, resetInner u s) t = (fun r => ((r.1.1, resetInner u r.1.2), r.2)) <$> D.inner i run (sent, x, s) t := by
  simp only [Draws.inner, resetInner, ← serve_abs (fun v : Vault Γ × D.Store => (resetVault u v.1, v.2)) (operate_reset h u s.1.1 i) _ (s.1.2.2, t), serve_map,
    Functor.map_map]
  rfl
theorem step₂_reset (i run x) (s : State₂ Γ) (t : D.Store) :
    D.step₂ i run x (resetInner u s) t = (fun r => ((r.1.1, resetInner u r.1.2), r.2)) <$> D.step₂ i run x s t := by
  rcases x with c | x
  · simp only [Draws.step₂, outer, serve_map, serve_call, inner_reset h, Functor.map_map]
  cases x with
  | pool7 id x =>
    simp only [Draws.step₂, outer, serve_seq, serve_via, serve_call, serve_still, via_self, serve_map, map_bind, bind_map_left]
    rw [show (resetInner u s).2 id = s.2 id from rfl]
    cases s.2 id
    · simp only [Option.elim, pure_bind, inner_reset h, Functor.map_map]
    · simp only [Option.elim_some, bind_assoc, bind_map_left]
      refine congrArg _ (funext fun a => congrArg _ (funext fun r => ?_))
      rcases r with _ | r
      · simp only [Option.elim, inner_reset h, Functor.map_map]
      · show _ <$> D.inner i run (_, _, resetInner u (s.1, update s.2 id (some r.2))) t = _
        simp only [Option.elim, inner_reset h, Functor.map_map]
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x =>
    simp only [Draws.step₂, outer, serve_via, serve_call, serve_still, via_self]
    rw [show (resetInner u s).2 id = s.2 id from rfl]
    cases s.2 id
    · rfl
    · simp only [Option.elim_some, map_bind, Functor.map_map]
      refine congrArg _ (funext fun a => congrArg (· <$> _) (funext fun r => ?_))
      cases r <;> rfl
  | _ => simp only [Draws.step₂, outer, serve_map, serve_call, inner_reset h, Functor.map_map] <;> rfl
theorem scheme_reset (i run y) (s : D.scheme.State) : D.scheme.step i run y () ((resetInner u s.1.1, s.1.2), s.2) =
    (fun r => (r.1, (resetInner u r.2.1.1, r.2.1.2), r.2.2)) <$> D.scheme.step i run y () s := by
  dsimp only
  split
  · rfl
  · rw [step₂_reset h, serve_map, Functor.map_map, Functor.map_map]
theorem step_reset (i run y) (s : (scheme₇ D).State) :
    (scheme₇ D).step i run y () (reset u s) = (fun r => (r.1, reset u r.2)) <$> (scheme₇ D).step i run y () s := by
  have e := fun y => scheme_reset h u i run y s.1
  dsimp only [reset] at e ⊢
  simp only [e, via_map, Functor.map_map]
  rcases y with c | x
  · simp only [wrapped, Functor.map_map]
  cases x with
  | install r file => simp only [wrapped, Functor.map_map]; rfl
  | _ =>
    simp only [wrapped]
    cases s.2.inward _
    · rfl
    · simp only [Option.elim_some, map_bind, bind_map_left, Functor.map_map]
end Layers
theorem step_notes (i run y) (s : (scheme₇ D).State) :
    (scheme₇ D).step i run y () s = (fun r => ((r.1.1, []), r.2)) <$> (scheme₇ D).step i run y () s := by
  dsimp only; rw [Functor.map_map]

/-- Steps alone, and no command but a request to sign. -/
def Plain (l : List (Event (scheme₇ D))) : Prop := ∀ e ∈ l, ∃ i run y o, e = .step i run y o [] ∧ (y.isLeft → y matches .inl (.sign _))
def corrupts (C : Finset (Party Γ.ρ)) : List (Event (scheme₇ D)) := C.toList.map (Event.corrupt (S := scheme₇ D))
variable {C : Finset (Party Γ.ρ)} {l : List (Event (scheme₇ D))} {w w' : Log (scheme₇ D)}
theorem corrupt_eq (h : Plain l) (e : w.events = l ++ corrupts C) : w.Corrupt = (· ∈ C) := by
  funext i
  have no : Event.corrupt i ∉ l := fun m => by obtain ⟨_, _, _, _, ⟨⟩, -⟩ := h _ m
  simp only [Log.Corrupt, e, List.mem_append, no, false_or, corrupts, List.mem_map, mem_toList, Event.corrupt.injEq, exists_eq_right]
theorem started_iff (e : w.events = w'.events ++ corrupts C) {i run t} : w.Started i run t ↔ w'.Started i run t := by
  simp only [Log.Started, e, List.mem_append, corrupts, List.mem_map, reduceCtorEq, and_false, exists_false, or_false]
theorem allows_iff (e : w.events = w'.events ++ corrupts C) {Qa Qs Qr i run y} :
    (model₇ D Qa Qs Qr).allows w i run y ↔ (model₇ D Qa Qs Qr).allows w' i run y := by
  have drop {β : Type} (f : Event (scheme₇ D) → Option β) (hf : ∀ i, f (.corrupt i) = none) : w.events.filterMap f = w'.events.filterMap f := by
    simp only [e, List.filterMap_append, corrupts, List.filterMap_map, List.append_right_eq_self, List.filterMap_eq_nil_iff]
    exact fun a _ => hf a
  simp only [model₇, requests, Named.answers]
  rw [drop _ fun _ => rfl, drop _ fun _ => rfl]
theorem verdict_eq {test Qa Qs Qr} {d : Deal Γ.ρ} {c : Config (scheme₇ D)} {k : Public} {M σ} (few : #C < Γ.ρ.T) (h : Plain w'.events)
    (pub : c.log.pub.1 = k) (e : c.log.events = w'.events ++ corrupts C)
    (new : ∀ i run r, w'.Started i run (.sign r) → r.share = holding k → r.msg ≠ M) (clear : ∀ i ∉ C, Clear Γ.Δ test d i) :
    (signing D).verdict (model₇ D Qa Qs Qr) test C d ⟨holding k, M, σ⟩ (some c) = onOracles (accepts (world₃ Γ).hash 75 k.pk M σ) := by
  let G := model₇ D Qa Qs Qr
  have still (g g') : ¬ G.Agreed c.log false g g' := by
    rintro ⟨aux, _, -, i, -, run, s⟩
    obtain ⟨o, l, m⟩ := (started_iff e).1 s
    obtain ⟨_, _, _, _, ⟨⟩, t⟩ := h _ m
    cases t rfl
  have safe : G.Protects c.log (strictAt 0) (holding k) := by
    refine ⟨.inl (by rw [← pub]), fun g r => ?_⟩
    cases r with
    | next _ a => exact (still _ _ a).elim
    | first =>
      have same : {j ∈ (holding k).com.parties | ¬ G.Honest c.log (holding k) j} = C := by
        ext j
        simp [holding, Model.Honest, Log.Party, corrupt_eq h e, G, model₇, Model.static]
      show #_ < Γ.ρ.T ∧ #_ ≤ Γ.ρ.T - 1
      rw [same]; omega
  have fresh : G.New c.log c.log.Approved false 0 ⟨holding k, M, σ⟩ := fun g r => by
    cases r with
    | next _ a => exact (still _ _ a).elim
    | first =>
      rintro ⟨r, ⟨a, b⟩, _, -, i, -, run, s⟩
      exact new i run r ((started_iff e).1 s) a b
  simp only [G] at safe fresh
  simp only [Keyed.verdict, Option.elim, Model.unapproved, Model.forged, Model.valid, bind_assoc, pure_bind, eq_true safe, eq_true fresh,
    eq_true clear, and_true]
  exact bind_pure _

end Glaze.Game.Generated.Plants.Keyed
