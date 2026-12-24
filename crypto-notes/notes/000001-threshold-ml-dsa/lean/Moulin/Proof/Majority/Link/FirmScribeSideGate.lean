import Moulin.Proof.Majority.Link.FirmScribeBase
import Moulin.Proof.Majority.Link.FirmScribeDefs
import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Box.NatRuns
open MoulinUnaided MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X)
variable {G : Setup} {s : State G} {τ : Party G → Ties}

theorem tiesOf_map {S S' : Type} (φ : S → S') (b : Batch S) : tiesOf (b.map φ) = tiesOf b := by
  funext i
  simp only [tiesOf, Batch.map]
  cases b.attempts i <;> rfl
theorem ties_view {r nb} {x x' : Script G} (hv : x'.view = x.view) {o o'} (ho : x.out (Box.batch r nb) = some o)
    (ho' : x'.out (Box.batch r nb) = some o') : tiesOf o' = tiesOf o := by
  have i := image_batching (φ := (0 : Sh G →ₗ[Fp] Unit)) rfl r nb
  have a := i.out x.supply x.view 0 0
  have b := i.out x'.supply x'.view 0 0
  rw [hv] at b
  rw [Script.out] at ho ho'
  rw [hv] at ho'
  rw [ho] at a
  rw [ho'] at b
  rw [← tiesOf_map (0 : Sh G →ₗ[Fp] Unit) o, ← tiesOf_map (0 : Sh G →ₗ[Fp] Unit) o']
  exact congrArg tiesOf (Option.some.inj (b.symm.trans a))
theorem ties_again {r nb} {x : Script G} {o} (ho : x.out (Box.batch r nb) = some o) (P h) :
    ∀ o' ∈ (x.again P h (Box.batch r nb) o).support, tiesOf o' = tiesOf o := by
  intro o' m
  obtain ⟨x', m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  clear m; rename' m' => m
  simp only [Script.redraw] at m
  obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  cases e : Script.out ⟨update x.tape (some h) t, x.view⟩ (Box.batch r nb) with
  | none => rfl
  | some o' => exact ties_view (x := x) (x' := ⟨update x.tape (some h) t, x.view⟩) rfl ho e
theorem began_start {s₀ : State G} (hr : s₀.runs = s.runs) (hw : s₀.requests = s.requests) (hm : s₀.place = s.place) (u first)
    {stage : Party G → Stage G} (h : ∀ j, Pooled (τ j) (stage j)) : Began τ s (s₀.start u first stage) :=
  .inr ⟨rfl, u, _, congrArg (· ++ [u]) hr, hw, by simp only [State.start, hr, hm]; rfl, fun j => by
    dsimp only; split_ifs; exacts [nofun, h j]⟩
theorem began_made (ρ rid fair held own two) : Began τ s (s.addKeygen ρ rid fair held own two) := by
  unfold State.addKeygen
  refine began_start ?_ ?_ ?_ _ _ fun j => ?_
  exacts [rfl, rfl, rfl, by split_ifs <;> exact nofun]
theorem began_hand (P key ρ rid fair π held own two) : Began τ s (s.addReshare P key ρ rid fair π held own two) := by
  unfold State.addReshare
  refine began_start ?_ ?_ ?_ _ _ fun j => ?_
  exacts [rfl, rfl, rfl, by split_ifs <;> exact nofun]
theorem began_batch (P key A π π') {own} (three) (h : ∀ j, τ j = tiesOf (own j)) :
    Began τ s (s.addBatch P key A π π' own three) := by
  unfold State.addBatch
  refine began_start ?_ ?_ ?_ _ _ fun j => ?_
  · rfl
  · rfl
  · rfl
  · split_ifs
    · refine on_some fun i t m => ?_
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 m
      simp only [h, tiesOf, e, Option.elim]
    · exact nofun
theorem out_of_can {P key nb} {x : Script G} {h o} (e : s.canBatch P key nb x = some (h, o)) :
    x.out (Box.batch (G.cls key.home).row nb) = some o := by
  simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, -, _, a, -, -, rfl⟩ := e
  exact a
theorem make_began (N) : Yields (Began τ s) (MoulinUnaided.Box.answer (.keygen N) s) := by
  simp only [MoulinUnaided.Box.answer]; split
  · exact .any fun _ => .any fun _ => .pure (began_made ..)
  · exact .pure (.inl ⟨rfl, rfl⟩)
theorem hand_began (P key N) : Yields (Began τ s) (MoulinUnaided.Box.answer (.reshare P key N) s) := by
  simp only [MoulinUnaided.Box.answer]; split
  · exact .any fun _ => .any fun _ => .any fun _ => .pure (began_hand ..)
  · exact .pure (.inl ⟨rfl, rfl⟩)
theorem batch_began (P key nb) (x : Script G) :
    Sure (Began (fun _ => (x.out (Box.batch (G.cls key.home).row nb)).elim 0 tiesOf) s) (MoulinUnaided.Box.answer (.batch P key nb x) s) := by
  simp only [MoulinUnaided.Box.answer]; split
  · next h o e =>
    have ho := out_of_can e
    refine (Sure.sample (ties_again ho P h)).bind fun o' t => .any fun _ => .any fun _ => .any fun _ =>
      .pure (began_batch _ _ _ _ _ _ fun j => ?_)
    rw [ho, tiesOf_map, t]; rfl
  · exact .pure (.inl ⟨rfl, rfl⟩)
theorem gate_began (rid a u out) (s : State G) :
    Sure (Began (gateTies a u out) s) ((Join.translate (.gate rid a u out)).serve MoulinUnaided.Box.answer s) := by
  simp only [Join.translate, gateTies]
  cases a.t.kind <;> dsimp only
  · rw [serve_call]; exact .of (make_began _)
  · split_ifs
    · rw [serve_call]; exact batch_began ..
    · exact .pure (.inl ⟨rfl, rfl⟩)
  · split_ifs
    · rw [serve_call]; exact .of (hand_began ..)
    · exact .pure (.inl ⟨rfl, rfl⟩)
theorem gate_noting (rid a u out) (s : State G) (l) :
    (Join.translate (.gate rid a u out)).serve (FirmUp.noting MoulinUnaided.Box.answer FirmUp.adds) (s, l) =
      (fun r => (r.1, r.2, l)) <$> (Join.translate (.gate rid a u out)).serve MoulinUnaided.Box.answer s := by
  simp only [Join.translate]
  cases a.t.kind <;> dsimp only
  · rw [serve_call, serve_call]; rfl
  · split_ifs
    · rw [serve_call, serve_call]; rfl
    · rfl
  · split_ifs
    · rw [serve_call, serve_call]; rfl
    · rfl
theorem enter_began (rid) (e : Entered G) (s : State G) : Yields (Began (enterTies e) s) (Join.enter rid e s) := by
  rw [Join.enter, enterTies]
  split_ifs
  · cases e.t.kind <;> dsimp only
    · exact .pure (began_made ..)
    · exact .any fun _ => .any fun _ => .any fun _ => .pure (began_batch _ _ _ _ _ _ fun _ => rfl)
    · exact .any fun _ => .pure (began_hand ..)
  · exact .pure (.inl ⟨rfl, rfl⟩)
end Moulin.Proof.Real.Firm.Scribe
