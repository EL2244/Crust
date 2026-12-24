import Glaze.Centred.Streams.Statement
import Glaze.Centred.Proof.Names.Top
/-! # The two logs -/
noncomputable section
namespace Glaze.Game.Streams.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Named Named.Early
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable {T T' : Table₇} {a : Rho × Mat} {w : Log (scheme₈ N)} {w' : Log (scheme N)} {n : Numbers} {Qr : ℕ} {s : Shelf} {i : Party Γ.ρ} {run : ℕ}

abbrev Hash₅ (Γ : Setting) := (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ
/-- A log of the game on streams, read as one with direct draws. -/
def down (w : Log (scheme N)) : Log P.draws.scheme :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
theorem relog_step (i run x y l) : Event.step (S := scheme₇ P.draws) i run x y l ∈ (relog N w).events ↔ Event.step (S := scheme₈ N) i run x y l ∈ w.events :=
  ⟨fun h => by obtain ⟨e, m, q⟩ := List.mem_map.1 h; cases e <;> cases q; exact m, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
theorem down_step (i run x y l) : Event.step (S := P.draws.scheme) i run x y l ∈ (down w').events ↔ Event.step (S := scheme N) i run x y l ∈ w'.events :=
  ⟨fun h => by obtain ⟨e, m, q⟩ := List.mem_map.1 h; cases e <;> cases q; exact m, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
theorem relog_corrupt : (relog N w).Corrupt = w.Corrupt := funext fun _ => propext
  ⟨fun h => by obtain ⟨e, m, q⟩ := List.mem_map.1 h; cases e <;> cases q; exact m, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
theorem down_corrupt : (down w').Corrupt = w'.Corrupt := funext fun _ => propext
  ⟨fun h => by obtain ⟨e, m, q⟩ := List.mem_map.1 h; cases e <;> cases q; exact m, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
variable (C T a w w') in
def Logs : Prop := Named.Logs C T a (relog N w) (down w')

namespace Logs
theorem start (pub) : Logs (N := N) C T a ⟨pub, C.toList.map .corrupt⟩ ⟨pub, C.toList.map .corrupt⟩ := by
  simp only [Logs, relog, down, List.map_map]; exact Named.Logs.start pub
variable (h : Logs C T a w w')
include h
theorem bad : w.Corrupt = (· ∈ C) := relog_corrupt.symm.trans (Named.Logs.bad h)
theorem bad' : w'.Corrupt = (· ∈ C) := down_corrupt.symm.trans (Named.Logs.bad' h)
theorem started (i run t) : w'.Started i run t ↔ w.Started i run t := by
  simpa only [Log.Started, relog_step, down_step] using Named.Logs.started h i run t
theorem noted (i run y) : ¬ w.Noted i run y := by simpa only [Log.Noted, relog_step] using Named.Logs.noted h i run y
theorem noted' (i run y) : ¬ w'.Noted i run y := by simpa only [Log.Noted, down_step] using Named.Logs.noted' h i run y
theorem pub : w'.pub = w.pub := Named.Logs.pub h
theorem grow (g : Grows T T') : Logs C T' a w w' := Named.Logs.grow h g
theorem skip (x o) : Logs C T a (w.add (.step i run (.inr x) o [])) w' := Named.Logs.skip h x o
theorem command (t o o') : Logs C T a (w.add (.step i run (.inl t) o [])) (w'.add (.step i run (.inl t) o' [])) := Named.Logs.command h t o o'
theorem step (hs : Shelved Γ T a s) {x y} (e : s.inward x = some y) {o o'}
    (same : ∀ id b r os, x = .other (.answer id b r, os) → o = .inner o') :
    Logs C T a (w.add (.step i run (.inr x) o [])) (w'.add (.step i run (.inr y) o' [])) := Named.Logs.step h hs e same
theorem allows (c : ¬ Collides T) (hs : Shelved Γ T a s) {x y} (e : s.inward x = some y)
    (al : (model₈ N n Qr).allows w i run (.inr x)) : (model N n.unnamed Qr).allows w' i run (.inr y) :=
  Named.Logs.allows (i := i) (run := run) h c hs e al
theorem won {f : Forgery (types Γ)} (v : (model₈ N n Qr).Protects w (strictAt 0) f.origin ∧ (model₈ N n Qr).New w w.Approved false 0 f) :
    (model N n.unnamed Qr).Protects w' (strictAt 0) f.origin ∧ (model N n.unnamed Qr).New w' w'.Approved false 0 f := by
  have agreed {s x y} : (model N n.unnamed Qr).Agreed w' s x y = (model₈ N n Qr).Agreed w s x y := by
    simp only [Model.Agreed, Model.Enough, Model.Honest, Log.Party, h.started, h.bad, h.bad', h.noted, h.noted', exists_false, and_false]
  have reach {s x y} (r : (model N n.unnamed Qr).Reach w' s x y) : (model₈ N n Qr).Reach w s x y := by
    induction r with
    | first => exact .first
    | next _ m ih => exact .next ih (agreed ▸ m)
  refine ⟨⟨.inl ?_, fun x r => ?_⟩, fun x l t => v.2 x ?_ ?_⟩
  · exact h.pub ▸ v.1.1.resolve_right fun ⟨_, _, _, _, _, _, _, m⟩ => h.noted _ _ _ m
  · have := v.1.2 x (reach r)
    simp only [Model.Fit, Model.Honest, Log.Party, h.bad, h.bad', h.noted, h.noted', exists_false, and_false] at this ⊢
    exact this
  · cases l with
    | first => exact .first
    | next _ _ _ m => obtain ⟨_, _, _, _, _, m⟩ := m; exact (h.noted' _ _ _ m).elim
  · obtain ⟨r, e, c, hc, i, e', run, m⟩ := t
    exact ⟨r, e, c, hc, i, e', run, (h.started ..).1 m⟩
end Logs

end Glaze.Game.Streams.Naming
