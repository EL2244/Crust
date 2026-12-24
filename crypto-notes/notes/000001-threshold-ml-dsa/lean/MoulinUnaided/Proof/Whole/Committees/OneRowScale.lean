import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Shared.FirmWholeCalls
import MoulinUnaided.Proof.Shared.RowAfter
import MoulinUnaided.Proof.Shared.RowCells
open Common.Hop Shared.Gauss.Core Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Scale
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool MoulinUnaided.Whole.Parts.Layouts
open Moulin.Engine (Move Code After Face Mid Top Mode World M Rules)
open MoulinUnaided.Engine.Shared (Naming)
open Moulin.Base
open MoulinUnaided.Whole.SeedLayer (Taking pulled)
open MoulinUnaided.Whole.CrsLayer (Supply text layered marks)
open Common.Hop (lower)
open Shared.Gauss.Top (Owed Credit)
open Shared.Gauss.Core (calls_map)
open Common.Hop.Pass (weigh_bind)
open MoulinUnaided.Whole.Parts.Layouts.Firm (Scaled)
open MoulinUnaided.Whole.Parts.Shapes (answer_base cnt_on after_planting gate_text gate_mixed)
open Quantum (yields_map yields_bind yields_all)
open Moulin.Proof.Box (X)
section
variable {β α : Type} {E : Moulin.Engine.Setup} {F : Face E} {o : F.Q → Bool} {w j : ℕ}

section
variable (ν : Naming E) {K : After F α} {φ : K.σ → ℕ} (hK : Scaled K o w j φ)
include hK
theorem owed {ι : Type} (ρ : Rules E) (pre : ι → M β) (post : β → Mid F (Crs ν.N × Mode F)) (acc : World E → Prop)
    (hp : ∀ b, Law.Spends asks (ofCoins (post b)) 0 fun y _ => Lean y.2) :
    Owed (Engine.Shared.under ν ρ K pre post acc) (Move.isOra o) (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) w j := by
  obtain ⟨g, h⟩ := hK.plain
  refine ⟨fun _ x => match x with
    | .base y => some <$> lower (g y) | .look => pure [] | .start .. | .audit _ | .coin .. | .pass .. | .reply .. => pure none,
    fun t => Lean t.1.2, fun t => j * φ t.2.2, ⟨fun s x hx => ?_, fun t x j hx => ?_⟩, ⟨fun i => lower_spends ?_,
      fun x t _ ht => lower_spends ?_, fun a t _ => Law.calls_iff.2 (lower_spends (Law.calls_iff.1 (Shared.Gauss.Core.calls_map _ (hK.last a _))))⟩,
    fun _ _ => trivial⟩
  · rcases x with y | _ | _ | _ | _ | _ | _ <;> try cases hx
    simp only [Engine.Shared.under, answer_base, Moulin.Engine.answer]
    rw [if_pos (hK.outer y hx)]
    show lower (_ <$> Prog.bind (K.answer y s.2.2) _) = _
    rw [(h y _ hx).1]
    generalize g y = p
    induction p with
    | ret b => rfl
    | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z f ih => exact congrArg (Prog.ask (Sum.inr z)) (funext ih)
  · rcases x with y | _ | _ | _ | _ | _ | _ <;> try cases hx
    exact Pass.weigh_bind (m' := 0) (weigh_lower (h y (lazyT K.ν K.init fun _ => none).support_nonempty.some.1.2 hx).2) fun _ => trivial
  · refine Law.spends_bind.2 (Law.spends_of_calls (draws_calls _) (Nat.zero_le _) fun b j l => ?_)
    refine Law.spends_bind.2 (Made.spends_up hK.init (by omega) fun y m hy _ => ?_)
    exact Law.spends_bind.2 ((serve_post (hp b) _).imp fun _ _ h =>
      ⟨h.1, by rw [h.2]; exact (congrArg (_ * ·) hy).trans_le (Nat.zero_le _)⟩)
  · have a := cnt_on (n := 1) (fun _ _ => rfl) (hK.box _ _ fun _ _ => le_rfl) ρ (ν.str t.1.1) ht x (fun _ _ => le_rfl) t.2.1
    exact Law.spends_map.2 ((spends_and (Law.calls_iff.1 (mul_one w ▸ serve_calls hK.calls a _))
      (yields_serve φ (fun _ => True) (fun x s _ => hK.adds x s) a trivial)).imp fun _ _ h =>
        ⟨ht, (Nat.mul_le_mul_left j h.2.2).trans_eq (Nat.mul_succ ..)⟩)
theorem owed_byPlant (ρ : Rules E) (n) :
    Owed (forTrapdoor ν ρ K n) (Move.isOra o) (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) w j :=
  owed ν hK _ _ _ _ fun _ => after_planting ν fun _ => gate_text (fun _ _ => le_rfl) _
theorem owed_solving {ι : Type} (ρ : Rules E) (i back) (pre : ι → M (Crs ν.N × Code E)) :
    Owed (solving ν ρ K i back pre) (Move.isOra o) (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) w j :=
  owed ν hK _ _ _ _ fun _ => after_planting ν fun _ => gate_mixed (hK.box _ _ fun _ _ => le_rfl) (fun _ _ => le_rfl) _ _ _ _ _ _
end

end

variable {G : Box.Setup} {α ι Y : Type} {j : ℕ}
structure Fair (K : Taking (ProtocolLayer.face G) α) (j : ℕ) (φ : K.σ → ℕ) : Prop where
  scaled : Scaled K (Join.Ask.isOra ·.1) 1024 j φ
  plain : ∃ g : (y : Join.Ask G) → Prog K.Z K.V (CheckLayer.Reply y), ∀ y s, Join.Ask.isOra y.1 →
    K.answer y s = (·, s) <$> g y.1 ∧ Law.Plain (fun _ => true) (g y.1) 1
  start : Law.Spends (fun _ => true) K.init 0 fun y _ => φ y.2 = 0
  cells : ∀ z, Nonempty (K.V z ↪ Solvers.Room G)
theorem Fair.hub {K : Taking (ProtocolLayer.face G) α} {φ} (h : Fair K j φ) (ring : Y → ι → _) (k) :
    Scaled (Relaxed.coordinated (pulled K ring k)) (Sum.elim (Join.Ask.isOra ·.1) fun _ => false) 1024 j (φ ·.1.2) where
  toOpen := Solvers.open_hub
  plain := let ⟨g, e⟩ := h.plain
    ⟨fun | .inl y => g y.1 | .inr _ => pure none, by
      rintro (y | _) s hy
      swap; · cases hy
      refine ⟨?_, (e (y.1, none) s.1.2 hy).2⟩
      show _ <$> _ <$> K.answer (y.1, _) s.1.2 = _
      rw [(e (y.1, _) s.1.2 hy).1, Functor.map_map, Functor.map_map]; rfl⟩
  init := Law.spends_map.2 (Law.spends_bind.2 (Law.spends_of_calls (draws_calls _) (Nat.zero_le _) fun _ _ _ =>
    Law.spends_bind.2 (Made.spends_up h.start (Nat.zero_le _) fun _ _ e _ => e)))
  calls
    | .base (.inl x), z => Shared.Gauss.Core.calls_map _ (Shared.Gauss.Core.calls_map _ (h.scaled.calls (.base (x.1, _)) z.1.2))
    | .base (.inr (some _)), _ | .base (.inr none), _ => trivial
    | .draw .., _ => fun _ _ => trivial
    | .enter v e, z => Shared.Gauss.Core.calls_map _ (Shared.Gauss.Core.calls_map _ (h.scaled.calls (.enter (v.1, _) e) z.1.2))
  adds
    | .base (.inl x), z => yields_map.2 (yields_map.2 (h.scaled.adds (.base (x.1, _)) z.1.2))
    | .base (.inr (some _)), _ | .base (.inr none), _ => ⟨trivial, Nat.le_succ _⟩
    | .draw .., _ => fun _ _ => ⟨trivial, le_rfl⟩
    | .enter v e, z => yields_map.2 (yields_map.2 (h.scaled.adds (.enter (v.1, _) e) z.1.2))
  last a z := h.scaled.last a _
theorem fair_bound {last : α → State G → X Bool} (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s)) (pads) :
    Fair (ProtocolLayer.bound pads last) 1 (tally ·.2.2.2.w.1) :=
  have S := Solvers.small_bound hl pads
  ⟨⟨S.toOpen, S.plain, S.init, S.calls, S.adds, fun a s => (one_mul (tally _)).symm ▸ S.last a s⟩, ⟨Solvers.plainly, by
    rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
    cases x <;> try cases h
    cases i <;> exact ⟨rfl, rfl, Nat.one_pos, fun _ => trivial⟩⟩, rfl, fun z => ⟨Solvers.inOra z⟩⟩
end MoulinUnaided.Whole.Parts.Sizes.Scale
