import MoulinUnaided.Carries.Witness.EngineCut
import MoulinUnaided.Proof.Active.CutGuard
/-! # Behind the guard, a cut party never goes on -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open EngineWire.Witness (takes)
open WireKeys (leaves_serve leaves_via)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) {i j : Party G} {s : Name G}

variable {Φ}
variable (hj : j ∈ (s.1.old ∪ s.1.new).erase i \ G.C)
include hj
omit hj
theorem stopsC (hE : CompilesC) : StopsC := fun G α ρ Γ Φ L A n q i j s p hG hρ hA hj hp => by
  have calls {o : Move (takes G).face Γ ⊕ Small Γ → Bool} {m} (h : ∀ x, (A x).Calls o m) (x) :
      (cutting i s p A x).Calls (Sum.elim o fun _ => false) m :=
    ⟨Nat.zero_le _, fun _ => (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (Prog.Calls.map
      ((Prog.Calls.serve (k := 1) (fun _ _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h x) _).mono (one_mul _).le))).mono (one_mul _).le⟩
  have := hE G Bool (takes G) ρ Γ Φ L (cutting i s p A) n q hG hρ (fun _ _ _ _ => rfl)
    ⟨fun x => (calls hA.messages x).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
      fun x => (calls hA.hashes x).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id, hA.tosses⟩
  dsimp only at this
  rwa [game_zero (P := (· = false)) _ (compiled_leaves L fun x => Kept.guarded ?_) (fun a t e => by subst e; rfl), zero_add] at this
  refine Kept.bind (P := fun _ => Follows i j s .init) (p := .ask (.inr p) .ret) (fun _ _ => ⟨rfl, rfl, fun _ => id, id, .inr hp⟩) fun _ g f => ?_
  rw [via_map, via_serve]
  exact Kept.map fun b T => (Kept.serve (I := Follows i j s) (fun x w g f => (kept_move hj f x).bind fun _ _ m _ _ => by exact m) _ f b T).mono
    fun r m => decide_eq_false m.still
end MoulinUnaided.EngineWire.Apart.Witness
