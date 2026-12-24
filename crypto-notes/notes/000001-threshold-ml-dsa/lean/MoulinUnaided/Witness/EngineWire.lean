import MoulinUnaided.Witness.EngineWireRun
import MoulinUnaided.Witness.Joined
/-! # The premises on real messages can be met -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Moulin.Engine Classical Function Finset
open MoulinUnaided.Engine (Rest)

/-- **The premises can be met**, with a corrupt party, tags of 256 bits and pads under exclusive or. -/
def Meets : Prop := ∃ (G : Setup) (K : Rest G Bool) (ρ : Rules G) (Γ : Suite G) (j : Fin G.n), G.Ok ∧ G.C.Nonempty ∧ ρ.Ok ∧ Blind K ∧
  Bounded (opener (F := K.face) (Γ := Γ) j 0) 1 0 ∧ Fintype.card Γ.Tag = 2 ^ 256 ∧ (⟨.make 0⟩ : Moulin.Engine.Task G).Ok ∧ j ∈ G.on 0 \ G.C ∧
  ∃ e : Γ.W ≃+ (Fin 512 → ZMod 2), ∀ x, e (Γ.enc x) = digits x
theorem meets : Meets := by
  let K : Rest (Joined.Witness.two.setup {1} 1) Bool := ⟨Unit, Empty, Empty, Unit, Unit, Unit, fun _ => Unit, fun _ => Unit,
    fun _ => pure (), pure ((), ()), fun x => x.elim, fun _ _ => True, fun _ _ _ => pure ((), ()), fun a _ => pure a⟩
  refine ⟨_, K, Joined.rules 1, ⟨Fin 32 → Fin 256, Fin 32 → Fin 256, Fin 512 → ZMod 2, .ofBijective _ digits_bijective, 0,
    fun _ _ => default⟩, ⟨0, by decide⟩, Joined.setup_ok Joined.Witness.fits, ⟨⟨1, by decide⟩, by decide⟩, Joined.rules_ok 1,
    fun _ _ _ _ => rfl, ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl⟩, ?_, ⟨fun ρ h => ?_, trivial⟩, by decide, .refl _, fun _ => rfl⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 from rfl, ← pow_mul]
  · cases h; decide
end MoulinUnaided.EngineWire.Witness
