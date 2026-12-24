import MoulinUnaided.Carries.Statement.EngineApart
import MoulinUnaided.Carries.Witness.EnginePlayed
import MoulinUnaided.Witness.EngineCut
/-! # A cut stops a session of the engine

A watcher stands between the network and the engine. It follows one party `i` in one session `s`, and it notes whether a run of `i` on this
task and these nonces *went on*: it answered a second reply, or the session passed its last echo at this run. With no cut, a relayed key
generation goes on with a positive chance. If `i` is cut from one honest peer before its run, no network makes it go on, but for guesses.
Each definition repeats the one whose name lacks the last letter `C`. No claim says that a carry on these paths is other than 0. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open EngineWire.Witness (takes)
open EngineWire.Played (sessionC nonces)
export Moulin.Engine (Party Task Setup Face Rules Crs)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (i : Party G) (s : Name G)

/-- **With no cut, a relayed key generation goes on at its first honest party** with a positive chance, with any corrupt set below the threshold. The goal is
that of the control, which a second answered reply already meets. -/
def PassesC : Prop := ∀ (Z : Joined.Members) C R n ρ (Γ : Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits), Z.Ok C → 0 < R → Z.n ≤ n →
  let t : Task (Z.setup C R) := ⟨.make ρ⟩; t.Ok → L.first = ρ → 0 < L.tries → ∀ i ∈ (honest t.old).head?,
  0 < chanceC Φ (Joined.rules n) L ((takes _).after Joined.layout)
    (cutting i (t, nonces t 0) ⊥ fun x => sessionC Φ t 0 x.2 (Joined.rules n) 21 fun _ => ())
/-- **Control.** If `i` is cut from an honest peer `j` of the session, it goes on only by a guess, in any session and under any network. -/
def StopsC : Prop := ∀ (G : Setup) (α : Type) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits) (A : Asker (takes G).face Γ α) n q i j
  (s : Name G) (p : Cut G), G.Ok → ρ.Ok → EngineWire.Asks A n q → j ∈ (s.1.old ∪ s.1.new).erase i \ G.C → p i (keyOf s i j, min i j, max i j) →
  chanceC Φ ρ L ((takes G).after ρ.lay) (cutting i s p A) ≤ guesses Γ n q + 256 * n / Fintype.card Γ.Tag
end MoulinUnaided.EngineWire.Apart.Witness
