import MoulinUnaided.Statement.EngineApart
import MoulinUnaided.Witness.EnginePlayed
/-! # A cut stops a session of the engine

A watcher stands between the network and the engine. It follows one party `i` in one session `s`, and it notes whether a run of `i` on this
task and these nonces *went on*: it answered a second reply, or the session passed its last echo at this run. With no cut, a relayed key
generation goes on with a positive chance. If `i` is cut from one honest peer before its run, no network makes it go on, but for guesses. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open EngineWire.Witness (takes)
open EngineWire.Played (session nonces)
export Moulin.Engine (Party Task Setup Face Rules Crs)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (i : Party G) (s : Name G)

/-- The party and task of each run, its nonces, the runs that answered a reply, and whether `i` went on in `s`. -/
structure Noted (G : Setup) where
  (runs : List (Party G × Task G)) (nonces : ℕ → Option (Party G → ℕ ⊕ ℕ)) (moved : ℕ → Prop) (went : Prop)
def Noted.init : Noted G := ⟨[], fun _ => none, fun _ => False, False⟩
/-- Run `c` is one of `i` in `s`. -/
def Noted.Is (w : Noted G) (c : ℕ) : Prop := w.runs[c]? = some (i, s.1) ∧ w.nonces c = some s.2
/-- What the watcher notes of a move and its reply. -/
def Noted.note (w : Noted G) : (x : Move F Γ ⊕ Small Γ) → Asking F Γ x → Noted G
  | .inl (.start j t), r => if r then { w with runs := w.runs ++ [(j, t)] } else w
  | .inl (.begin c ns), r => if r.isSome then { w with nonces := update w.nonces c ns } else w
  | .inl (.reply c ..), r => if r.isSome then { w with moved := fun k => w.moved k ∨ k = c, went := w.went ∨ w.Is i s c ∧ w.moved c } else w
  | .inl (.pass c ..), r => if r.isSome then { w with went := w.went ∨ w.Is i s c } else w
  | _, _ => w
def watch (x : Move F Γ ⊕ Small Γ) (w : Noted G) : Moves F Γ (Asking F Γ x × Noted G) := .ask x fun r => .ret (r, w.note i s x r)
/-- Cuts the sides `p`, runs the network `A` under the watcher, and says whether `i` went on in `s`. -/
def cutting (p : Cut G) (A : Asker F Γ α) : Cutter F Γ Bool := fun x =>
  .ask (.inr p) fun _ => ((decide ·.2.went) <$> (A x).serve (watch i s) .init).via fun y => .ask (.inl y) .ret

/-- **With no cut, a relayed key generation goes on at its first honest party** with a positive chance, with any corrupt set below the threshold. The goal is
that of the control, which a second answered reply already meets. -/
def Passes : Prop := ∀ (Z : Joined.Members) C R n ρ (Γ : Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits), Z.Ok C → 0 < R → Z.n ≤ n →
  let t : Task (Z.setup C R) := ⟨.make ρ⟩; t.Ok → L.first = ρ → 0 < L.tries → ∀ i ∈ (honest t.old).head?,
  0 < chance Φ (Joined.rules n) L ((takes _).after Joined.layout)
    (cutting i (t, nonces t 0) ⊥ fun x => session Φ t 0 x.2 (Joined.rules n) 21 fun _ => ())
/-- **Control.** If `i` is cut from an honest peer `j` of the session, it goes on only by a guess, in any session and under any network. -/
def Stops : Prop := ∀ (G : Setup) (α : Type) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits) (A : Asker (takes G).face Γ α) n q i j
  (s : Name G) (p : Cut G), G.Ok → ρ.Ok → EngineWire.Asks A n q → j ∈ (s.1.old ∪ s.1.new).erase i \ G.C → p i (keyOf s i j, min i j, max i j) →
  chance Φ ρ L ((takes G).after ρ.lay) (cutting i s p A) ≤ guesses Γ n q + 256 * n / Fintype.card Γ.Tag
end MoulinUnaided.EngineWire.Apart.Witness
