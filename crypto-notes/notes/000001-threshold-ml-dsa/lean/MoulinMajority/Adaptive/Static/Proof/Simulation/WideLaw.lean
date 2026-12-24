-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.WideLaw`.
import Moulin.Proof.Majority.Draws.Law
import MoulinMajority.Adaptive.Static.Proof.Simulation.Settle
open Moulin.Sampler
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_sample)
open MoulinMajority.Check (factor wides_near mean_near factor_pow)
open scoped ENNReal
variable {G : Setup} (g : Oracles)

def builtWide : PMF (Fin 1301 → ℤ) := each 1301 fun _ => Moulin.Sampler.wide (13, 0)
def idealWide : PMF (Fin 1301 → ℤ) := each 1301 fun _ => gauss sW
theorem built_le (F : (Fin 1301 → ℤ) → ℝ≥0∞) : avg builtWide F ≤ factor * avg idealWide F := by
  have e : Moulin.Engine.Dist.pmf false (.wide 13 0) = Moulin.Sampler.wide (13, 0) := Moulin.Engine.End.pmf_wide 13 0
  have e' : Moulin.Engine.Dist.pmf true (.wide 13 0) = gauss sW := rfl
  rw [builtWide, idealWide, ← e, ← e']
  exact mean_near wides_near F
theorem factor_eq : factor ^ G.maxKeys = .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) := factor_pow G.maxKeys
theorem fixed_drawWide : fixed g drawWideMask = builtWide.map wideVals := by
  rw [drawWideMask, fixed_map, fixed_sample]; rfl

variable (a b : Bool → X Vals)
theorem settle_wide (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : State.settle (plainHooks a) c p = State.settle (plainHooks b) c p := by
  induction p with
  | done _ => rfl
  | fail => rfl
  | send f k _ => rfl
  | ask x k ih => funext s; simp only [State.settle, ih]; rfl
theorem answer_wide (x : OnlineMove G) (s : State G) : State.answer (plainHooks a) x s = State.answer (plainHooks b) x s := by
  cases x with
  | ora z => rfl
  | look => rfl
  | next c r p => simp only [State.answer, settle_wide a b]
  | sign c ts m => simp only [State.answer, settle_wide a b]
def keyEntry (e : Entry G) (s : State G) (o : OutputShares) : PMF (Response G × State G) :=
  fixed g (State.settle realHooks s.runs.length ((fun _ => none) <$> keygenFinish e.transcript.task e.party (e.transcript.reply 1).sid e.runNo e.keyNo)
    { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, o), [], none, none⟩] })
theorem enter_make {e : Entry G} (h : e.transcript.task.cap.1 = 0) (s : State G) : fixed g (State.enter (plainHooks a) e s) =
    (fixed g (a (e.transcript.task.IsLeader e.party))).bind fun u => keyEntry g e s (e.out + Pi.single .wideMask u) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ =>
    simp only [State.enter, fixed_bind, fixed_map, PMF.bind_map, settle_wide a fun _ => drawWideMask]
    rfl
  | batch => cases h
  | reshare => cases h
theorem enter_other {e : Entry G} (h : e.transcript.task.cap.1 ≠ 0) (s : State G) :
    State.enter (plainHooks a) e s = State.enter (plainHooks b) e s := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => exact (h rfl).elim
  | batch => simp only [State.enter, settle_wide a b]
  | reshare => simp only [State.enter, settle_wide a b]
end MoulinMajority.Adaptive
