import Graupel.Adaptive.Keys.Statement.Layers
import Graupel.Adaptive.Quantum.Statement.Imitate
import Graupel.Adaptive.Quantum.Statement.Sums
/-! # After influenced keys, for calls in superposition: two layers in three stages

These are the layers imitate and toSign of Adaptive.Keys.Statement.Layers, with the answers of the two files beside this
one, which keep the state at each oracle call. -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Falls.Wide (Setting Memory Store)
open Graupel.Tamper (any)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A pad or a gate value of a pair with a picked key is read from the table of the PRF at this key. -/
def route (K : Picked) : (y : Sums.Call ⊕ Gate.Edge ⊕ Wide.Cell) →
    Wide.Steady.Lower (Two Sums.Call.Reply (Two (fun _ => Key) Wide.Cell.Ans) y)
  | .inl x => call (Sum.inl x)
  | .inr (.inl e) => (K e.1).elim (Wide.Steady.spare e) fun key => right (Wide.cell (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2)))
  | .inr (.inr z) => right (After.route K (.inr z))
/-- The answers before the change. Oracle calls are answered, and a corruption gives the share and ends at once. -/
def early (P : Setting E) : (x : Wide.Call E) → Memory E × Store E → Wide.Steady.Lower (x.Reply × Memory E × Store E)
  | .ora z, s => (·, s) <$> (Wide.Steady.reading P s.1 s.2).oracle P s.1 z
  | x, s => right (beforeChange P (Wide.imitating P) x s)
/-- **From single attempts to sums.** At the change the layer notes the handle and the picked keys, counts these keys as
shown, and adds the named vectors to the shares that it has seen. -/
def imitate : Layer (Wide.Public engine) (Staged (Wide.Call.Reply (E := E)) Change S.Choice) Wide.Output (Wide.Public engine)
    (Staged Sums.Call.Reply Change S.Choice) Wide.Output :=
  through (σ := (Setting E × Picked) × Memory E × Store E × List (Digest × Party)) (τ := Table × Memory E × Store E)
    (Wide.Steady.imitate F T N).ν
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (Wide.Steady.answering s.1.1 x s.2).via (route s.1.2)) id none
    (fun i => right ((Wide.imitate F T N).first i)) (fun x s => (fun r => (r.1, s.1, r.2)) <$> early ⟨F, T, N, s.1⟩ x s.2)
    (fun b s => (fill b s.1, s.2)) id fun d s => let t := d.table s.1; let K := picked d s.2.1.book.marked
      ((⟨named F (handle F T N d t), T, N, t⟩, K), { s.2.1 with keys := K }, { s.2.2 with share := s.2.2.share + d.shares }, [])
variable (E)
/-- The state of the rules on sums and that of the code. -/
abbrev Summing := Sums.Tries (Option (Fin P4) × Vec 5 Fq) × Sums.Held
/-- The answers after the change, on the table t and for the named vectors v. -/
def summing (t : Table) (v : Party → RQ) : (x : Sums.Call) → Summing → Sums.Below (x.Reply × Summing)
  | .look z, s => (·, s) <$> if z.j ∈ s.1.fallen then some <$> (s.2.written z).elim (call (Sum.inr z)) pure else pure none
  | .fall i, s => (calling E v t).serve E t T (.fall i) s >>= fun r =>
      if r.1.isSome then (r.1, r.2.1, ·) <$> s.1.taken.foldlM (Sums.Steady.fetch i) r.2.2 else pure r
  | x, s => (calling E v t).serve E t T x s
/-- **From sums to one ideal signer.** At the change the layer keeps the named vectors, and it sends the moves of the
generator's seed and of Γ below. -/
def toSign : Layer (Wide.Public engine) (Staged Sums.Call.Reply Change S.Choice) Wide.Output (Wide.Public engine)
    (Staged (Signer.Reply caps engine) (GeneratorSeed × Near) S.Choice) Wide.Output :=
  through (σ := (Table × (Party → RQ)) × Summing) (τ := Table × Summing) Sums.Place.law
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> summing E T s.1.1 s.1.2 x s.2) id none (Sums.toSign E T).first
    (fun x s => if isEarly x then (Sums.toSign E T).host x s else pure (any x, s)) (fun b s => (fill b s.1, s.2))
    (·.shift) fun d s => ((d.table s.1, d.shares), s.2)
end Graupel.Adaptive.After.Steady
