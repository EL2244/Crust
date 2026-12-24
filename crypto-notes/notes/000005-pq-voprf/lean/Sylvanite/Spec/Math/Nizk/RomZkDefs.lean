import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Math.Privacy.Close
/-!
The zero-knowledge simulator in the random-oracle model. It asks the oracle for `h₀`, draws the other
answers of a proof in advance (a tape, indexed by the tags of the calls), simulates the view for
these challenges, and records every call of the prover except the hashes of the unopened leaves.
The tape has an entry for every nonce; a program would draw only the entries that it reads.
-/
open ENNReal
namespace Sylvanite

namespace Comp
variable {Q : Type} {R : Q → Type} {α : Type}
/-- The result of a coin-free program on fixed answers, and its calls, newest first. -/
noncomputable def trace (H : ∀ q, R q) : Comp Q R α → α × Log Q R
  | pure a => (a, [])
  | query q k => (((k (H q)).trace H).1, ((k (H q)).trace H).2 ++ [⟨q, H q⟩])
  | sample p k => (k p.support_nonempty.some).trace H

end Comp

namespace Nizk
variable {St Wit Coins Msg Part Leaf X D : Type}

instance [Fintype D] [Fintype X] (q : Q St Msg Leaf D) : Fintype (Ans St Msg Leaf D X q) := by
  cases q <;> infer_instance
instance [Nonempty D] [Nonempty X] (q : Q St Msg Leaf D) : Nonempty (Ans St Msg Leaf D X q) := by
  cases q <;> infer_instance

/-- Entry `i` of a finite table. -/
def at' {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : ℕ) : α :=
  if h : i < n then f ⟨i, h⟩ else default

namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X)

/-- Tree digests by heap index, chain values `h₁, …`, round challenges, query streams. -/
abbrev Tape (D : Type) :=
  (Fin (2 * 2 ^ P.logN) → D) × (Fin (P.n + 1) → D) × (Fin P.n → X) × (Fin P.maxNonce → X)

variable [Inhabited D] [Inhabited X]

/-- The answers that a tape gives. -/
def ans (t : P.Tape D) : ∀ q : Q St Msg Leaf D, Ans St Msg Leaf D X q
  | .inl (.init _) => (default : D)
  | .inl (.leaf i _) => at' t.1 i
  | .inl (.node i _ _) => at' t.1 i
  | .inl (.root _ _) => at' t.2.1 0
  | .inl (.absorb i _ _) => at' t.2.1 (i + 1)
  | .inr (.chal i _) => at' t.2.2.1 i
  | .inr (.query _ s) => at' t.2.2.2 s

/-- The round challenges of a tape. -/
def tapeXs (t : P.Tape D) : List X := List.ofFn t.2.2.1

/-- The positions that a tape opens; empty if grinding or the position sampler fails. -/
noncomputable def tapePos (t : P.Tape D) : List ℕ :=
  match ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) default P.maxNonce 0).trace
      (P.ans t)).1 with
  | some (_, x) => (P.pos x).getD []
  | none => []

/-- Puts `x` in place of the challenge of round 1. -/
def setX (t : P.Tape D) (x : X) : P.Tape D :=
  (t.1, t.2.1, fun i => if i.val = 1 then x else t.2.2.1 i, t.2.2.2)

/-- The prover after the leaf hashes `ds`, sending the parts `parts S`. -/
def afterLeaves {m : Type → Type*} [Monad m] (O : Oracle m St Msg Leaf D X) (st : St) (w : Wit)
    (c : Coins) (h₀ : D) (ds : ℕ → D) (parts : List ℕ → List Part) :
    m (Option (Proof Msg Part D)) := do
  let t ← Merkle.build (fun i a b => O.hash (.node i a b)) P.logN ds
  let h₁ ← O.hash (.root h₀ (t 1))
  match ← P.rounds O st w c P.n h₁ [] [] with
  | none => pure none
  | some (h, ms, _) =>
    match ← P.findNonce O h P.maxNonce 0 with
    | none => pure none
    | some (nonce, x) =>
      match P.pos x with
      | none => pure none
      | some S => pure (some
          { rt := t 1, msgs := ms, nonce := nonce, parts := parts S
            sibs := Merkle.siblings P.logN t S })

/-- A prover without witness that sends the messages `ms`. -/
def script [Inhabited Msg] [Inhabited Leaf] (ms : List Msg) : Iop St Unit Unit Msg Part Leaf X :=
  { P with leaf := fun _ _ _ _ => default
           msg := fun _ _ _ xs => ms.getD (xs.length - 1) default }

/-- The log entry of leaf `i`. -/
def leafEntry (t : P.Tape D) (i : ℕ) (v : Leaf) : Σ q, Ans St Msg Leaf D X q :=
  ⟨.inl (.leaf (2 ^ P.logN + i) v), at' t.1 (2 ^ P.logN + i)⟩

/-- The proof and the new log entries for a tape and a view. -/
noncomputable def assemble [Inhabited Msg] [Inhabited Leaf] (st : St) (h₀ : D) (t : P.Tape D)
    (v : List Msg × List Leaf) :
    Option (Proof Msg Part D) × Log (Q St Msg Leaf D) (Ans St Msg Leaf D X) :=
  let o := ((P.script v.1).afterLeaves romOracle st () () h₀ (fun i => at' t.1 (2 ^ P.logN + i))
    fun _ => v.2.map P.part).trace (P.ans t)
  (o.1, o.2 ++ ((P.tapePos t).zip v.2).map fun iv => P.leafEntry t iv.1 iv.2)

end Iop

variable [Inhabited D] [Inhabited X] [Inhabited Msg] [Inhabited Leaf] [Fintype D] [Fintype X]
  [Fintype Coins] [Nonempty Coins] [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞}

/-- The proof and the entries that the simulator programs, given `h₀`. -/
noncomputable def Hvzk.program (hv : Hvzk P Rel leak l δ p p₀) (st : St) (x₁ : X) (z : Z) (h₀ : D) :
    PMF (Option (Proof Msg Part D) × Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) :=
  (U (P.Tape D)).bind fun t =>
    (hv.sim st z (P.tapeXs (P.setX t x₁)) (P.tapePos (P.setX t x₁))).map
      (P.assemble st h₀ (P.setX t x₁))

/-- The simulator: from the statement, the raw challenge `x₁` of round 1, the leak `z` and the
oracle's table, a proof (or a restart) and the new table. -/
noncomputable def Hvzk.simulate (hv : Hvzk P Rel leak l δ p p₀) (st : St) (x₁ : X) (z : Z)
    (L₀ : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) :
    PMF (Option (Proof Msg Part D) × Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) :=
  (ro (unif (Ans St Msg Leaf D X)) (.inl (.init st)) L₀).bind fun o =>
    (hv.program st x₁ z o.1).map fun r => (r.1, r.2 ++ o.2)

end Nizk
end Sylvanite
