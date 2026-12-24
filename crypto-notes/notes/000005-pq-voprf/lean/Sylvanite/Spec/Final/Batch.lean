import Sylvanite.Spec.Final.Client
/-!
Unlinkability of single outputs. The adversary describes several worlds, and the clients run one of
them. Each session has, in each world, a key and inputs of the adversary's choice. An output is
shown for a place (session and position) named in each world, once the named sessions have accepted
and if the places hold the same input. This covers tokens moved between or inside batches, and a
token that is spent while sessions that no world names for it are open or were refused.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- For each world, the number of a key and the inputs. -/
abbrev Plan := ℕ → ℕ × List Bytes

/-- Sessions are numbered by the fair calls of `start`. -/
inductive Batch
  | load (l : Load)
  | start (ref tag : Bytes) (a : Plan)
  | finish (j : ℕ) (resp : Bytes)
  /-- For each world, a session and a position in it. -/
  | reveal (p : ℕ → ℕ × ℕ)

/-- `finish` shows the leakage and the verdict. -/
abbrev Batch.Ans (Leak : Type) : Batch → Type
  | .load _ => List Leak × Option Bytes
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Bool
  | .reveal _ => Option Bytes

def Batch.wLoad : Batch → ℕ | .load _ => 1 | _ => 0
def Batch.wStart : Batch → ℕ | .start .. => 1 | _ => 0
def Batch.wFinish : Batch → ℕ | .finish .. => 1 | _ => 0

/-- The references of the keys, each session's reference, tag and plan, and the outputs accepted. -/
structure Ledger where
  refs : Scheme.Refs := []
  sessions : List (Bytes × Bytes × Plan) := []
  outs : ℕ → Option (List Bytes) := fun _ => none

/-- In each of the `m` worlds the key has reference `ref`, and the input lengths agree. -/
def FairStart (m : ℕ) (s : Scheme.Refs) (ref : Bytes) (a : Plan) : Prop :=
  ∀ i < m, s.getD (a i).1 none = some ref ∧ SameLengths (a i).2 (a 0).2
instance (m s ref a) : Decidable (FairStart m s ref a) := Nat.decidableBallLT ..

/-- The reference, tag and input at place `p` in world `i`. -/
def Ledger.place (s : Ledger) (i : ℕ) (p : ℕ × ℕ) : Option (Bytes × Bytes × Bytes) :=
  s.sessions[p.1]?.bind fun x => (x.2.2 i).2[p.2]?.map (x.1, x.2.1, ·)

/-- The named sessions have accepted, and the places hold one reference, tag and input. -/
def FairReveal (m : ℕ) (s : Ledger) (p : ℕ → ℕ × ℕ) : Prop :=
  ∀ i < m, (s.outs (p i).1).isSome ∧ (s.place i (p i)).isSome ∧ s.place i (p i) = s.place 0 (p 0)
instance (m s p) : Decidable (FairReveal m s p) := Nat.decidableBallLT ..

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- The challenger that runs world number `b` of `m`. -/
def batch (m b : ℕ) : ∀ q : Batch, Ledger → Env M Leak (q.Ans Leak × Ledger)
  | .load l, s => (fun o => (o.1, { s with refs := o.2 })) <$> loadRef l s.refs
  | .start ref t a, s => if ¬ FairStart m s.refs ref a then pure (([], none), s) else
      (·, { s with sessions := s.sessions ++ [(ref, t, a)] }) <$>
        call (RG := Cli.Ans Leak) (.start (a b).1 t (a b).2)
  | .finish j r, s => (fun o => ((o.1, o.2.isSome), { s with
        outs := if o.2.isSome then Function.update s.outs j o.2 else s.outs })) <$>
      call (RG := Cli.Ans Leak) (.finish j r)
  | .reveal p, s =>
    pure (if FairReveal m s p then (s.outs (p b).1).bind (·[(p b).2]?) else none, s)

noncomputable def withBatch {α} (lim : ℕ∞) (m b : ℕ) (A : M.Adv Batch (Batch.Ans Leak) α) : PMF α :=
  S.withClients lim (Prod.fst <$> wrap (batch m b) A {})

/-- Telling two worlds apart. -/
noncomputable def batchAdv (lim : ℕ∞) (A : M.Adv Batch (Batch.Ans Leak) Bool) : ℝ≥0∞ :=
  adv (S.withBatch lim 2 0 A) (S.withBatch lim 2 1 A)

end Scheme
end Sylvanite.Final
