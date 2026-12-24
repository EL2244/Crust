import Sylvanite.Spec.Ind.Machine
import Sylvanite.Spec.Final.Client
/-!
The OPRF as simulators of clients see it: requests come from the key reference, the tag and the
input lengths, and outputs are values of a function.
-/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} (X : S.ClientSim)
  {M : Model Q R} {α : Type}

/-- Sessions are numbered by the calls of `start`. `D` names the deviations of the server. -/
inductive Core (D : Type)
  | load (l : Load)
  | start (ref : Option Bytes) (tag : Bytes) (lens : List ℕ)
  | finish (j : ℕ) (resp : Bytes)
  | value (ref tag : Bytes) (d : D) (input : Bytes)

abbrev Core.Ans (Leak : Type) {D : Type} : Core D → Type
  | .load _ => List Leak × Option Bytes
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Option (List D)
  | .value .. => Bytes

/-- The validated keys, oldest first; the sessions; the errors. -/
structure Blinded (CK St : Type) where
  keys : List (Bytes × CK) := []
  sessions : List (Option St) := []
  rejected : ℕ := 0

/-- Every reference stands for the first key validated under it. If `exact`, no deviation is
reported; otherwise the server can mark outputs, and clients that show them are not simulated. The two refusals are those of `Scheme.clients`. -/
def core (exact : Bool) (lim : ℕ∞) :
    ∀ q : Core X.Dev, Blinded S.CK X.St → Comp Q R (q.Ans Leak × Blinded S.CK X.St)
  | .load (.full pk ref), s => (fun o => (([o.1], o.2.map S.cref),
      { s with keys := s.keys ++ o.2.toList.map fun k => (S.cref k, k) })) <$> S.validate pk ref
  | .load (.short sh ref), s => if ref ∉ s.keys.map Prod.fst then pure (([], none), s) else
      (fun o => (([o.1], (o.2.map S.cref).filter (· = ref)), s)) <$> S.stored sh ref
  | .start ref t lens, s => match ref.bind (s.keys.lookup ·) with
    | some ck => (fun o => (([o.1], o.2.map Prod.fst),
        { s with sessions := s.sessions ++ [o.2.map Prod.snd] })) <$> X.start ck t lens
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
  | .finish j resp, s => match s.sessions[j]? with
    | some (some st) => if lim ≤ s.rejected then pure (([], none), s) else
      (fun o => (([o.1.1], o.1.2.map (List.map fun d => if exact then X.one else d)), { s with
        sessions := s.sessions.set j (some o.2)
        rejected := s.rejected + if o.1.2.isSome then 0 else 1 })) <$> X.finish st resp
    | _ => pure (([], none), s)
  | .value ref t d x, s => match s.keys.lookup ref with
    | some ck => (fun y => (y.getD [], s)) <$> X.fn ck d t x
    | none => pure ([], s)

noncomputable def withCore (exact : Bool) (lim : ℕ∞) (A : M.Adv (Core X.Dev) (Core.Ans Leak) α) : PMF α :=
  M.run (Prod.fst <$> serve (core X exact lim) A {})

end Sylvanite.Ind
