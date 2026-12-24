import Sylvanite.Spec.Math.Quantum.PrfDefs
import Sylvanite.Proof.Math.Quantum.VeilDefs
import Sylvanite.Proof.Math.Quantum.OpenDefs
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Spec.Reductions
/-!
The games R1', R2 of the proof of pseudorandomness in the QROM, for several fixed keys
and an adversary that hands over its witnesses.
-/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable (S : Suite) (u : ℕ) {QR : Type} (RR : QR → Type)

variable {S u RR}
variable (K : Keys S u) (G : Syms S u) (Z : Outs S u)

/-- The check input of a session. -/
def hcTrue (x : Sess S u) : Q S QR :=
  hcIn K x (S.P.fold fun j => symOf (fun a => G x.i (x.h, a)) (x.μ (S.P.chk j)) (x.γ (S.P.chk j)))

open Classical in
/-- The hash function with the outputs `Z` at the inputs of H2 that `sh` selects. -/
noncomputable def patched (sh : Grp S u → S.H.RT → S.H.R1 → S.P.F → Prop) (H : ∀ q, R S RR q) :
    ∀ q, R S RR q
  | .inl (.h2 kid t x v) => match K.idx kid with
    | some i => if sh (i, t) (H (.inl (.ht kid t))) (H (.inl (.h1 kid t x))) v then Z (i, t, x)
      else H (.inl (.h2 kid t x v))
    | none => H (.inl (.h2 kid t x v))
  | q => H q

/-- The hash function and the veiled values. -/
abbrev Tab (S : Suite) (u : ℕ) (RR : QR → Type) := (∀ q, R S RR q) × List (Sess S u × S.H.Dig)

/-- The server's world. In R1' (`veil = false`) all hash values come from the one function. -/
noncomputable def world (veil : Bool) : ∀ q : IQ S u, Tab S u RR → PMF (IR S u q × Tab S u RR)
  | .ht g, T => PMF.pure (T.1 (.inl (.ht (K.kid g.1) g.2)), T)
  | .sym i q, T => PMF.pure (G i q, T)
  | .reveal .., T => PMF.pure ((), T)
  | .out p, T => PMF.pure (Z p, T)
  | .hc _ x c, T => PMF.pure (T.1 (hcIn K x c), T)
  | .hide _ x, T => if veil then (PMF.uniformOfFintype S.H.Dig).map fun d => (d, T.1, (x, d) :: T.2)
      else PMF.pure (T.1 (hcTrue K G x), T)
  | .unveil x c, T => PMF.pure ((), match T.2.lookup x with
      | some d => (open Classical in Function.update T.1 (hcIn K x c) d, T.2.filter (·.1 ≠ x))
      | none => T)

/-- The function that the adversary queries. -/
noncomputable def seenBy (veil : Bool) (s : St S u × Tab S u RR) : ∀ q, R S RR q :=
  patched K Z (if veil then Shown G s.1 else fun g => Correct G g.1) s.2.1

noncomputable def calls (veil : Bool) : ∀ q : Q S QR ⊕ PQ S u, St S u × Tab S u RR →
    PMF (SumR (R S RR) (PR S u) q × (St S u × Tab S u RR))
  | .inl q, s => PMF.pure (seenBy K G Z veil s q, s)
  | .inr q, s => ((server K q s.1).run (world K G Z veil) s.2).map fun o => (o.1.1, o.1.2, o.2)

/-- R1' and R2 on the function `H`. -/
noncomputable def gameAt (veil : Bool) {M : Reg (Q S QR)} {α : Type} (B : Adv S u RR M α)
    (H : ∀ q, R S RR q) : PMF α :=
  (B.run (stepAt (seenBy K G Z veil) (calls K G Z veil)) (M.init, {}, H, [])).map Prod.fst

end Sylvanite.Suite.QPrf
