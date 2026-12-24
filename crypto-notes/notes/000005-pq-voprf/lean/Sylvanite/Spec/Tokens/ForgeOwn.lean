import Sylvanite.Spec.Tokens.Forge
import Sylvanite.Spec.Bridge
import Sylvanite.Spec.Code.HashInst
/-!
The origin's redemption contexts are hashed with the function that the OPRF uses too. So that the reductions do not
depend on that function, the adversary names here, with each call, the function that the origin hashes with.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok
open Final hiding Bytes
open Final.Model Impl

abbrev NQ := (Bytes → Block) × FQ
abbrev NQ.Ans (Leak : Type) (q : NQ) : Type := q.2.Ans Leak

section
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

noncomputable def namedServers (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (q : NQ) :
    Ledger → M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × Ledger) :=
  letI := Hasher.oracle q.1
  tokenServers S k home q.2

noncomputable def namedLedger (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (A : M.Adv NQ (NQ.Ans Leak) Unit) :
    PMF Ledger := S.real (Prod.snd <$> wrap (namedServers S k home) A {})

noncomputable def namedForger (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (A : M.Adv NQ (NQ.Ans Leak) Unit) :
    M.Adv Srv (Srv.Ans Leak) Scheme.Forgery := (·.2.forgery k.outputs) <$> wrap (namedServers S k home) A {}

noncomputable def namedCollider (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (A : M.Adv NQ (NQ.Ans Leak) Unit) :
    M.Adv Srv (Srv.Ans Leak) (Bytes × Bytes) := (·.2.collision) <$> wrap (namedServers S k home) A {}
end

/-- The string that the origin hashes for the context of `back` periods ago. -/
def contextIn (o : origin.Origin) (now : U64) (back : ℕ) : Bytes :=
  List.replicate 8 0 ++ bytesV o.secret.val ++
    2 :: be 8 (min ((now.val / o.period.val - back + 2) * o.period.val) (2 ^ 64 - 1))

variable {Leak : Type} {M : Model Bytes (Bridge.RB Bytes Block)}

def askHash (x : Bytes) : M.Adv NQ (NQ.Ans Leak) Block := alone (hon (Comp.ask (R := Bridge.RB Bytes Block) x))

/-- Before a redemption, asks the oracle for the two strings and names a function with these values. -/
def lookUp : ∀ q : FQ, Unit → M.Adv NQ (NQ.Ans Leak) (q.Ans Leak × Unit)
  | .redeem o field now faults other, u => do
    let a ← askHash (contextIn o now 0)
    let b ← askHash (contextIn o now 1)
    (·, u) <$> call (RG := NQ.Ans Leak) (fun x => if x = contextIn o now 0 then a else b, .redeem o field now faults other)
  | q, u => (·, u) <$> call (RG := NQ.Ans Leak) (fun _ => 0, q)

def naming (A : M.Adv FQ (FQ.Ans Leak) Unit) : M.Adv NQ (NQ.Ans Leak) Unit := Prod.fst <$> wrap lookUp A ()

end Sylvanite.Tok
