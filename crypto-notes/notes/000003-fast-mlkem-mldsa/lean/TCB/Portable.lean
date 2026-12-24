import TCB.Claim
import TCB.Link
/-! # The form of the claims on the portable target, whose files are linked into one C program -/
namespace PQ.Port
open NistP.Edge
open Spec.Keccak (real)

def compares (f : String) (μ : Meaning) : Prop := f = "memcmp" ∧ ∃ n, μ = memcmp n

/-- Every function of `api` satisfies its contract and leaks no more than it allows, whenever `memcmp` does. -/
def Linked (P : Program) (api : String → Meaning → Prop) : Prop :=
  ∀ X Λ, (∀ f μ, compares f μ → Obeys X f μ ∧ Shows Λ f μ) → ∀ f μ, api f μ → ∀ g, Like μ.sig g → Steady P X Λ f { μ with sig := g }

def keccak : List String := ["fastpq_keccak_one136_portable", "fastpq_keccak_one168_portable"]
def withoutKeccak (P : Program) : Program := { P with funcs := P.funcs.filter (·.1 ∉ keccak) }

/-- `Linked` holds for the round function of FIPS 202, for which the two Keccak functions satisfy contracts `R`. With these functions external, the
statement of `Build.Proved` holds for any round function. -/
def Proved (P : Program) (api : Perm → String → Meaning → Prop) : Prop :=
  Linked P (api real) ∧ ∃ R : Routines, R.plain = compares ∧
    (∀ f μ n l, R.hashing f μ n l → f ∈ keccak ∧ (∀ i, ¬μ.fails i) ∧ ∀ X Λ, Steady P X Λ f (@Meaning.hashing real μ n l)) ∧
    (∀ π, Consistent (R.at π)) ∧ Blind (withoutKeccak P) R.at api

end PQ.Port
