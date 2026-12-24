import Selection.Spec.Scheme
import Selection.Spec.Seeds.Games
/-! # The search for a counter -/
namespace Selection.Scheme
open Faest
open Faest.Prog hiding pure bind
variable (S : Scheme)

/-- Generate a key, presign, sign a message chosen from the public key and the public part, and verify. -/
def signs (μ : S.PK → S.Pub → Bits) : Prog S.All Bool := do
  let (pk, w) ← S.others S.gen
  let p ← S.others (S.pre pk w)
  S.check pk (μ pk p.1) (← S.fin p (μ pk p.1))

/-- The other functions have the law `law`. The row, the message, the last hash and the `g_j` may depend on them. Then `sel`
fails with probability at most `ε`, and a signature is made and verifies with probability at least `1 - ε`. -/
def RarelyFails (law : Prog Sig.empty S.Others) (ε : Rat) : Prop :=
  (∀ R : S.Others → S.Row, law.expect (fun f => S.probOthers f do pure (← S.sel (R f)).isNone) ≤ ε) ∧
  ∀ (F : S.Others → S.Functions) (μ : S.Others → S.PK → S.Pub → Bits), (∀ f q, F f (.other q) = f q) →
    1 - ε ≤ law.expect fun f => S.probWith (F f) (S.signs (μ f))

/-- No `ε < 1` serves if each choice of the functions has a row on which `sel` fails, or if the verifier refuses the messages. -/
def RarelyFailsMeans : Prop := ∀ (S : Scheme) law ε, S.RarelyFails law ε →
  (∀ R : S.Others → S.Row, Seeds.Always (fun f => S.probOthers f (do pure (← S.sel (R f)).isSome) = 0) law → 1 ≤ ε) ∧
  ∀ (F : S.Others → S.Functions) (μ : S.Others → S.PK → S.Pub → Bits), (∀ f q, F f (.other q) = f q) →
    Seeds.Always (fun f => ∀ pk pub σ, S.probWith (F f) (S.check pk (μ f pk pub) σ) = 0) law → 1 ≤ ε

end Selection.Scheme
