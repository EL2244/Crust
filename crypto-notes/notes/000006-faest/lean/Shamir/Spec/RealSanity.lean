import Shamir.Spec.Composition
import Rep3.Spec.RealSanity
/-!
# Evidence that the game of RealGame.lean is not vacuous

With a dealt key and an MPC protocol that leaks its inputs, an efficient adversary wins as often as the key's owner finds a counter.
The proofs are in Shamir/EndToEnd/Sanity.lean.
-/
namespace Faest.Shamir.E2E.Sanity
open Rep3 (withHash)
open Rep3.E2E (slice)
open Prog hiding pure bind
open List (finRange)

/-- After the set-up, each member announces its input. -/
def leaky {n : Nat} : Protocol n := fun _ _ input _ => .done ⟨input 0, fun _ => []⟩

/-- Every channel, once. -/
def sweep (n : Nat) : List (Fin n × Fin n) := (finRange n).flatMap fun i => ((finRange n).filter (· ≠ i)).map (i, ·)

variable (D : Scenario)

/-- One session, with all members as signers. -/
def everyone : Batch D.G := ⟨finRange _, Vector.ofFn fun p => (finRange _).getD p D.someone, 1, false, false, false⟩

/-- Start the session, interpolate the key from t inputs, and sign the empty message. -/
def thief : Adversary D.G := fun dealt => do
  let job := Job.presign (everyone D) []
  let _ ← mapList (β := Option (View D.G.n Bits)) (fun i => ask (S := Api D.G) (.join job i [])) (finRange _)
  let _ ← mapList (β := View D.G.n Bits) (fun c : Fin _ × Fin _ => ask (S := Api D.G) (.deliver job c.1 c.2)) (sweep _ ++ sweep _)
  let v : View D.G.n Bits ← ask (S := Api D.G) (.send job D.someone D.someone [])
  let first := (everyone D).first.toList
  let k : D.C.K := Checks.total first fun i =>
    D.G.weight first i * ⟨slice ((outputs v i).getD []) (D.C.P.lam * (everyone D).blockAt i) _⟩
  pure ([], ((withHash D.H (D.C.sign' k.val (dealt.elim ⟨0, 0⟩ (·.1)) [] 0)).map Signature.toBits).toList)

def LeakyProtocolLoses : Prop := ∀ D : Scenario, D.Standard → D.C.TablesOK → D.corrupt = [] → D.dealt = true → 1 ≤ D.qp →
  (∀ job pk, D.protocol job pk = leaky) → (thief D).Bounded 0 0 ∧ ∀ strong,
  D.advantage strong (thief D) = (D.C.keyGen.bind fun key => .pure (withHash D.H (D.C.sign' key.1 key.2 [] 0)).isSome).prob

/-- t of 2t - 1 members with t - 1 corruptions, such as 3-of-5 and 11-of-21, are Standard. -/
def StandardExists : Prop := ∀ (D : Scenario) (L : Menu D.G) s T sk t f, s.params.lam = 128 → 1 ≤ t → t ≤ 2 ^ 127 →
  D.G = ⟨faest s T sk, 2 * t - 1, t, f, false⟩ → D.corrupt.length = t - 1 → L.scheme.d = t - 1 → (D.running L).Standard

end Faest.Shamir.E2E.Sanity
