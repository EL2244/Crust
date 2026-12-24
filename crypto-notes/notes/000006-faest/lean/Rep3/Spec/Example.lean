import Rep3.Spec.EndToEnd
import Rep3.Spec.Streams
import Potluck.Spec.Levels
/-!
# The example after `thm:e2e`

The four advantages in `Scenario.bound` get numerical values. That of the single signer, at 28, is the bound of `PreLinear`. It is a
hypothesis here, because the hash is a fixed function and `PreLinear` is about a random oracle. The others are those of
`app:mpc-e2e`; `IdealStreams` proves the one for counter mode for an ideal cipher. The proofs are in `Rep3/EndToEnd/Example.lean`.
-/
namespace Faest.Rep3.E2E

/-- The values for `2^80` hash and cipher calls, `2^64` requests and up to `2^32` signatures and presignatures. A session
has at most three seeds and three pair keys of its own. The value for counter mode is for at most `2^54` blocks in all. That for
collisions counts calls of the Keccak permutation, with one half for the digest and one for the inner state of SHAKE128. -/
def Scenario.Assumed (D : Scenario) (M : Simulation D.C) (strong : Bool) (A : Adversary D.C) (c : Rat := 28) : Prop :=
  let F := D.forger M A
  let B := Static.reduction D.setup F
  let D' := D.distinguisher M strong A
  let T (n : Nat) : Rat := D.C.total (2 ^ 64) (2 ^ 80) n
  let keys : Rat := 6 * 2 ^ 32
  (D'.AtMost (fun _ => true) (2 ^ 32 + 1) → D'.Spends blocks (2 ^ 54) → advCtr D.counter (1 / 2 ^ 11) D' ≤ (2.01 * T (2 ^ 32) + 1) / 2 ^ 128) ∧
  (∀ qs qp, (∀ pk, (B pk).AtMost Ctx.PreQ.isSign qs ∧ (B pk).AtMost Ctx.PreQ.isPre qp) →
    probWith D.H (D.C.preGame strong B) ≤ c * T (qs + qp) / 2 ^ 128) ∧
  probWith D.H (D.C.collisionGame (Static.collisionFinder D.setup F)) ≤ T (2 ^ 32) ^ 2 / 2 ^ 256 ∧
  Static.advPrf (G := trio D.C) D.H D.prf (Static.experiment D.setup strong F) ≤ (T (2 ^ 32) + keys) * keys / 2 ^ 256

/-- Key generation, and each session of a batch, read at most `n` blocks of a stream. -/
def Simulation.ReadsAtMost {C : Ctx} (M : Simulation C) (n : Nat) : Prop :=
  M.length .keyGen ≤ 128 * n ∧ ∀ b nonce, M.length (.presign b nonce) ≤ 128 * n * b.size

/-- For EM-128s and EM-128f, with listings that read at most `2^54` blocks in all, such as `2^21` for each of `2^32` sessions.
`30.03 / 2^48` is `2^-43.09`. The value 35 is for an adversary that divides its calls between hashes and cipher as it runs. It
is argued in `app:generic` (`PreLinear` gives 38), and `37.03 / 2^48` is below `2^-42.78`. -/
def Example : Prop := ForAllDeployments fun D M => ∀ (A : Adversary D.C) qs, A.Bounded (2 ^ 64) qs → ∀ strong,
  D.C.P.em = true → qs + D.qp ≤ 2 ^ 32 → ∀ n, M.ReadsAtMost n → n * (D.qp + 1) ≤ 2 ^ 54 →
  (D.Assumed M strong A → D.advantage strong A ≤ 30.03 / 2 ^ 48) ∧ (D.Assumed M strong A 35 → D.advantage strong A ≤ 37.03 / 2 ^ 48)

/-- `Assumed` holds for every adversary that runs instances and calls the owner as it likes, but sends no request and outputs no signature. -/
def ExampleHypotheses : Prop := ForAllDeployments fun D M => ∀ (run : Dealt D.C → Prog (Api D.C) Unit) qs,
  let A : Adversary D.C := fun start => (run start).bind fun _ => .pure ([], [])
  A.Bounded 0 qs → ∀ strong, D.Assumed M strong A

/-- There is such a deployment, and in it an adversary that finds the key by exhaustive search always wins. It meets all hypotheses but
the value for the single signer, which `2^48` in the place of 28 makes empty. -/
def ExampleNeedsAssumed : Prop := ∃ (D : Scenario) (L : Menu D.C), D.Standard ∧ D.ValidMenu L ∧ D.C.P.em = true ∧ D.qp = 2 ^ 32 ∧
  (D.simulation L).ReadsAtMost (2 ^ 21) ∧ InjectiveBelow (2 ^ 64) D.counter ∧
  ∃ A : Adversary D.C, A.Bounded 0 0 ∧ ∀ strong,
    (D.running L).Assumed (D.simulation L) strong A (2 ^ 48) ∧ (D.running L).advantage strong A = 1

end Faest.Rep3.E2E
