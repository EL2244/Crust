import ExactSeeds.Joined.Statement.Issued
import ExactSeeds.Joined.Statement.Turns
/-! # Runs of the game with many keys, and of the whole game, within the cap on runs

These are the claims of `Statement.Played` on honest runs, for parties that refuse a run with more than 16 attempts or gates. After key
generation the coordinator is the written one of `Statement.Turns`: a batch of 32 attempts, and at most `t` runs in turn on `m` attempts and `g`
gates each, for all counts with `1 ≤ g ≤ m ≤ 16`, `1 ≤ t` and `t m ≤ 32`. Under each key, odd or not, the message counts as signed.
`Completes.Rates` has the rate in numbers, at `p = 0.132`.

**Limits.** A signature is shown for keys that are not odd (`Statement.Played` defines this), and no claim counts odd keys. In the whole game the
rate is that of a signature or an odd key, and a signature outright is shown only for one matrix and one answer of the hash. Since no name
may be odd there, whatever its `t`, each answer that fits gives a challenge with far fewer than 49 nonzero coefficients (computed, not
claimed), at which a party of the specification closes the run. The other limits in the headers of `Statement.Played`, `Statement.Part` and
`Statement.Turns` stand. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Suite
open Shares (Engine)
open Completes (rate)

section
variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
/-- The set-up of batches at each matrix is one at the cap 16, and each batch that an input names has 32 attempts. -/
def Suite.AtCap : Prop := ∀ A, (S.J A).AtCap A ∅ ∧ ∀ x, ∀ y ∈ (S.J A).order x, y.r.attempts.length = 32
/-- The moved suite meets the premises of `KeysUnforgeable` for the corrupt set `C`. -/
def Suite.Moved (expandA : Rho → Mat) (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) : Prop :=
  (S.under C U).Fits expandA C (q ^ 11) ∧ (∀ A, ((S.under C U).J A).Fits A C (q ^ 11)) ∧ (toward G U).Fits C (q ^ 11)
variable {S} in
/-- The program is a first phase with no call under a key, which names a key and points for the corrupt holders, and then the coordinator of
`Statement.Turns` under this key, on a session for `msg` that fits. It reads a call that no party takes as `spare`. Nothing ties
the named points to those that key generation gave. -/
def Suite.InTurn (B : S.Forger) (H : Bytes → Out) (C : Finset G.H) (msg : Bytes) (k m g t : ℕ) : Prop :=
  ∃ (first : S.Caller (S.Kid × (G.H → G.Wires))) (x : (a : S.Kid × (G.H → G.Wires)) → a.1.J.Session) (lead : G.H)
    (salt : (kid : S.Kid) → kid.J.E.H → kid.J.E.Dg) (spare : (kid : S.Kid) → (c : kid.J.Calls) → kid.J.Answers c),
    first.Calls (onKeys fun _ => true) 0 ∧ (∀ a, (x a).msg = msg ∧ (x a).key = a.2 ∧ (x a).Turns k m g t) ∧
    B = first >>= fun a => (fun o => (a.1, msg, o.getD ⟨[], 0, 0⟩)) <$> ((x a).signInTurn H C a.1.pk m g t lead (salt a.1)).via
      fun c => (·.getD (spare a.1 c)) <$> call (R := S.Answers) (.inr (.under a.1 c))
variable {S} in
/-- The key is stored, and the message counts as signed under it, so the honest approvers have taken a request for a run. -/
def Suite.Begun (C : Finset G.H) (msg : Bytes) : S.Test (S.Kid × Bytes × Sig) := fun a r st =>
  a.2.1 = msg ∧ Stored C a r st ∧ (st a.1).Signed C msg
variable {S} in
/-- A signature on the message came out, or the stored key is odd. -/
def Suite.Answered (H : Bytes → Out) (C : Finset G.H) (msg : Bytes) : S.Test (S.Kid × Bytes × Sig) := fun a r st =>
  a.2.1 = msg ∧ (Issued H C a r st ∨ Stored C a r st ∧ Odd H a.1 msg)
end

/-- **A key is made, and the message counts as signed under it.** The chance of a signature is at least the rate times the chance that the
key is not odd. One suite serves each hash, message, corrupt set and choice of counts. -/
def KeySignsPart : Prop := ∃ Γ, Nine Γ ∧ ∀ expandA : Rho → Mat, ∃ (G : Engine Γ) (S : Suite Γ G), S.Full expandA ∧ S.AtCap ∧
  ∀ (H : Bytes → Out) (msg : Bytes) (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) (m g t : ℕ), C ⊆ U.1 → 1 ≤ g → g ≤ m → m ≤ 16 →
    1 ≤ t → t * m ≤ 32 →
  let S' := S.under C U
  S.Moved expandA C U ∧ ∃ B : S'.Forger, Suite.Keeps B fewKeys fewUnder ∧ InTurn B H C msg 32 m g t ∧
    1 - 1 / 2 ^ 60 ≤ keysChance (S := S') H C B (Begun (S := S') C msg) ∧
    rate 0.132 m g t ≤ keysChance (S := S') H C B (Answered (S := S') H C msg) ∧
    rate 0.132 m g t * keysChance (S := S') H C B (fun a _ _ => ¬ Odd (S := S') H a.1 msg) - 1 / 2 ^ 60 ≤
      keysChance (S := S') H C B fun a r st => a.2.1 = msg ∧ Issued (S := S') H C a r st
/-- **Runs of the whole game,** from the set-up to a message that counts as signed under a stored key, and to a signature or an odd key, for each
hash, message, set of the proof and choice of counts. -/
def WholeSignsPart : Prop := OnNine fun I τ run => I.S.AtCap ∧ ∀ H msg U (m g t : ℕ), 1 ≤ g → g ≤ m → m ≤ 16 → 1 ≤ t → t * m ≤ 32 →
  ∃ B : (I.under ∅ U).S.Forger, Suite.Keeps B fewKeys fewUnder ∧ InTurn B H (I.holders ∅) msg 32 m g t ∧ ∀ c₀,
  Attacker.Keeps (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W τ run c₀ B) fewKeys fewUnder 0 ∧
  1 - 1 / 2 ^ 60 - 81 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B (Begun (S := (I.under ∅ U).S) (I.holders ∅) msg) ∧
  rate 0.132 m g t - 81 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B (Answered (S := (I.under ∅ U).S) H (I.holders ∅) msg)
/-- **A signature in the whole game,** where no key is odd. There are a matrix that meets the premise on its terms and an answer with a challenge
other than zero such that, if ExpandA gives this matrix and the hash gives this answer on strings of 48 bytes, no key is odd and the runs end with a
signature at the rate. -/
def WholeIssuesPart : Prop := ∃ (A : Mat) (o : Out), Further.Regular (5 * 1023) A ∧ sampleInBall o ≠ 0 ∧ OnNine fun I τ run => I.S.AtCap ∧
  ((∀ rho, I.S.K.expandA rho = A) → ∀ H : Bytes → Out, (∀ x : Bytes, x.length = 48 → H x = o) → ∀ msg U,
  (∀ kid, ¬ Odd (S := (I.under ∅ U).S) H kid msg) ∧ ∀ m g t : ℕ, 1 ≤ g → g ≤ m → m ≤ 16 → 1 ≤ t → t * m ≤ 32 →
  ∃ B : (I.under ∅ U).S.Forger, Suite.Keeps B fewKeys fewUnder ∧ InTurn B H (I.holders ∅) msg 32 m g t ∧ ∀ c₀,
    Attacker.Keeps (afterSetUp _ (I.under ∅ U).T (I.under ∅ U).W τ run c₀ B) fewKeys fewUnder 0 ∧
    rate 0.132 m g t - 81 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B fun a r st =>
      a.2.1 = msg ∧ Issued (S := (I.under ∅ U).S) H (I.holders ∅) a r st)
end ExactSeeds.Joined
