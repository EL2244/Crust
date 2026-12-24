import Ml87.Nilas.Statement.Late
import Ml87.ShortLived.Statement.Answered
-- A copy of `Nilas.Statement.Count` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: approvals counted at Answer

The game of `Nilas.Statement.Leak`, in which single runs may leak, with another test of a win. A Reveal is no approval. The
application approves a message when it lets a run take the openings of an Answer, which uses the nonce up whether the run then
answers or refuses. The specification gives Answer no approval, so an application that wants this claim must hold back each
request for an Answer until it approves the message, and must keep each nonce's context and message, since a bound nonce holds
the digest alone.

**The win.** The tests of `Nilas.wins` pass on `m ≥ 1` distinct signatures, and the vouch passes at the place of a never-corrupted
party. If that party finished runs on the vouch, one of them never leaked and used up fewer than `m` nonces bound to the
message's digest. This holds whenever one of them never leaked and they together used up fewer than `m`. A nonce is bound to a
digest and not to a message, so an Answer on another message with the same digest counts too.

**What the claim leaves out.** It is not Corollary 1 of `proofs/nilas.md`, which counts the responses that left (`Nilas.Statement.Sent`): here an Answer
that is refused at the openings or at the ledger counts like one that passes, so a coordinator can raise the count
with wrong openings. A signature on one message from an Answer on another with the same digest is no win here; `Nilas.Statement.Digests` bounds that event apart. There is no form of Theorem B for this win. A Reveal
with no response stays charged in the party's ledger at `worst`, so dropped messages and refused Answers use up the key: at most
67 of them at the first three rows, and 28, 16 and 8 at the others. No count of steps and no tie to the code uses this win. The limits of the game
with leaks hold here too.

**The proof.** As for `Nilas.Leak.Bound` down to the one signer, where `ShortLived.Answered.Bound` takes over. A party charges each
Reveal with no answer at `worst`, so the charge of a session that was left never decides an answer. The terms of MLWE and
SelfTargetMSIS stand `cap + 1` times as often as in `Nilas.Leak.Bound`, and each Offer adds `cap² μ` for two sessions with one point. -/
noncomputable section
namespace Nilas.Count
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## The win -/
/-- The nonces bound to the digest `mu` that the run used up. -/
def tried {IK : Type} {b : ℕ} (r : Run IK b) (mu : Bytes) : ℕ := r.spent.countP fun e => e.bound.map (·.mu) = some mu
variable {P I} in
/-- If party `p` finished runs on `v`, one of them never leaked and used up fewer than `m` nonces bound to `mu`. -/
def Few (a : Rho × Mat) (g : Leak.Seen P I) (p : ℕ) (v : Vouch) (mu : Bytes) (m : ℕ) : Prop :=
  (∃ ℓ, Late.FinishedOn a g.1 p v ℓ) → ∃ ℓ ∉ g.2, ∃ r, g.1.runs ℓ = some r ∧ r.p = p ∧ r.vouch a = some v ∧ tried r mu < m
/-- **A win.** -/
def wins (a : Rho × Mat) (out : Output I) (g : Leak.Seen P I) : Code I.PK P.b Prop := do
  let ok ← tests P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let mu ← digest hashH (out.c.pk a) (formatted out.ctx out.M)
  let vs ← ((out.c.S.zip out.c.vouches).take P.T).mapM fun x => (x.1, ·) <$> match out.L.key x.1 with
    | some k => if k ∈ g.1.keys.map (·.1) then onH P I (I.verify k (formatted vouchContext v.bytes) x.2) else pure False
    | none => pure False
  pure (ok ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
    (∃ x ∈ vs.find? fun x => out.L.key x.1 = some k.1, x.2) ∧ Few a g p v mu out.sigs.length)
/-- The same with the whole verifier. -/
def verifiedWins (a : Rho × Mat) (out : Output I) (g : Leak.Seen P I) : Code I.PK P.b Prop := do
  let ok ← verifier P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let mu ← digest hashH (out.c.pk a) (formatted out.ctx out.M)
  pure (ok ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
    out.L.key j = some k.1 ∧ Few a g p v mu out.sigs.length)
/-- The probability of a win in the game with leaks. -/
def chance (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ :=
  (lazy Point.law (Late.gameOf P I (wins P I) n 𝒜) (fun _ => none) True).toReal
def verified (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ :=
  (lazy Point.law (Late.gameOf P I (verifiedWins P I) n 𝒜) (fun _ => none) True).toReal
/-- A bound on `chance` is a bound for the whole verifier, and for the win of `Nilas.Statement.Late`. An adversary of the game with no
Leak enters as `Leak.quiet`, which forwards each of its moves. -/
def Covers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Leak.Adversary P I),
  verified P I n 𝒜 ≤ chance P I n 𝒜 ∧ Late.chance P I n 𝒜 ≤ chance P I n 𝒜
/-- The game with no Leak, with the whole verifier. -/
def quietGame (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  verifiedWins P I a r.1 (r.2, [])
/-- An adversary that leaks nothing plays the game with no Leak. -/
def NoLeak : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Adversary P I),
  (lazy Point.law (quietGame P I n 𝒜) (fun _ => none) True).toReal = verified P I n (Leak.quiet P I 𝒜)

/-! ## The claims -/
variable [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
/-- `Nilas.Leak.classicalSide` with the one-signer bound of `ShortLived.Answered` for each Offer. -/
def classicalSide (n q qS U w qI : ℕ) (𝒜 : Leak.Adversary P I) : ℝ :=
  let N : ℝ := calls P n (q + Leak.extra P qS qI) (2 * qS + n) w qI
  Leak.outside P I n w 𝒜 + N * (2 * N + handles P U) / 2 ^ 512 + handles P U * (N + handles P U) / 2 ^ 384 +
    ∑ u ∈ Finset.range U, Answered.side (signer P) W eS μ (P.cap * (N + 4 * P.cap + 8 * w + 6) * μ) (Leak.toCore P I n U u 𝒜)
/-- `Nilas.Leak.rulesSide` with the same change. -/
def rulesSide (n qS U w qI : ℕ) (𝒜 : Leak.Adversary P I) (v : Rules) : ℝ :=
  let m := own P n (2 * qS + n) w qI
  let v := v.under id (Leak.extra P qS qI)
  Leak.outside P I n w 𝒜 + 2 * v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 +
    (√(∑ u ∈ Finset.range U, Answered.side (signer P) W eS μ
        ((v.under (fun k => max k 2) m).set 1 (4 * P.cap + 8 * w + 6) P.cap (P.cap * μ)) (Leak.toCore P I n U u 𝒜) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)) ^ 2
/-- **Nilas is unforgeable with approvals counted at Answer**, against a classical adversary with at most `q` calls of the
oracles. -/
def Bound : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n q qS U w qI : ℕ) (𝒜 : Leak.Adversary P I), (signer P).Fit W eS μ → Bounded I qI → Leak.Moves P I 𝒜 qS U w →
  (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) → chance P I n 𝒜 ≤ classicalSide P I W eS μ n q qS U w qI 𝒜
/-- **The same under the rules on oracles.** -/
def BoundRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI : ℕ) (𝒜 : Leak.Adversary P I) (v : Rules), (signer P).Fit W eS μ → Bounded I qI → Leak.Moves P I 𝒜 qS U w →
  v.Bounds Leak.Call.isOracle 𝒜 → chance P I n 𝒜 ≤ rulesSide P I W eS μ n qS U w qI 𝒜 v
end Nilas.Count
