import Ml87.Nilas.Statement.CountQuantum
-- A copy of `Nilas.Statement.Sent` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: the responses that left

The game of `Nilas.Statement.Leak` with a note of each response that an honest run sent: the run, and the message that the nonce's
Reveal took. The notes are read off the moves and their replies and change no reply. A Reveal that is never answered and an Answer
that is refused leave no note of a response.

**The win.** The tests of `Nilas.wins` pass on `m ≥ 1` distinct signatures, and the vouch passes at the place of a never-corrupted
party. If that party finished runs on the vouch, one of them never leaked and sent fewer than `m` responses on the message. This holds
whenever one of them never leaked and they together sent fewer than `m`. So a win of Corollary 1 of `proofs/nilas.md`,
which counts the responses of a signer with no leaked run on the vouch, is a win here if it is at the game's one threshold and
on a message in FIPS 204's pure format (`Wider` has the clause). Under the same two limits a win by Reveals, as in
Theorem A, is a win here too.

**The claims** have the right sides of `Nilas.Statement.Count`, and its reductions and solvers. The collision of two digests, for which
those sides leave room, is paid here. The terms of MLWE and SelfTargetMSIS stand `U (cap + 1)` times, a loss of 52.0 bits at the first row
and 48.7 at the last for `2^40` Offers.

**What the claims leave out.** There is no form of Theorem B for this win. A Reveal with no response stays charged in the party's
ledger at `worst`, so dropped messages and refused Answers use up the key: at most 67 of them at the first three rows, and 28, 16 and 8 at the others. The specification gives Answer no approval, so an application that wants to approve there must hold back
each request for an Answer, and must keep each nonce's context and message, since a bound nonce holds the digest alone. No count of steps and no tie to the code uses this win. The limits of the game with leaks, of `Nilas.Statement.Rows`
and of `Nilas.Statement.Quantum` hold here too.

**To read first.** In `ShortLived.Statement`: `Game`, `Bound` and `Answered`. In `Nilas.Statement`: `Game`, `Bound`, `Leak`, `Late`, `Count`, `Rows`,
`CountRows` and `CountQuantum`. -/
noncomputable section
namespace Nilas.Sent
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## The game -/
/-- The message that each nonce's Reveal took, by run and nonce, and the run and message of each response. -/
structure Notes where (took : ℕ × ℕ → Bytes) (sent : List (ℕ × Bytes))
variable {P I} in
/-- A Reveal that passes notes its message, and an Answer that passes notes its run with that message. -/
def note : (x : Leak.Call P I) → Leak.Reply P I x → Notes → Notes
  | .inl (.reveal ℓ n _ _ _ ctx M), r, N => if r.isOk then { N with took := update N.took (ℓ, n) (formatted ctx M) } else N
  | .inl (.answer ℓ n _), r, N => if r.isOk then { N with sent := (ℓ, N.took (ℓ, n)) :: N.sent } else N
  | _, _, N => N
/-- The state of the game with leaks, and the notes. -/
abbrev Noted := Leak.Seen P I × Notes
/-- The host of the game with leaks, which also takes the notes. -/
def host (a : Rho × Mat) (x : Leak.Call P I) (t : Noted P I) : Full P I (Leak.Reply P I x × Noted P I) :=
  (fun r => (r.1, r.2, note x r.1 t.2)) <$> Leak.host P I a x t.1
variable {P I} in
/-- If party `p` finished runs on `v`, one of them never leaked and sent fewer than `m` responses on the message. -/
def Few (a : Rho × Mat) (t : Noted P I) (p : ℕ) (v : Vouch) (msg : Bytes) (m : ℕ) : Prop :=
  (∃ ℓ, Late.FinishedOn a t.1.1 p v ℓ) → ∃ ℓ ∉ t.1.2, Late.FinishedOn a t.1.1 p v ℓ ∧ t.2.sent.count (ℓ, msg) < m
/-- **A win.** -/
def wins (a : Rho × Mat) (out : Output I) (t : Noted P I) : Code I.PK P.b Prop := do
  let ok ← tests P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let vs ← ((out.c.S.zip out.c.vouches).take P.T).mapM fun x => (x.1, ·) <$> match out.L.key x.1 with
    | some k => if k ∈ t.1.1.keys.map (·.1) then onH P I (I.verify k (formatted vouchContext v.bytes) x.2) else pure False
    | none => pure False
  pure (ok ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ p k, t.1.1.keys[p]? = some k ∧ p ∉ t.1.1.corrupt ∧
    (∃ x ∈ vs.find? fun x => out.L.key x.1 = some k.1, x.2) ∧ Few a t p v (formatted out.ctx out.M) out.sigs.length)
/-- The same with the whole verifier. -/
def verifiedWins (a : Rho × Mat) (out : Output I) (t : Noted P I) : Code I.PK P.b Prop := do
  let ok ← verifier P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  pure (ok ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, t.1.1.keys[p]? = some k ∧ p ∉ t.1.1.corrupt ∧
    out.L.key j = some k.1 ∧ Few a t p v (formatted out.ctx out.M) out.sigs.length)
/-- The game, for a test of a win. -/
def gameOf (wins : Rho × Mat → Output I → Noted P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Leak.Adversary P I) :
    Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ((⟨keys, [], fun _ => none, 0, []⟩, []), ⟨fun _ => [], []⟩)).via
    (signing P I keys)
  wins a r.1 r.2
/-- The probability of a win. -/
def chance (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ := (lazy Point.law (gameOf P I (wins P I) n 𝒜) (fun _ => none) True).toReal
/-- The same with the whole verifier. -/
def verified (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ :=
  (lazy Point.law (gameOf P I (verifiedWins P I) n 𝒜) (fun _ => none) True).toReal
/-- A bound on `chance` is a bound for the whole verifier, and for the win of `Nilas.Statement.Count`. -/
def Covers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Leak.Adversary P I),
  verified P I n 𝒜 ≤ chance P I n 𝒜 ∧ Count.chance P I n 𝒜 ≤ chance P I n 𝒜
/-- The win is wider than two others. A win by Reveals in the game with leaks is a win here. And the clause of Corollary 1, that no
run of the party on the vouch leaked and that these runs together sent fewer than `m` responses on the message, gives `Few`. -/
def Wider : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out),
  (∀ n 𝒜, Leak.chance P I n 𝒜 ≤ chance P I n 𝒜) ∧
  ∀ a (t : Noted P I) p v msg m, (∀ ℓ, Late.FinishedOn a t.1.1 p v ℓ → ℓ ∉ t.1.2) →
    (t.2.sent.countP fun e => decide (Late.FinishedOn a t.1.1 p v e.1 ∧ e.2 = msg)) < m → Few a t p v msg m
/-- The game answers a call of an oracle with at most one call and no draw, and keeps its state, so it runs around a quantum adversary. -/
def Pointwise : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) a keys,
  Law.Pointwise Leak.Call.isOracle (fun _ => true) 1 fun x g => (host P I a x g).via (signing P I keys)
/-- The game with no Leak, with the whole verifier. -/
def quietGame (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (fun x (t : State P I × Notes) => (fun r => (r.1, r.2, note (.inl x) r.1 t.2)) <$>
    Nilas.host P I a x t.1) (⟨keys, [], fun _ => none, 0, []⟩, ⟨fun _ => [], []⟩)).via (signing P I keys)
  verifiedWins P I a r.1 ((r.2.1, []), r.2.2)
/-- An adversary that leaks nothing plays the game with no Leak. -/
def NoLeak : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ) (𝒜 : Adversary P I),
  (lazy Point.law (quietGame P I n 𝒜) (fun _ => none) True).toReal = verified P I n (Leak.quiet P I 𝒜)

/-! ## The claims -/
/-- **Nilas is unforgeable beyond the responses that left**, against a classical adversary with at most `q` calls of the oracles. -/
def Bound : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n q qS U w qI : ℕ) (𝒜 : Leak.Adversary P I), (signer P).Fit W eS μ → Bounded I qI → Leak.Moves P I 𝒜 qS U w →
  (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) → chance P I n 𝒜 ≤ Count.classicalSide P I W eS μ n q qS U w qI 𝒜
/-- **The same under the rules on oracles.** -/
def BoundRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI : ℕ) (𝒜 : Leak.Adversary P I) (v : Rules), (signer P).Fit W eS μ → Bounded I qI → Leak.Moves P I 𝒜 qS U w →
  v.Bounds Leak.Call.isOracle 𝒜 → chance P I n 𝒜 ≤ Count.rulesSide P I W eS μ n qS U w qI 𝒜 v
/-- **Against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers and `h` classical calls. -/
def BoundQuantum : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI q d h : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List I.PK) (Leak.Call P I) (Leak.Reply P I) (Output I)),
  (signer P).Fit W eS μ → Bounded I qI → Leak.Moves P I 𝒜.shadow qS U w → 𝒜.Caps Leak.Call.isOracle 1 q d h →
  chance P I n 𝒜.shadow ≤ Count.rulesSide P I W eS μ n qS U w qI 𝒜.shadow (Rules.quantum q d h)
/-- **At the rows**, with ML-DSA-87 identity keys, against classical adversaries: the figures of `Nilas.Count.AtRows`, with what
`Nilas.Statement.CountRows` says they leave out (the step to the published SelfTargetMSIS, and finite precision). -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (𝒜 : Leak.Adversary (rowParams w T) (stock L)),
  Leak.Moves _ _ 𝒜 qS U m → (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) →
  calls (rowParams w T) n (q + Leak.extra (rowParams w T) qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance _ _ n 𝒜 ≤ Leak.outside _ _ n m 𝒜 + 1.004 * Count.lattice w T L n U 𝒜 + 1 / 2 ^ 203
/-- **At the rows against quantum adversaries**: the figures of `Nilas.Count.AtRowsQuantum`. At `U = 2^40` and `N = 2^128` the last three
terms come to about `2^-122` for `d = 2^64` and `2^-63` at full depth. They pass 1 from `N = 2^169` on, and from `2^160` on at full depth. By estimate, a search among challenges puts the terms for SelfTargetMSIS over 1 sooner, from `2^141` to `2^144` calls in `2^64` layers. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Leak.Call (rowParams w T) (stock L)) (Leak.Reply _ _)
    (Output (stock L))),
  𝒜.Caps Leak.Call.isOracle 1 q d h → Leak.Moves _ _ 𝒜.shadow qS U m →
  q + h + (own (rowParams w T) n (2 * qS + n) m (2 * L + 4) + Leak.extra (rowParams w T) qS (2 * L + 4)) ≤ N → d ≤ q → U ≤ N →
  N ≤ 2 ^ 256 → chance _ _ n 𝒜.shadow ≤ Leak.outside _ _ n m 𝒜.shadow + 1.006 * Count.lattice w T L n U 𝒜.shadow +
    N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 + U / 2 ^ 347
end Nilas.Sent
