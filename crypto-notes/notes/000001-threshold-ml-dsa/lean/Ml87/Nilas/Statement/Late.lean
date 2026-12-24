import Ml87.Nilas.Statement.Leak
-- A copy of `Nilas.Statement.Late` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: approval at Answer

In the game of `Nilas.Statement.Game` a Reveal counts as the application's approval of the message. Here the approval is the
call of Answer, which counts whether the run then answers or refuses. The specification gives Answer no approval, so an
application that wants this claim must hold back each request for an Answer until it approves the message. The game
is that of `Nilas.Statement.Leak`, in which single runs may leak, and only the test of a win changes. `Covers` gives the whole
verifier and the game with no Leak.

**The win.** The tests of `Nilas.wins` pass on at least one signature, and the vouch at the place of some never-corrupted party
passes. If runs of that party finished on the certified vouch, one of them never leaked and never used up a nonce bound to the
message's digest, as an Answer does that passes its first two tests, whether it then answers or refuses. A vouch that no run of
the party made is a forgery of its identity key, as in `Nilas.Statement.Bound`.

**The bound.** Each win here is a win of `Nilas.Statement.Count` (`Nilas.Count.Covers`), which counts the Answers, so the bounds of that
file hold for this win, with the limits that it lists. A refused Answer, on wrong openings for one, also takes the message out of
this win, and so does an Answer on another message with the same digest. -/
noncomputable section
namespace Nilas.Late
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## The win -/
variable {P I} in
/-- Run `ℓ` of party `p` finished on `v`. -/
def FinishedOn (a : Rho × Mat) (g : State P I) (p : ℕ) (v : Vouch) (ℓ : ℕ) : Prop :=
  ∃ r, g.runs ℓ = some r ∧ r.p = p ∧ r.vouch a = some v
/-- The run used up a nonce that was bound to the digest `mu`. -/
def Spent {IK : Type} {b : ℕ} (r : Run IK b) (mu : Bytes) : Prop := ∃ e ∈ r.spent, ∃ β, e.bound = some β ∧ β.mu = mu
variable {P I} in
/-- If runs of party `p` finished on `v`, one of them never leaked and used up no nonce bound to `mu`. -/
def Unanswered (a : Rho × Mat) (g : Leak.Seen P I) (p : ℕ) (v : Vouch) (mu : Bytes) : Prop :=
  (∃ ℓ, FinishedOn a g.1 p v ℓ) → ∃ ℓ ∉ g.2, ∃ r, g.1.runs ℓ = some r ∧ r.p = p ∧ r.vouch a = some v ∧ ¬ Spent r mu
/-- **A win** at Answer. -/
def wins (a : Rho × Mat) (out : Output I) (g : Leak.Seen P I) : Code I.PK P.b Prop := do
  let ok ← tests P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let mu ← digest hashH (out.c.pk a) (formatted out.ctx out.M)
  let vs ← ((out.c.S.zip out.c.vouches).take P.T).mapM fun x => (x.1, ·) <$> match out.L.key x.1 with
    | some k => if k ∈ g.1.keys.map (·.1) then onH P I (I.verify k (formatted vouchContext v.bytes) x.2) else pure False
    | none => pure False
  pure (ok ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
    (∃ x ∈ vs.find? fun x => out.L.key x.1 = some k.1, x.2) ∧ Unanswered a g p v mu)
/-- The same with the whole verifier. -/
def verifiedWins (a : Rho × Mat) (out : Output I) (g : Leak.Seen P I) : Code I.PK P.b Prop := do
  let ok ← verifier P I a out
  let h ← G (.list out.L)
  let v : Vouch := ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
  let mu ← digest hashH (out.c.pk a) (formatted out.ctx out.M)
  pure (ok ∧ out.sigs.Nodup ∧ out.sigs ≠ [] ∧ ∃ j ∈ out.c.S, ∃ p k, g.1.keys[p]? = some k ∧ p ∉ g.1.corrupt ∧
    out.L.key j = some k.1 ∧ Unanswered a g p v mu)
/-- The game with leaks, for a test that reads the state and the list of leaked runs. -/
def gameOf (wins : Rho × Mat → Output I → Leak.Seen P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Leak.Adversary P I) :
    Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (Leak.host P I a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via (signing P I keys)
  wins a r.1 r.2
def chance (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ := (lazy Point.law (gameOf P I (wins P I) n 𝒜) (fun _ => none) True).toReal
def verified (n : ℕ) (𝒜 : Leak.Adversary P I) : ℝ :=
  (lazy Point.law (gameOf P I (verifiedWins P I) n 𝒜) (fun _ => none) True).toReal
/-- The game with no Leak, with the whole verifier. -/
def quietGame (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  verifiedWins P I a r.1 (r.2, [])
/-- A bound on `chance` is a bound for the whole verifier, in the game with leaks and in the game with none. -/
def Covers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ),
  (∀ 𝒜, verified P I n 𝒜 ≤ chance P I n 𝒜) ∧
  ∀ 𝒜, (lazy Point.law (quietGame P I n 𝒜) (fun _ => none) True).toReal = verified P I n (Leak.quiet P I 𝒜)
end Nilas.Late
