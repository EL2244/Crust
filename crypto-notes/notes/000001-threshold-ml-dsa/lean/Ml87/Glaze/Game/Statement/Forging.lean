import Ml87.Glaze.Game.Statement.Untested
-- A copy of `Glaze.Game.Statement.Forging` at the constants of ML-DSA-87.
/-! # Glaze over the ideal check: from the key to a forgery

The controls of `Statement/Untested` find `s₁`, and `s₁` is enough to sign. A signer that need not hide the key takes the nonce zero. Then `w₁ = 0` and
`z = c s₁`, and no hint is set, because the point of the verifier is the short vector `c (t₀ - s₂)`. So each control wins the game that `ToKeyOnly` bounds,
on a message that no honest party approved, with few calls (`ForgersCheap`). With all rules kept, scheme and model are those of `ToKeyOnly` (`AllKept`).
Read the other way, `ToKeyOnly` then bounds the recovery of `s₁` by each network (`KeySecret`). `Forged` keeps the premise of `KeyShown` on the share of
admissible challenges, and `ReuseForged` keeps the factor of `ReuseShows`, which `Differs` bounds in terms of this share. `ForgedInNumbers` puts the proved share in their place.
All three speak of the eight rows with `T' = T` and of a set that reads the row `ρ` of the key, as those claims do. The message of the forgery is fixed before the run. -/
noncomputable section
namespace Glaze.Game.Untested
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
variable {Γ : Setting} {𝒮 : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ)}

/-- The signer with the nonce zero. -/
def signZero {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (msg : Bytes) (s₁ : Common.Vec 7 ℤ) : M Sig := do
  let (ct, c) ← challengeOf hash (← digest hash k msg) 0
  pure ⟨ct, scale c (modq s₁), fun _ => false⟩
/-- A network that names a key and a value. -/
abbrev Finder (𝒮 : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ)) := Adversary 𝒮 (Holding (types Γ) × Common.Vec 7 ℤ)
/-- After the run of `A`, signs `M` under the named key with the value. -/
def signing (A : Finder 𝒮) (M : Bytes) : Adversary 𝒮 (Forgery (types Γ)) := fun x => do
  let (h, s₁) ← A x
  pure ⟨h, M, ← signZero (fun y => call (Q := Move 𝒮) (.oracle (.inl y))) h.key M s₁⟩
/-- No honest party approved `M`. -/
def Unasked (w : Log 𝒮) (M : Bytes) : Prop := ∀ c r, w.Approved c r → r.msg ≠ M
/-- The network with its estimate, as in `KeyShown` and `ReuseShows`. -/
def Probe.finder (P : Probe Γ) (κ : Duties) (pool : Public × Pair → Captured (κ.scheme Γ) → Bytes → B32 → Probe.Net κ Γ Heard) :
    Finder (κ.scheme Γ) := fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network κ pool x

/-- **The first part of the key signs**, for each choice of rules and each network, on random oracles and on each table. -/
def KeySigns : Prop := ∀ (κ : Duties) (Γ : Setting) Qa Qs C (A : Finder (κ.scheme Γ)) M' r, Γ.ρ ∈ rows → Γ.Δ.Sound r →
  let M := κ.model Γ Qa Qs
  AllTables fun E => M.adv E C (M.recovered fun g _ s => FirstPart κ g s ∧ Unasked g.log M') A - r / 2 ^ 700 ≤
    M.adv E C (M.unapproved 0) (signing A M')
/-- **Without a test on scores the network forges.** -/
def Forged : Prop := EachDrop fun κ Γ Qa Qs P => ∀ M' r, M' ≠ P.M → Γ.R.NearHaar → Γ.Δ.Sound r → Qs ≤ 2 ^ 64 → 2 ^ 40 ≤ P.ids.length * steers →
  let M := κ.model Γ Qa Qs
  1 - 2⁻¹ ^ 60 - r / 2 ^ 699 ≤ M.adv (world Γ).env P.C (M.unapproved 0) (signing (P.finder κ (P.ask κ)) M')
/-- **Without single use the network forges**, with the chance of `ReuseShows`. -/
def ReuseForged : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) δ M' r, M' ≠ P.M → Γ.ρ ∈ rows → P.Fits Qa Qs → P.ids.length = 1 → Γ.R.NearHaar →
  Γ.Δ.Sound r → let κ : Duties := ⟨True, True, False⟩; let M := κ.model Γ Qa Qs
  AllTables fun E => 0.18 * exp (-(Γ.ρ.level / 1000)) * E.Pr (P.differs δ) - 2⁻¹ ^ 100 - r / 2 ^ 699 ≤
    M.adv E P.C (M.unapproved 0) (signing (P.finder κ (P.askTwice κ · · · · δ)) M')
/-- **The same with no premise on the share**, on random oracles. Without a test on scores `2⁴⁶` pools forge, and without single use one pool forges with a
chance of at least `2⁻²² - r/2⁶⁹⁹`. -/
def ForgedInNumbers : Prop := ∀ (κ : Duties) (Γ : Setting) Qa Qs (P : Probe Γ) M' r, M' ≠ P.M → Γ.ρ ∈ rows → P.Fits Qa Qs → Γ.R.NearHaar → Γ.Δ.Sound r →
  let M := κ.model Γ Qa Qs; let wins pool := M.adv (world Γ).env P.C (M.unapproved 0) (signing (P.finder κ pool) M')
  (¬ (κ.window ∧ κ.proofs) → Qs ≤ 2 ^ 64 → 2 ^ 46 ≤ P.ids.length → 1 - 2⁻¹ ^ 60 - r / 2 ^ 699 ≤ wins (P.ask κ)) ∧
    (κ = ⟨True, True, False⟩ → P.ids.length = 1 → 2⁻¹ ^ 22 - r / 2 ^ 699 ≤ wins (P.askTwice κ · · · · fun _ => 1024))
/-- **The two forgers make few calls.** These are the oracle calls and the steps of honest parties that `Counted` reads, for `n` pools. -/
def ForgersCheap : Prop := ∀ κ Γ (P : Probe Γ) δ M' x, Γ.ρ ∈ rows →
  let n := P.ids.length; let A := signing (P.finder κ (P.ask κ)) M' x; let A' := signing (P.finder κ (P.askTwice κ · · · · δ)) M' x
  Law.Calls Move.isOracle A (2 ^ 13 * n + 6) ∧ Law.Calls (· matches .step ..) A (7 * n + 1) ∧
    Law.Calls Move.isOracle A' (2 ^ 14 * n + 6) ∧ Law.Calls (· matches .step ..) A' (11 * n + 1)
/-- **With all rules kept, a network that leaves one message unapproved finds `s₁` no more often than `ToKeyOnly` allows a forgery.** -/
def KeySecret : Prop := ∀ (Γ : Setting) n C U j (A : Finder (scheme Γ)) M', Γ.Fits n → C ⊆ U.1 → Counted n (signing A M') →
  let M := model Γ n.Qa n.Qs
  M.adv (world Γ).env C (M.recovered fun g _ s => (∃ d : Deal Γ.ρ, (∀ l, (g.state l).2.2.key = d.heldBy l) ∧ s = d.secret.1) ∧ Unasked g.log M') A ≤
    n.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j (signing A M'))) + n.R / 2 ^ 700

end Glaze.Game.Untested
