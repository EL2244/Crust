import RangeKeys.Witness.ListsStatement
import RangeKeys.Witness.LaxAttack
import RangeKeys.Statement.Sampler
/-! # Runs at the rows under identity keys that bind

The witnesses of whole runs ask that no run of the identity signer gives up, which is false for ML-DSA-65 with a bound on
its passes. `steady` is ML-DSA-65 with the same keys and verifier, whose signer answers on the nonce 0 where the
standard's would give up after 1,000 passes. That answer always passes and shows `c s₁`, so the two schemes differ only on
runs in which a signer gives up. `SteadyBinds` says so for forgeries, and no claim bounds the chance of such a run. With these keys the premises of the bounds and of the runs hold together at each row. -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function

/-- The signature on the nonce 0. -/
def onZero (a : Rho × Mat) (s : Pair) (m : Bytes) : Prog Bytes (fun _ => Out) Sig := do
  let x ← challengeOf call (← digest call (.of a (image a.2 s)) m) 0
  pure ⟨x.1, scale x.2 (modq s.1), fun _ => false⟩
/-- ML-DSA-65 whose signer never gives up. -/
def steady : SigScheme Bytes fun _ => Out where
  PK := (Rho × Mat) × Vec 6 Fq
  SK := (Rho × Mat) × Pair
  Sig := Sig
  keygen := (World.rom.mldsa false Stock.key 1000 55).keygen
  sign k m := do (← Stock.sign call 55 1000 k.1 k.2 m).elim (some <$> onZero k.1 k.2 m) fun σ => pure (some σ)
  verify k := accepts call 55 (.of k.1 k.2)
/-- The specification's parameters, with these identity keys. -/
def steadily (N U L : ℕ) (C : Finset (Fin N)) (w : Row) (pre : Bytes) : Setting :=
  let ny := (L * ((N - 1) / 3 + 1) + N - 1) / N
  ⟨N, U, L, w.B, 16 + ny + 48, 16, ny, w.b, w.R, C, w.share, w.nonce, steady, fun pk terms => pre ++ pk.encode ++ terms⟩
/-- Under every function for the hash, each key signs each string, and the signature passes FIPS 204's verifier. -/
def SteadySigns : Prop := ∀ G : Setting, G.Γ = steady → (∀ g : Oracles G, SignsWell g) ∧ ∀ H, Lists.SignsUnder G H
/-- **These keys bind as ML-DSA-65 does**, but for the chance that the standard's signer gives up on some request of the forger. -/
def SteadyBinds : Prop := ∀ B : steady.Forger (Bytes × Sig), steady.euf World.rom.env B ≤ World.rom.euf65 false 1000 B +
  World.rom.env.Pr do
    let Γ := World.rom.mldsa false Stock.key 1000 55
    let k ← Γ.keygen; let r ← (B k.1).serve (Γ.oracle k.2) []
    pure (∃ m, (m, none) ∈ r.2)
/-- A signature that no key passes, since its `z` is too long. -/
def tooLong : Sig := ⟨[], fun _ => 524288, fun _ => false⟩
/-- **The hold before a vouch is needed under these keys.** At each row, for a committee with `f ≥ 1` corrupt parties, the premises of
the bounds hold, and the program `laxAttack` wins the game without the hold for sure and the game with the hold never. -/
def LaxAtRows : Prop := ∀ (N U L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 →
  L ≤ w.cap → let G := steadily N U L C w pre
  (∃ E, G.Fit E 2006) ∧ G.OnRow w ∧ ∀ κ : Fin G.U, ∃ d₀ K S i₀, let 𝒜 : Adversary G := laxAttack κ d₀ K S i₀ tooLong
    lazy Point.law (Ending.Forged <$> laxGame 𝒜) (fun _ => none) True = 1 ∧ chance 𝒜 Ending.Forged = 0
open Lists in
/-- **The honest network signs at the rows.** At each row, with the specification's sampler, a pool of `N` identities and a vouch that
holds the key and a one-to-one code of list and terms, the premises of the bounds hold. The list gives each place an honest identity, so
no place is corrupt, and the set `C` serves the premises alone. Fix any matrix, any functions for `H` and
`G`, any seeds and coefficients, and any key `s` with values -1, 0 and 1. Then there are draws of lots that sum to this key, under which the network
ends for sure in a card and a signature that pass, and so with positive chance on random oracles. The nonce of the proof is 0 but
for one coefficient, so no hint is set, and the claim gives no rate. -/
def RunAtRows : Prop := ∀ (N U L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C = (N - 1) / 3 →
  1 ≤ L → L ≤ w.cap → ∀ (code : (Fin N → Option (Fin N)) × Bytes × Bytes → Bytes) (most reps : ℕ) (terms : Bytes), 0 < most →
  Injective code →
  let G := steadily N U L C w pre
  let Y : Pool G := ⟨N, most, fun _ => (some, [], terms), fun l pk => pre ++ pk.encode ++ code l⟩
  let X := Sampler.dealing G w reps
  G.OnRow w ∧ X.Fit ∧ (∃ E, Y.Fit E 2006) ∧ ∀ (κ : Fin U) (msg : Bytes), ∃ j, j.Ok ∧ j.msg = msg ∧
    ∀ a (g₀ : Fixed G X) (s : Pair) σ₀, size s.1 ≤ 1 → size s.2 ≤ 1 → let 𝒜 : Lists.Adversary Y X := network κ j σ₀
    ∃ g : Fixed G X, (∀ z, (∀ e σ, z ≠ .draw e σ) → g z = g₀ z) ∧ j.secret (seen g (Y.named κ)) κ = s ∧
      (∀ e ∈ (fixed g (lastOf a 𝒜)).support, e.2.1 ∧ Done g a κ j e.1 e.2.2) ∧
      0 < odds Lists.passes (fun a' f st => a' = a ∧ Done g a κ j f st) 𝒜
end RangeKeys.Witness
