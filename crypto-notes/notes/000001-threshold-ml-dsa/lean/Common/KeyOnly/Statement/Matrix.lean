import Common.KeyOnly.Statement
/-! # Any distribution of the seed and the matrix

`Ordinary` takes a uniform matrix. Here seed and matrix have any joint distribution `seeds`, such as a uniform seed with the matrix
that the standard's ExpandA makes of it. The game still refuses an attempt that is too easy to guess, so bad seeds are paid in
`spoilt` once `Unguarded` removes the test. For SHAKE128 their share is neither a named problem nor a computed number. The
end term, and the lattice terms after it, are assumptions on the fixed function beside a random `H`, and not the published
instances. `Together` carries the claim to the worlds with further random oracles. -/
noncomputable section
namespace Common.KeyOnly
/-- A seed and matrix drawn from `seeds`, and a secret drawn from `χ`. -/
def idealOn (seeds : PMF (Rho × Mat)) (χ : PMF Pair) : PMF Key := do pure (← seeds, ← χ)
/-- `Ordinary` under such a key. -/
def AnyMatrix : Prop := ∀ (F : Signer) (C : Caps) (seeds : PMF (Rho × Mat)) (χ : PMF Pair) good (stages : List Stage) (κ y : ℝ)
  (A : Forger F) (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ →
  RatioLe (.ofReal κ) F.key (idealOn seeds χ) → 0 ≤ C.ε → Light F w → Sends Sum.isLeft (fun _ : Unit => A) N →
  v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y → let W : World := { World.rom with matrix := sample seeds }
  κ * (W.nma true χ 55 (toNma F A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  Near (Pr (game F C A)) (chain stages y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
end Common.KeyOnly
