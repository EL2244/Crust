import Ml87.Glaze.Moulin.Engine.Simulator
-- A part of `Moulin.Engine.Ring` and `Moulin.Engine.Simulator`, with no constant changed.
/-! # The solvers and the bound under a fixed hash

These are steps of the proof of the engine's bound, and no claim reads them. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset Matrix
variable {G : Setup} {F : Face G} {α : Type}

/-- The advantage of `D` against decision LWE of rank `k` over the subring of powers of `Z^d`, modulo `N`, with `m`
samples, and with secret and errors from the discrete Gaussian of deviation 3.2. -/
def lwe (H : Bytes → Out) (d N k m : ℕ) (D : (Fin m → Fin k → O) → (Fin m → O) → M Bool) : ℝ :=
  let A : M (Fin m → Fin k → O) := each m fun _ => each k fun _ => elt d (below N)
  let g : M O := elt d (Coin.call (Ask.gauss 3.2 0))
  |PrM H (do
      let A ← A; let s ← each k fun _ => g; let e ← each m fun _ => g
      D A fun i => pos N (∑ j, A i j * s j + e i)) -
    PrM H (do D (← A) (← each m fun _ => elt d (below N)))|
variable (ρ : Rules G) (s : Crs G) (π : Trapdoor G)
variable (𝒜 : Adv F α)
def sim (i : F.I) : Mid F α := do
  let s ← crs; let π ← trapdoor; let s := s.withTrapdoor π
  Prod.fst <$> runs ρ s (hybrid ρ s π ρ.nb) 𝒜 i

variable (U : Upper F) (event : α → U.σ → Prop)
/-- The solver for row `n` of the trapdoors. -/
def toPlant (n : ℕ) (A : Fin 6 → Fin 6 → O) (b : Fin 6 → O) : M Bool := do
  let s ← crs
  let ((f, _), w) ← U.play fun i => do
    let s := { s with Ae := fun e i => A i e }.withTrapdoor (← trapdoor) n
    let s := { s with W := fun c g => if c ∈ G.C ∧ 32 * c.val + g.val = n then b else s.W c g }
    runs ρ s (real ρ s) 𝒜 i
  pure (decide (event f w))
/-- Plants the trapdoors and plays game `i` with the program `own` for `i₀`. It accepts if the event occurs and run `i`
has passed. -/
def solve (i : ℕ) (back : Bool) (s : Crs G) (own : Scene G → Party G → FirstDraws G → Steps G (Kept G)) : M Bool := do
  let ((f, v), w) ← U.play fun k => do
    let π ← trapdoor; let s := s.withTrapdoor π
    runs ρ s (hybrid ρ s π i own back) 𝒜 k
  pure (decide (event f w ∧ i ∈ v.passed))
/-- The solver for the commitment to masks. -/
def toCk (i : ℕ) (back : Bool) (A : Fin 3 → Fin 1 → O) (b : Fin 3 → O) : M Bool := do
  solve ρ 𝒜 U event i back { ← crs with ca := pos Q0 (A 0 0), cm := A 1 0, cb := pos Q0 (A 2 0 + Θ • A 1 0) }
    (Scene.covered fun | .line .ca => b 0 | .cm g => low (b 1) g | .line (.cb g) => low (b 2 + Θ • b 1) g | _ => 0)
/-- The solver for the commitment to the keys of party `j`. It gives up if `i₀` is another party. -/
def toRk (i : ℕ) (back : Bool) (j : Party G) (A : Fin 38 → Fin 6 → O) (b : Fin 38 → O) : M Bool := do
  let s : Crs G ← crs
  let s := { s with Ae := fun e => A (e.castAdd 32), W := Function.update s.W j fun g => A (g.natAdd 6) }
  let y ← samples s
  solve ρ 𝒜 U event i back s fun D h x => if h ≠ j then failure else D.formed (fun
    | .line (.ua i e) => if i = j then b (e.castAdd 32) else 0 | .line (.ub g) => b (g.natAdd 6) + y (.line (.ub g))
    | f => y f) h x
/-- The solver for the encryption of the secret key. -/
def toUk (i : ℕ) (back : Bool) (A : Fin 1 → Fin 1 → O) (b : Fin 1 → O) : M Bool := do
  let s : Crs G := { ← crs with ka := fun r => pos Q (-A r 0) }
  let g : M O := elt 1 (Coin.call (Ask.gauss 3.2 0))
  let sk ← g; let e0 ← family fun _ => g; let nz ← family fun _ => g; let u ← flat
  solve ρ 𝒜 U event i back s fun D h => D.formed (blank h u fun
    | .ka r => s.ka r * sk + e0 r | .kb r => b r + Γ • sk | .ct k => s.a k * sk + (Moulin.P : ℤ) • nz k | _ => 0) h
/-- The solver for the public key and the ciphertexts. -/
def toSk (i : ℕ) (back : Bool) (A : Fin 177 → Fin 1 → O) (b : Fin 177 → O) : M Bool := do
  let s : Crs G := { ← crs with ka := fun r => A (r.castAdd 176) 0, a := fun k => pos Q ((Moulin.P : ℤ) • A (k.natAdd 1) 0) }
  let u ← flat
  solve ρ 𝒜 U event i back s fun D h => D.formed (blank h u fun
    | .ka r => b (r.castAdd 176) | .kb r => u (.kb r) | .ct k => (Moulin.P : ℤ) • b (k.natAdd 1) | _ => 0) h

variable (H : Bytes → Out)
/-- Planting the trapdoors: one term of module-LWE for each row, and the chance of a long row. -/
def plantTerm : ℝ := ∑ n ∈ range (32 * G.n), lwe H 16 Q0 6 6 (toPlant ρ 𝒜 U event n) + G.n / 2 ^ 294
/-- Hiding: each hop on the way to uniform messages and on the way back, and the tails. -/
def hide : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) +
  ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) + lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) +
  lwe H 1 Q 1 177 (toSk ρ 𝒜 U event i back)) + ρ.nb * 2 ^ (-135 : ℝ)
/-- The engine's bound, where `x` bounds the probability in the ideal game. -/
def bound (x : ℝ) : ℝ := plantTerm ρ 𝒜 U event H + soundnessError ρ.nb + factor ρ.nb * (hide ρ 𝒜 U event H + x)
def shut : (x : Top F) → U.σ → M (x.Reply F × U.σ)
  | .enter .., w => pure (none, w)
  | x, w => around U x w
def boxedAt (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop) : ℝ := PrM H do
  let (i, w) ← U.init
  let (f, w) ← (sim ρ 𝒜 i).serve (shut U) w
  pure (decide (event f w))
end Moulin.Engine
