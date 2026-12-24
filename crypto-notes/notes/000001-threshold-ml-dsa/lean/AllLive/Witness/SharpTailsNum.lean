import AllLive.Witness.SharpData
import AllLive.Witness.SharpTables
/-! # The checks of the envelopes, in fixed point -/
namespace AllLive.Witness

/-- The scale of the fixed point. -/
def S60 : ℕ := 2 ^ 60
/-- The table of the row, with `K` copies of its first entry in front and `K` zeros behind. -/
def extL (K : ℕ) : List ℕ := List.replicate K (stock3of5Table.getD 0 0) ++ stock3of5Table ++ List.replicate K 0
def dotT : List ℕ → List ℕ → ℕ
  | a :: l, b :: k => force (a * b) fun x => force (dotT l k) fun y => x + y
  | _, _ => 0
def convs (ker : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, l => force (dotT l ker) fun x => x :: convs ker n l.tail
/-- The kernel of masses, mirrored. -/
def kerOf (m : List ℕ) : List ℕ := m.reverse ++ m
/-- Upper bounds on `|F_i|` for the grid points `i < 401`: `F = g M / p - 1`, where `M` lies between the sum over cells and
that sum plus what the cells miss. -/
def fBounds (K : ℕ) (m : List ℕ) (clo : ℚ) (gs : List (ℕ × ℕ)) (plo phi : ℚ) : List ℚ :=
  let miss : ℚ := 1 - clo * 2 * ((m.foldr (· + ·) 0 : ℕ) / S60)
  List.zipWith (fun (c : ℕ) (g : ℕ × ℕ) => let lo : ℚ := clo * c / (S60 * 2 ^ 63)
      max ((g.2 : ℚ) / S60 * (lo + miss) / plo - 1) (1 - (g.1 : ℚ) / S60 * lo / phi))
    (convs (kerOf m) 401 ((extL K).drop 1)) gs
def need (i : ℕ) : ℕ := max (i - 199) (199 - i)
/-- Each interval of the grid meets the envelope at its need, with room for the curvature `M` and the envelopes' gap. -/
def envOk (a : List ℚ) (D : List ℕ) (M : ℚ) : Bool :=
  (List.range 395).all fun j => let i := j + 2
    max (a.getD i 0) (a.getD (i + 1) 0) + M / 3200 + 3 / 10 ^ 10 ≤ (D.getD (need i) (10 ^ 7) : ℚ) / 10 ^ 7
def B0 : ℚ := 715 / 10 ^ 4
def plo : ℚ := 621112144 / 10 ^ 9
def phi : ℚ := 621112146 / 10 ^ 9
/-- For one of three summands: the exponentials at the grid, the masses of cells and the check. -/
def gs1 : List (ℕ × ℕ) := geoTab S60 (-10 * B0 + B0 ^ 2 / 6) (B0 / 20) 30 401
def m1 : List ℕ := massTab S60 (3 / 1600) 30 120
def c1 : ℚ := 2443012 / 10 ^ 8
def a1 : List ℚ := fBounds 120 m1 c1 gs1 plo phi
/-- For two of three summands. -/
def gs2 : List (ℕ × ℕ) := geoTab S60 (-10 * B0 + B0 ^ 2 / 3) (B0 / 20) 30 401
def m2 : List ℕ := massTab S60 (3 / 800) 30 80
def c2 : ℚ := 3454941 / 10 ^ 8
def a2 : List ℚ := fBounds 80 m2 c2 gs2 plo phi
/-- With no smoothing: the exponentials `e^(B θ + B²/2)` at `θ = (n - 5)/20 - 10`, and the entries that the envelopes
read on the cell that starts there. -/
def gs3 : List (ℕ × ℕ) := geoTab S60 (-(41 / 4) * B0 + B0 ^ 2 / 2) (B0 / 20) 30 412
def entZ (i : ℤ) : ℚ := (stock3of5Table.getD (min i.toNat 401) 0 : ℚ) / 2 ^ 63
def vmax (i : ℤ) : ℚ := max (entZ i) (max (entZ (i + 1)) (entZ (i + 2)))
def vmin (i : ℤ) : ℚ := min (entZ i) (min (entZ (i + 1)) (entZ (i + 2)))
def rawBounds : List ℚ := (List.range 410).map fun n : ℕ =>
  let i : ℤ := (n : ℤ) - 5; let lo := (gs3.getD n 0).1; let hi := (gs3.getD (n + 1) 0).2
  max (vmax i * hi / S60 / plo - 1) (1 - vmin i * lo / S60 / phi)
def rawTop : Bool := (List.range 405).all fun j => let n : ℕ := j + 3
  vmax ((n : ℤ) - 5) * (gs3.getD (n + 1) 0).2 / S60 / plo ≤ 1027 / 1000
def need3 (i : ℕ) : ℕ := max (i - 198) (198 - i)
def rawOk : Bool := (List.range 396).all fun j => let i := j + 1
  rawBounds.getD (i + 5) 0 + 3 / 10 ^ 10 ≤ (env3.getD (need3 i) (10 ^ 7) : ℚ) / 10 ^ 7
set_option maxHeartbeats 2000000 in
theorem env1_ok : envOk a1 env1 2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem env2_ok : envOk a2 env2 (38 / 10) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem raw_ok : rawOk = true ∧ rawTop = true := by decide +kernel
theorem sorted_ok : ∀ D ∈ [env1, env2, env3], D.length = 198 ∧ ∀ i < 198, D.getD i (10 ^ 7) ≤ D.getD (i + 1) (10 ^ 7) := by
  decide +kernel
theorem variation_ok : ∑ j ∈ Finset.range 401, |entZ ((j + 1 : ℕ) : ℤ) - entZ (j : ℕ)| ≤ 134 / 100 := by decide +kernel
end AllLive.Witness
