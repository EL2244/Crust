import Fips204.Proof.Interface
/-! # Each algorithm reads H only at the points that it names

If two pairs of functions agree on G and on H at those points, the algorithm gives one value under both. The points may depend
on earlier reads, which then agree too. -/
namespace Fips204
variable {p : Params} {X X' : Xof} {b : Bound} {α : Type}

theorem h_congr {y : Bytes} (e : X.H y = X'.H y) (n : ℕ) : X.h y n = X'.h y n := by simp only [Xof.h, e]

theorem sampleInBall_congr {y : Bytes} (e : X.H y = X'.H y) : sampleInBall p X b y = sampleInBall p X' b y := by
  simp only [sampleInBall, h_congr e]

theorem rejBoundedPoly_congr {y : Bytes} (e : X.H y = X'.H y) : rejBoundedPoly p X b y = rejBoundedPoly p X' b y := by
  simp only [rejBoundedPoly, h_congr e]

theorem expandA_congr (e : X.G = X'.G) (rho : Bytes) : expandA p X b rho = expandA p X' b rho := by
  simp only [expandA, rejNTTPoly, e]

/-- The points of ExpandS at rho. -/
def expandSPoints (p : Params) (rho : Bytes) : List Bytes := (List.range (p.k + p.l)).map fun r => rho ++ integerToBytes r 2
theorem expandS_congr {rho : Bytes} (e : ∀ y ∈ expandSPoints p rho, X.H y = X'.H y) :
    expandS p X b rho = expandS p X' b rho := by
  have g (r : ℕ) (hr : r < p.k + p.l) : X.H (rho ++ integerToBytes r 2) = X'.H (rho ++ integerToBytes r 2) :=
    e _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
  have e1 : (every fun r : Fin p.l => rejBoundedPoly p X b (rho ++ integerToBytes r 2)) =
      every fun r : Fin p.l => rejBoundedPoly p X' b (rho ++ integerToBytes r 2) :=
    congrArg every (funext fun r => rejBoundedPoly_congr (g r (by omega)))
  have e2 : (every fun r : Fin p.k => rejBoundedPoly p X b (rho ++ integerToBytes (r + p.l) 2)) =
      every fun r : Fin p.k => rejBoundedPoly p X' b (rho ++ integerToBytes (r + p.l) 2) :=
    congrArg every (funext fun r => rejBoundedPoly_congr (g _ (by omega)))
  simp only [expandS, e1, e2]

/-- The points of ExpandMask at rho and mu. -/
def maskPoints (p : Params) (rho : Bytes) (mu : ℕ) : List Bytes := (List.range p.l).map fun r => rho ++ integerToBytes (mu + r) 2
theorem expandMask_congr {rho : Bytes} {mu : ℕ} (e : ∀ y ∈ maskPoints p rho mu, X.H y = X'.H y) :
    expandMask p X rho mu = expandMask p X' rho mu := by
  have g : ∀ (r : Fin p.l) (n : ℕ), X.h (rho ++ integerToBytes (mu + r) 2) n = X'.h (rho ++ integerToBytes (mu + r) 2) n :=
    fun r => h_congr (e _ (List.mem_map.2 ⟨r, List.mem_range.2 r.isLt, rfl⟩))
  simp only [expandMask, g]

end Fips204
