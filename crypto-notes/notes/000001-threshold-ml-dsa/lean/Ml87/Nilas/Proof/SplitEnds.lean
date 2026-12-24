import Ml87.Nilas.Proof.SplitGames
import Ml87.Nilas.Proof.Runs
import Ml87.Common.Tools.Verify
-- A copy of `Nilas.Proof.SplitEnds` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The last tests of the game at fixed oracles -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans)

/-- The point of a signature. -/
def pointOf (k : PK) (s : Sig) : Vec 8 (ZMod 16) := w1At k s (γ (.h s.ct))
def digestOf (k : PK) (m : Bytes) : Bytes := take 64 (γ (.h (take 64 (γ (.h k.encode)) ++ m)))
/-- The test of FIPS 204's verifier. -/
def Valid (k : PK) (m : Bytes) (s : Sig) : Prop :=
  (size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (γ (.h (digestOf γ k m ++ w1Encode (pointOf γ k s))))) ∧ weight s.h ≤ 75
theorem fixed_accepts (k m s) : fixed γ (accepts hashH 75 k m s) = .pure (Valid γ k m s) := rfl
/-- The certified vouch. -/
def vouchOf (a : Rho × Mat) (out : Output I) : Vouch := ⟨γ (.list out.L), out.c.S, out.c.pk a, out.c.terms⟩
def pointsOf (a : Rho × Mat) (out : Output I) : List (Vec 8 (ZMod 16)) := out.sigs.map (pointOf γ (out.c.pk a))
/-- The chance that the verifier passes. -/
def passes (a : Rho × Mat) (out : Output I) : ℝ≥0∞ := fixed γ (verifier P I a out) True
/-- What the verifier tests beside the vouches. -/
structure Formed (a : Rho × Mat) (out : Output I) : Prop where
  (ok : out.L.Ok) (t : out.L.t = P.T) (length : out.c.S.length = P.T) (places : ∀ j ∈ out.c.S, j ≤ out.L.n)
  (vouches : out.c.vouches.length = P.T)
  (dates : out.c.terms.notBefore ≤ out.c.terms.notAfter ∧ out.c.terms.notAfter ≤ out.L.last)
  (sigs : ∀ s ∈ out.sigs, Valid γ (out.c.pk a) (formatted out.ctx out.M) s)
variable {a : Rho × Mat} {out : Output I}
theorem passes_le {j σ k} (hm : (j, σ) ∈ out.c.S.zip out.c.vouches) (hk : out.L.key j = some k) : passes γ a out ≤
    fixed γ (onH P I (I.verify k (formatted vouchContext (vouchOf γ a out).bytes) σ)) True := by
  rw [passes, ← mean_ind_true, verifier]
  split_ifs
  · simp only [G, fixed_seq, fixed_call, PMF.pure_bind, fixed_mapM_pure γ (fixed_accepts γ _ _), fixed_pure, mean_bind, mean_pure]
    refine (mean_mono _ fun vs _ => ind_mono fun h => h.1.2.2.2.2.2.2).trans ((all_le_one γ hm).trans_eq ?_)
    simp only [hk]; rfl
  · simp [fixed_pure, ind]
theorem mean_passes (C : Prop) : mean (fixed γ (verifier P I a out)) (fun ok => ind (ok ∧ C)) = passes γ a out * ind C := by
  simp only [ind_and, mean_mul_const, mean_ind_true, passes]
theorem fixed_wins (g : State P I) : fixed γ (Verified.wins P I a out g) True =
    passes γ a out * ind (out.sigs.Nodup ∧ ∃ p, Winner out g (vouchOf γ a out) p) := by
  rw [← mean_ind_true, ← mean_passes]
  simp only [Verified.wins, G, fixed_seq, fixed_call, PMF.pure_bind, fixed_pure, mean_bind, mean_pure]
  refine congrArg _ (funext fun ok => ind_congr (and_congr_right' (and_congr_right' ?_)))
  exact ⟨fun ⟨j, hj, p, k, h⟩ => ⟨p, j, hj, k, h⟩, fun ⟨p, j, hj, k, h⟩ => ⟨j, hj, p, k, h⟩⟩
end Nilas.Split
