import Ml87.Nilas.Proof.UHandsPlan
-- A copy of `Nilas.Proof.UHandsOn` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: moves of run `u`, the common part -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths}
  {γ : (z : All P I) → All.Ans P I z} {α β : Type}

theorem manyHost_hash (s y) (t : Signers P) : manyHost P U W s (.hash y) t = (·, t) <$> ShortLived.look t.2.table y := by
  simp only [manyHost, Many.simHost, Functor.map_map]
theorem manyHostL_hash (s y) (t : Signers P) : manyHostL P U W s (.hash y) t = (·, t) <$> ShortLived.look t.2.table y := by
  simp only [manyHostL, Many.simHostL, Functor.map_map]
theorem stepAt_eq (J pick start s x) (e : Desk P I U × Signers P) :
    fixed γ (stepAt P I U W J pick start s x e) =
      (runAt (manyHost P U W s) γ (host P I J pick start x e.1) e.2).map fun r => (r.1.1, r.1.2, r.2) :=
  fixed_map ..
theorem stepAtL_eq (J pick start s x) (e : Desk P I U × Signers P) :
    fixed γ (stepAtL P I U W J pick start s x e) =
      (runAt (manyHostL P U W s) γ (host P I J pick start x e.1) e.2).map fun r => (r.1.1, r.1.2, r.2) :=
  fixed_map ..
variable (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P))
theorem runAt_plain (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) (J : Set (Handle P U)) (x : Move P I)
    (d : Desk P I U) (t : Signers P) : runAt mh γ (plain P I J x d) t =
      (leftAt (tableOf γ t.2.table) J (boxHost P I U x d.s) d.b).map fun y => ((y.1.1, d.after y.1.2 y.2), t) := by
  rw [plain, runAt_map, runAt_boxed γ hh, PMF.map_comp]; rfl
end Nilas.U.Hands
