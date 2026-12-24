import Gyre.Async.Statement.Circuit.Base
/-! The verifier of this folder is that of `Common`. -/
namespace Gyre.Async.Arith
open Common Classical

theorem verify_common (H : Bytes → Out) (rho : Rho) (A : Mat) (t : Vec 6 Fq) (f : Forgery) : ∃ p : Prop,
    Common.verify (M := Common.Prog Bytes fun _ => Out) (fun x => pure (H x)) ⟨rho, A, Common.high t⟩ f.msg ⟨f.ct, f.z, f.h⟩ =
      pure p ∧ verify (fun x => pure (H x)) rho A t f = pure (decide p) := by
  have e (i) : ((Common.high t i).val : Fq) = (high (t i) : Fq) := by
    have := (Standards.Fips204.Power2Round_range (t i)).1
    exact congrArg _ (Nat.mod_eq_of_lt (show (Standards.Fips204.Power2Round (t i)).1.toNat < 1024 by omega))
  refine ⟨_, rfl, ?_⟩
  have k : PK.encode ⟨rho, A, Common.high t⟩ = pkEncode rho t := rfl
  have u : Common.useHint = useHint := rfl
  have a (z) : Common.Mat.app A z = Mat.app A z := rfl
  have n (z : Vec 5 Fq) : size (centred z) = infNorm z := rfl
  have s (o) (v : Vec 6 Fq) : Common.scale (Common.sampleInBall o) v = scale (sampleInBall o) v := by
    have c : (fun k => ((Common.sampleInBall o k : ℤ) : Fq)) = sampleInBall o := by
      unfold Common.sampleInBall sampleInBall; with_reducible rfl
    funext i; rw [Common.scale, c]; rfl
  simp only [e, k, u, a, n, s, verify, recompute, bind, pure, Coin.Prog.bind]

end Gyre.Async.Arith
