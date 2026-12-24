import LowerBounds.Aggregate.Statement.MLDSA
/-! # The signer of the statement is the stock signer of `Common`

For each fixed function `H` in place of the hash, one attempt of `Common.Stock.attempt` has the distribution of `respond` on a
uniform nonce, and the value that `Common.recompute` gives is `point`. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Common

/-- A signature in the form of `Common`. -/
def Signature.toSig (σ : Signature) : Sig := ⟨List.ofFn σ.ct, σ.z, σ.h⟩
/-- The first 48 bytes of an answer. -/
def first48 (o : Out) : Seed := fun i => o (i.castLE (by norm_num))
/-- A fixed function in place of the hash. -/
def still (H : Bytes → Out) : Bytes → Prog Empty (fun _ => Unit) Out := fun x => pure (H x)

theorem take48 (o : Out) : take 48 o = List.ofFn (first48 o) := by
  refine List.ext_getElem (by rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => ?_
  simp only [take, List.getElem_take, List.getElem_ofFn, first48]; rfl

theorem attempt_eq (H : Bytes → Out) (k : Key) (hk : k.ball = fun c => H (List.ofFn c)) (mu : Bytes) :
    fixed (fun _ => ()) (Stock.attempt (still H) 55 k.A k.s mu) =
      (unif Nonce).map fun y => (signer.attempt k (fun w => first48 (H (mu ++ w1Encode w))) y).map Signature.toSig := by
  have e : ∀ y : Nonce, (signer.attempt k (fun w => first48 (H (mu ++ w1Encode w))) y).map Signature.toSig =
      (respond k y (first48 (H (mu ++ w1Encode (commit k y))))).map Signature.toSig := fun y => by
    simp only [Signer.attempt, signer]
  simp only [e]
  show (boxInt 5 (-524287) 1048575).bind _ = _
  rw [boxInt, show ∀ {α β : Type} (f : α → β) (p : PMF α), f <$> p = p.map f from fun _ _ => rfl, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  refine congrArg PMF.pure ?_
  simp only [respond, hk, ← take48, commit, Nonce.val, Key.t, apply_ite (Option.map Signature.toSig), Option.map_some,
    Option.map_none, Signature.toSig]

theorem recompute_eq (H : Bytes → Out) (rho : Rho) (p : Pub) (hp : p.ball = fun c => H (List.ofFn c)) (m : Bytes)
    (σ : Signature) : (fun r => r.2.1) <$> recompute (still H) ⟨rho, p.A, p.t1⟩ m σ.toSig = pure (point p σ) := by
  refine congrArg Prog.ret (funext fun i => ?_)
  simp only [point, hp, Signature.toSig]
  rfl
end LowerBounds.Aggregate.MLDSA
