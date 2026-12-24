import LowerBounds.Generic.Proof.Signer
/-! # Proof of the count of the PRF distinguisher's calls -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
variable {S : Signer} {K : Type} (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

/-- The PRF distinguisher calls its oracle at most `Q` times. -/
theorem toPrf_asks (Q : ℕ) (B : Forger ρ E) (hB : Asks ρ E B Q) : (toPrf ρ E B).Calls Sum.isRight Q := by
  have hsim : ∀ pk, (simulation ρ E B pk).Calls (fun _ => true) Q := fun pk => by
    simp only [simulation, simulationWith]
    refine Prog.Calls.sample_bind fun kp => Prog.Calls.sample_bind fun ct => Prog.Calls.sample_bind fun shC => ?_
    refine Prog.Calls.bind_le (a := Q) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) (by simp)
    have := Prog.Calls.serve (o := fun _ => true) (o' := fun _ => true) (k := 1)
      (h := simAnswer ρ E B.corrupt pk kp.1 ct shC)
      (fun x st => (simAnswer_calls ρ E B.corrupt pk kp.1 ct shC x st).mono (by simp))
      (hB (pk, kp.1, ct, fun j => if j ∈ B.corrupt then some (shC j) else none)) (([], fun _ => none))
    simpa using this
  have hv : ∀ {α : Type} (p : Game α), (Prog.via (fun x : Empty => x.elim) p :
      Prog (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => S.Coins) α).Calls Sum.isRight 0 := fun p =>
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => y.elim) (Prog.Calls.none _ 0)).mono (by simp)
  unfold toPrf
  refine Prog.Calls.bind_le (a := 0) (b := Q) (hv _) (fun k => ?_) (by simp)
  refine Prog.Calls.bind_le (a := Q) (b := 0) ?_ (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) (hv _) (fun _ => Prog.Calls.pure _ _) (by simp)) (by simp)
  refine (Prog.Calls.via (o := fun _ => true) (k := 1) (fun msg => ?_) (hsim k.1)).mono (by simp)
  refine Prog.Calls.bind_le (a := 1) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) (by simp)
  simpa using Prog.Calls.call (o := Sum.isRight) (R := Two (fun _ : Empty => Unit) fun _ => S.Coins) (Sum.inr (S.rep k.1 msg))
theorem toPrfAsks_holds : ToPrfAsks := fun _ _ ρ E Q B hB => toPrf_asks ρ E Q B hB
end LowerBounds.Generic
