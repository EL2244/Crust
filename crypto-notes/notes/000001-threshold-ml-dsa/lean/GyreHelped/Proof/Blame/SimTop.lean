import GyreHelped.Proof.Blame.SimLift
import GyreHelped.Proof.Blame.SimFree
import GyreHelped.Proof.Blame.SimBatch
import GyreHelped.Proof.Blame.SimPrep
import GyreHelped.Proof.Blame.SimInv
/-! # Public blame, simulation: the true run with opened rows against the reduction's engine

Each ask's shared step (`StepOK1`) gives, with `Layer.lawWith_kernel`, that the true run with opened rows and the run of
`hEngine` agree in law on every test that reads only what `kappa1` keeps. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Kernel
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- **The shared step at every ask**, given the three asks that send. -/
theorem stepOK1_all (hN : N < q) (hT : Γ.C.card < Γ.T)
    (h1 : ∀ z : State N r × (Hidden × Opened), InvH Γ sh s₁ z → ∀ b a j B, z.1[b]? = some B →
      BatchOK1 H expandA Γ sh s₁ (.inr (.first b a j)) z b B)
    (h2 : ∀ z : State N r × (Hidden × Opened), InvH Γ sh s₁ z → ∀ b a i s₁' B, z.1[b]? = some B →
      BatchOK1 H expandA Γ sh s₁ (.inr (.second b a i s₁')) z b B)
    (h3 : ∀ z : State N r × (Hidden × Opened), InvH Γ sh s₁ z → ∀ b a i s₂ s₃ B, z.1[b]? = some B →
      BatchOK1 H expandA Γ sh s₁ (.inr (.third b a i s₂ s₃)) z b B)
    (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) (hz : InvH Γ sh s₁ z) :
    StepOK1 H expandA Γ sh s₁ x z := by
  rcases x with y | x
  · exact stepOK_inl H expandA Γ sh s₁ y z
  cases x with
  | batch S honest sg co => exact stepOK1_batch H expandA Γ sh s₁ hN hT S honest sg co z
  | prepare b d sg co =>
    exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb =>
      batchOK1_prepare H expandA Γ sh s₁ hN hT z hb (hz.1 b B hb).card d sg co
  | request b β => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => batchOK_request H expandA Γ sh s₁ z hb β
  | bind b j β => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => batchOK_bind H expandA Γ sh s₁ z hb j β
  | start b a β => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => batchOK_start H expandA Γ sh s₁ z hb a β
  | first b a j => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => h1 z hz b a j B hb
  | second b a i s₁' => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => h2 z hz b a i s₁' B hb
  | third b a i s₂ s₃ => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => h3 z hz b a i s₂ s₃ B hb
  | fourth b a i s₄ => exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => batchOK_fourth H expandA Γ sh s₁ z hb a i s₄
  | deliver b a row j m =>
    exact stepOK_of_at H expandA Γ sh s₁ rfl z fun B hb => batchOK_deliver H expandA Γ sh s₁ z hb a row j m

theorem kappa1_nil : kappa1 Γ sh (([] : State N r), ((0 : Hidden), (fun _ _ => none : Opened))) =
    PMF.pure ([], (0, fun _ _ => none)) := by
  simp only [kappa1, List.zipIdx_nil, List.mapM_nil]
  exact PMF.pure_map _ _

/-- **The true run with opened rows and `hEngine`'s run agree** on every test that `kappa1` leaves unchanged. -/
theorem mean_open_eq_h {α : Type} (hT : Γ.C.card < Γ.T)
    (hall : ∀ (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)), InvH Γ sh s₁ z →
      StepOK1 H expandA Γ sh s₁ x z)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α)
    (F : α × (State N r × (Hidden × Opened)) → ℝ≥0∞)
    (hF : ∀ z, ∀ w ∈ (kappa1 Γ sh z).support, ∀ a, F (a, w) = F (a, z)) :
    mean (law (runOpen H expandA Γ sh s₁ p)) F = mean (law (runH H expandA Γ sh s₁ p)) F := by
  have e := Layer.mean_lawWith_kernel (kappa1 Γ sh) (InvH Γ sh s₁) (fun x z hz => hostH_invH H expandA hT x z hz)
    (fun x z hz => hall x z hz) p (invH_nil Γ sh s₁) F
  rw [kappa1_nil, mean_pure] at e
  rw [law_runOpen, e]
  have eh : law (runH H expandA Γ sh s₁ p) = lawWith (hostH H expandA Γ sh s₁) p ([], (0, fun _ _ => none)) :=
    Layer.law_serve (parties (fun y => call y) Γ (hEngine Γ Γ.a.2 sh s₁)) p ([], (0, fun _ _ => none))
  rw [eh]
  refine mean_congr _ fun r _ => ?_
  obtain ⟨a, z'⟩ := r
  show mean (kappa1 Γ sh z') (fun s => F (a, s)) = F (a, z')
  calc mean (kappa1 Γ sh z') (fun s => F (a, s)) = mean (kappa1 Γ sh z') (fun _ => F (a, z')) :=
        mean_congr _ fun w hw => hF z' w hw a
    _ = F (a, z') := mean_const _ _
end Kernel

end GyreHelped.Blame
