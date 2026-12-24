import Sylvanite.Proof.Math.Quantum.KeyGenOmu
import Sylvanite.Proof.Math.Quantum.ThinMore
import Sylvanite.Proof.Math.Quantum.G9Glue
import Sylvanite.Proof.Math.Quantum.KeyGenAfter
import Sylvanite.Proof.Math.Cost.LowerBridge
/-! The tables of the typed reduction as one table of strings. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Bridge
open Sylvanite.Comp hiding pure

namespace Quantum.Local
variable {Q Q₁ Q₂ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} (S : Local R R₁ R₂)
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- A classical program over the first oracle that keeps the second in a table. -/
noncomputable def inner (c : Comp Q R α) (L : Log Q₂ R₂) : Comp Q₁ R₁ α :=
  Prod.fst <$> (c.subst S.link).sim (keepL (ro (unif R₂))) L

theorem mean_inner (c : Comp Q R α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L H₁) :
    Mean (fun H₂ => Ex (c.eval (S.Φ H₁ (L.overlay H₂))) g) (Ex ((S.inner c L).eval H₁) g) := by
  classical
  rw [inner, eval_map, eval_keepL]
  exact (mean_out _ hg L).congr fun H₂ => by
    rw [eval_fixL', eval_subst_of _ _ _ (S.link_eval _ _)]

theorem out_inner [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] (c : Comp Q R α)
    (L₁ L₂) : Sylvanite.out (unif R₁) (S.inner c L₂) L₁ =
      ((c.subst S.link).run (prodH (ro (unif R₁)) (ro (unif R₂))) (L₁, L₂)).map Prod.fst := by
  rw [Sylvanite.out, inner, run_map, run_keepL, PMF.map_comp, PMF.map_comp]; rfl

end Quantum.Local

namespace Seeding
variable {S : Suite} (Z : Seeding S) {Bq A : Type}

variable (Bq A) in
/-- The typed function made of the outer oracle, the client proof's and the forger's own. -/
def joinZ (H₂ : ∀ q, S.R q) (Hc : ∀ q, S.cl.R q) (Hk : ∀ q, Z.BR Bq A q) : ∀ q, Z.R q :=
  fun q => (Z.keyEmb Bq A).join (pull (joinH Hc H₂)) Hk (.inr q)

/-- The client proof's queries among the typed ones. -/
def clEmb (S : Suite) : Emb S.cl.R S.R where
  dec | .inr (.inl q) => some ⟨q, .refl _⟩ | _ => none
  inj := by
    rintro (q | q | q) (q' | q' | q') a a' h h' e <;> cases h <;> cases h'; cases e; rfl

theorem pull_joinH (Hc : ∀ q, S.cl.R q) (H : ∀ q, S.R q) :
    pull (joinH Hc H) = (clEmb S).join Hc H := by
  funext q; rcases q with q | q | q <;> rfl

theorem joined_cl (L : S.Logs) : (clEmb S).Joined [] (G9.join L) (G9.join (L.1, [], L.2.2)) := by
  have a := fun L : S.Logs => G9.join_split L
  have h1 : ∀ (L : S.Logs) q, (G9.join L).get (.inl q) = L.1.get q := fun L q => by
    rw [← Log.get_left]; exact congrArg (fun x : S.Logs => x.1.get q) (a L)
  have h2 : ∀ (L : S.Logs) q, (G9.join L).get (.inr (.inl q)) = L.2.1.get q := fun L q => by
    rw [← Log.get_right, ← Log.get_left]; exact congrArg (fun x : S.Logs => x.2.1.get q) (a L)
  have h3 : ∀ (L : S.Logs) q, (G9.join L).get (.inr (.inr q)) = L.2.2.get q := fun L q => by
    rw [← Log.get_right, ← Log.get_right]; exact congrArg (fun x : S.Logs => x.2.2.get q) (a L)
  rintro (q | q | q)
  · exact (h1 ..).trans (h1 L q).symm
  · exact h2 ..
  · exact (h3 ..).trans (h3 L q).symm

theorem right_joinTab (k : S.Pub) (L : S.Logs) (d) :
    Log.right (joinTab (Bq := Bq) (A := A) (G9.join (L.1, [], L.2.2)) (kidTab k.pk k.π k.kid d)) =
      Z.setTab k L d := by
  unfold joinTab setTab
  generalize List.filter _ _ = l
  refine congrArg (fun x => _ :: _ :: _ :: x) ?_
  induction l with
  | nil => rfl
  | cons e l ih => exact congrArg _ ih

variable [DecidableEq Bq] [Fintype A] [Nonempty A] [DecidableEq (Bq ⊕ Z.Q)]
  [∀ q, Fintype (Z.BR Bq A q)] [∀ q, Nonempty (Z.BR Bq A q)] (β : Bridge Bq A Z.Q Z.R)

/-- Three independent tables make one typed table. -/
theorem mean_tables_from {α} (Lr : Log _ β.SideR) (c : Comp Bq (RB Bq A) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (k : S.Pub)
    (L : S.Logs) {a : ℝ≥0∞} {v₁ : (∀ q, S.R q) → ℝ≥0∞}
    {v₃ : (∀ q, S.R q) → (∀ q, S.cl.R q) → Z.Sd × Z.Sd → ℝ≥0∞}
    {v₄ : (∀ q, S.R q) → (∀ q, S.cl.R q) → Z.Sd × Z.Sd → (∀ q, Z.BR Bq A q) → ℝ≥0∞} (h₁ : Mean (R := S.R) v₁ a)
    (h₂ : ∀ H₂, Mean (R := S.cl.R) (fun Hc => Ex Z.twoSd (v₃ H₂ Hc)) (v₁ H₂))
    (h₃ : ∀ H₂ Hc d, Mean (R := Z.BR Bq A) (v₄ H₂ Hc d) (v₃ H₂ Hc d))
    (h₄ : ∀ H₂ Hc d Hk, Mean (fun Hr => Ex (c.eval (β.toLocal.Φ
      (Z.joinZ Bq A ((G9.join L).overlay H₂) Hc ((kidTab k.pk k.π k.kid d).overlay Hk))
        (Lr.overlay Hr))) g)
      (v₄ H₂ Hc d Hk)) :
    a = Ex Z.twoSd fun d => Ex (out (unif _) (β.toLocal.inner c Lr) (Z.setTab k L d)) g := by
  obtain rfl : ‹DecidableEq (Bq ⊕ Z.Q)› = instDecidableEqSum := Subsingleton.elim _ _
  let c₂ := β.toLocal.inner c Lr
  let c₃ : Comp (Bq ⊕ Z.Q) (Z.BR Bq A) α := liftR c₂
  let c₄ := fun d => (Z.keyEmb Bq A).keep.inner c₃ (kidTab k.pk k.π k.kid d)
  let c₅ := (clEmb S).drop.inner (coin Z.twoSd >>= c₄) []
  have e₃ : ∀ H₂ Hc d, v₃ H₂ Hc d =
      Ex ((c₄ d).eval ((clEmb S).join Hc ((G9.join L).overlay H₂))) g := fun H₂ Hc d =>
    (h₃ H₂ Hc d).unique (((Z.keyEmb Bq A).keep.mean_inner c₃ hg _ _).congr fun Hk => by
      rw [(h₄ H₂ Hc d Hk).unique (β.toLocal.mean_inner c hg Lr _), ← pull_joinH]
      exact congrArg (Ex · g) (eval_subst_of _ _ _ (fun _ => rfl) _))
  have e₁ : ∀ H₂, v₁ H₂ = Ex (c₅.eval ((G9.join L).overlay H₂)) g := fun H₂ =>
    (h₂ H₂).unique (((clEmb S).drop.mean_inner _ hg [] _).congr fun Hc => by
      rw [eval_bind, eval_coin, ex_bind]
      exact ex_congr _ fun d _ => (e₃ H₂ Hc d).symm)
  rw [h₁.unique ((mean_out c₅ hg _).congr fun H => (e₁ H).symm), Local.out_inner,
    (clEmb S).drop_law' _ (joined_cl L)]
  refine (congrArg (Ex · g) (out_sample ..)).trans <| (ex_bind ..).trans (ex_congr _ fun d _ => congrArg (Ex · g) ?_)
  refine ((Local.out_inner _ c₃ _ _).trans ((Z.keyEmb Bq A).keep_law' _
    (joined_joinTab _ k.pk k.π k.kid d))).trans ?_
  rw [← Z.right_joinTab (Bq := Bq) (A := A)]
  have sp := congrArg (PMF.map Prod.fst) (run_ro_split (unif (Z.BR Bq A)) c₃
    (joinTab (G9.join (L.1, [], L.2.2)) (kidTab k.pk k.π k.kid d)))
  rw [PMF.map_comp, run_liftR, PMF.map_comp] at sp
  refine sp.trans ?_
  rw [show (fun q => unif (Z.BR Bq A) (.inr q)) = unif Z.R from funext fun q => by
    unfold unif; congr 1; exact Subsingleton.elim _ _]
  rfl

end Seeding
end Sylvanite
