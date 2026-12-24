import GyreHelped.Proof.Blame.SimKappa
import GyreHelped.Proof.Blame.SimBad0
import GyreHelped.Proof.Blame.SimAff
import GyreHelped.Proof.Layer.Kernel
/-! # Public blame, simulation: each step of the true run with opened rows against the reduction's engine

`StepOK1 x z`: from a state `z` of `hEngine`'s run, drawing the true hidden values with `kappa1` and taking the step `x` of
`oEngine`'s run gives the joint law of the step of `hEngine`'s run with the true hidden values drawn after it. Then the two
runs agree in law on every test of what `kappa1` keeps (`Layer.lawWith_kernel`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- The host of `hEngine`'s run, as a law. -/
def hostH (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) :
    PMF (Two (W H expandA).R Ask.Reply x × (State N r × (Hidden × Opened))) :=
  law (parties (fun y => call y) Γ (hEngine Γ Γ.a.2 sh s₁) x z)

/-- `hEngine`'s run. -/
def runH {α : Type} (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    (W H expandA).Prog (α × (State N r × (Hidden × Opened))) :=
  p.serve (parties (fun y => call y) Γ (hEngine Γ Γ.a.2 sh s₁)) ([], (0, fun _ _ => none))

/-- **The shared step.** -/
def StepOK1 (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) : Prop :=
  (kappa1 Γ sh z).bind (hostO H expandA Γ sh s₁ x) =
    (hostH H expandA Γ sh s₁ x z).bind fun r => (kappa1 Γ sh r.2).map (r.1, ·)
end Step


section Pick
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The other batches' true hidden values, with batch `b` left as it is. -/
def restK (b : ℕ) (z : State N r × (Hidden × Opened)) : PMF (State N r) :=
  z.1.zipIdx.mapM fun p => if p.2 = b then PMF.pure p.1 else kBat Γ sh p.1 fun a => z.2.1 (p.2, a)

theorem zipIdx_getElem {α : Type} (l : List α) (n k : ℕ) (h : k < (l.zipIdx n).length) :
    (l.zipIdx n)[k] = (l[k]'(by simpa using h), n + k) := by
  simp [List.getElem_zipIdx]

theorem mapM_length {α β : Type} {f : α → PMF β} {l : List α} : ∀ l' ∈ (l.mapM f).support, l'.length = l.length :=
  fun l' h => (mapM_forall₂ (R := fun _ _ => True) (fun _ _ _ => trivial) l l' h).length_eq.symm

theorem mapM_congr' {α β : Type} {f g : α → PMF β} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Layer.mapM_cons', Layer.mapM_cons', h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **Batch `b`'s true hidden values may be drawn first.** -/
theorem kappa1_pick (z : State N r × (Hidden × Opened)) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B) :
    kappa1 Γ sh z = (kBat Γ sh B fun a => z.2.1 (b, a)).bind fun B' =>
      (restK Γ sh b z).map fun st => (st.set b B', z.2) := by
  have hbl : b < z.1.zipIdx.length := by simpa using (List.getElem?_eq_some_iff.1 hb).1
  have hB : z.1.zipIdx[b] = (B, b) := by
    rw [zipIdx_getElem]; simp only [zero_add, Prod.mk.injEq, and_true]
    exact (List.getElem?_eq_some_iff.1 hb).2
  unfold kappa1 restK
  rw [Layer.mapM_pick _ _ b hbl, Layer.mapM_pick _ _ b hbl, hB]
  simp only [if_true, PMF.pure_bind]
  rw [PMF.map_bind]
  congr 1; funext B'
  have ht : ∀ p ∈ z.1.zipIdx.take b, p.2 ≠ b := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_take, zipIdx_getElem]; simp only [zero_add]
    simp only [List.length_take] at hk; omega
  have hd : ∀ p ∈ z.1.zipIdx.drop (b + 1), p.2 ≠ b := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_drop, zipIdx_getElem]; simp only [zero_add]; omega
  rw [mapM_congr' (l := z.1.zipIdx.take b) fun p hp => if_neg (ht p hp),
    mapM_congr' (l := z.1.zipIdx.drop (b + 1)) fun p hp => if_neg (hd p hp)]
  rw [PMF.map_bind, PMF.map_bind]
  refine bind_congr_supp _ fun xs hxs => ?_
  have hl : xs.length = b := by
    rw [mapM_length xs hxs, List.length_take]; simpa using (List.getElem?_eq_some_iff.1 hb).1.le
  rw [PMF.map_comp, PMF.map_comp]
  congr 1; funext ys
  simp only [Function.comp]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero]
end Pick

section Lift
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- The rows of batch `b`'s attempts. -/
def rowsOfB (z : State N r × (Hidden × Opened)) (b : ℕ) : ℕ → Row → Vec 6 Fq := fun a => z.2.1 (b, a)

/-- **The shared step at one batch**: `BatchOK1` for an ask that acts on batch `b` alone. -/
def BatchOK1 (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) (b : ℕ) (B : Batch N r) : Prop :=
  (kBat Γ sh B (rowsOfB z b)).bind (fun B' => (hostO H expandA Γ sh s₁ x (z.1.set b B', z.2)).map
      fun q => (q.1, (q.2.1[b]?.getD B', q.2.2))) =
    (hostH H expandA Γ sh s₁ x z).bind fun q => (kBat Γ sh (q.2.1[b]?.getD B) (rowsOfB q.2 b)).map fun B'' =>
      (q.1, (B'', q.2.2))

end Lift
end GyreHelped.Blame
