import GyreHelped.Engine.Proof.Lazy.Plans
import GyreHelped.Engine.Proof.Lazy.Moves
import GyreHelped.Engine.Proof.Circuit.Counts
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Key.Counts
/-! # A signing batch reads the low places of its cell

The plans of a signing batch and of key generation fit (`Fit`). So a step of a plan reads covers at small indexes and deals small
counts, and a process of a signing batch steps alike on two tables that agree on its batch's cell. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common Polynomial
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

theorem fit_groups {S : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (B : ℕ) (A : Mat)
    (τ τ' : ℕ → S) : Fit (batch g pub (B * Circuit.size g.κ) (B * Circuit.shows g.κ) τ τ' (Circuit.groups pub B A τ)) (2 ^ 26) := by
  have h : (Circuit.groups pub B A τ).Asks (B * Circuit.shows g.κ) := Circuit.counts g.κ B pub A τ
  generalize Circuit.groups pub B A τ = c at h ⊢
  generalize B * Circuit.shows g.κ = m at h ⊢
  generalize B * Circuit.size g.κ = n
  exact (fit_batch g pub n m τ τ' h).mono (Nat.pow_le_pow_right two_pos (Nat.le_succ 25))
theorem fit_stop {κ : ℕ} {S α : Type} (n : ℕ) : Fit (.stop : Plan κ S α) n := trivial
attribute [local irreducible] Fit batch in
theorem fit_signPlan (expandA : Rho → Mat) (ω : Table p L) (x : Proc p p.κ) (V : List (Input p.κ)) :
    Fit (x.signPlan expandA ω V) (2 ^ 26) := by
  unfold Proc.signPlan
  split
  · exact fit_groups p.toGeometry _ _ _ _ _
  · exact fit_stop _
theorem fit_rest {S : Type} [AddCommGroup S] [Module Fq S] (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ) (expandA : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d) (τ₂ τ₂' : ℕ → S) (o : Option (Key.Out1 S)) :
    Fit (Key.rest sl N M h levels expandA pub F τ₂ τ₂' o) (2 ^ 25) := by
  cases o with
  | none => trivial
  | some o =>
    intro _ δ ps
    dsimp only
    split_ifs
    · intro pr
      dsimp only
      split_ifs
      · intro pt
        exact Fit.bind (m := 0) (fit_batch (Key.geo M h) pub _ _ τ₂ τ₂' (Key.counts.2.2.1 pub L sl N _ _ τ₂)) fun _ => trivial
      · trivial
    · trivial
theorem fit_keyPlan (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (V : List (Input 1)) :
    Fit (x.keyPlan expandA sl ω V) (2 ^ 26) := by
  unfold Proc.keyPlan
  split
  · rename_i j _
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    exact Fit.mono (m := 2 ^ 25 + 2 ^ 25) (Fit.bind (n := 2 ^ 25) (m := 2 ^ 25)
      (fit_batch (Key.geo p.M p.h) (pubAt j) _ _ _ _ (Key.counts.1 (pubAt j) _)) (fit_rest sl _ _ _ _ expandA (pubAt j) _ _ _))
      (by omega)
  · trivial

/-- A step of a plan that fits reads covers below `2^26` and deals counts of at most `2^24`. -/
theorem stepPlan_near {κ : ℕ} {α : Type} (mk : Marks p κ) (j : Fin p.M) {cv cv' : ℕ → ℕ → Fq}
    {sent sent' : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)} {P : Plan κ Fq α} {x : Proc p κ} (hP : Fit P (2 ^ 26))
    (hcv : ∀ k i, i < 2 ^ 26 → cv k i = cv' k i)
    (hs : ∀ k nm (c : Deal.Count), c.random ≤ 2 ^ 24 → c.cover ≤ 2 ^ 24 → sent k nm c = sent' k nm c) (mv : Move p L) (said : Log p) :
    stepPlan (Q := Q) (R := R) mk j cv sent (P.run x.view) mv x said = stepPlan mk j cv' sent' (P.run x.view) mv x said := by
  generalize hc : P.run x.view = c
  unfold stepPlan
  dsimp only
  split
  · rfl
  split
  case h_1 => rw [hs _ _ ⟨_, _⟩ (hP.deals hc).1 (hP.deals hc).2]
  case h_3 =>
    rename_i v k
    have := hP.shows hc
    congr 3
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.getElem_mapIdx]
    rw [List.length_mapIdx] at h1
    rw [hcv _ _ (by omega)]
  all_goals rfl

variable {ω ω' : Table p L} (expandA : Rho → Mat)
theorem signPlan_near {x : Proc p p.κ} {ns : Fin p.M → Nonce p} (h : NearBatch ⟨x.run, x.task, ns⟩ ω ω') (hn : x.nonces = some ns) :
    x.signPlan expandA ω = x.signPlan expandA ω' := by
  have h' : LowDeal x.run (.inl (x.task, ns)) ω ω' := h
  funext V
  unfold Proc.signPlan
  split
  · rename_i j ns' _ h2
    obtain rfl := Option.some.inj (hn.symm.trans h2)
    exact batch_near p.toGeometry _ _ _ (fun u hu => held_tape_near h' V 0 (by omega)) (fun u hu => held_tape_near h' V 1 (by omega))
      fun hb => Circuit.reads _ _ _ _ _ _ fun i hi => held_tape_near h' V 0 (by omega)
  · rfl
theorem signAt_near {x : Proc p p.κ} {ns : Fin p.M → Nonce p} (h : NearBatch ⟨x.run, x.task, ns⟩ ω ω') (hn : x.nonces = some ns) :
    x.signAt expandA ω = x.signAt expandA ω' := by
  funext V
  unfold Proc.signAt
  rw [signPlan_near expandA h hn]
/-- **A move of a batch process** reads the low places of its batch's dealing alone, and no planting. -/
theorem procStep_batch_near (sl : Key.Slots L) (plant plant' : Plant p L) (mv : Move p L) {n : ℕ} {s : State p L} {x : Proc p p.κ}
    (hx : s.batches[n]? = some x) (few : Few x) (h : ∀ ns, x.nonces = some ns → NearBatch ⟨x.run, x.task, ns⟩ ω ω') :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inl n) s = procStep expandA sl plant' ω' mv (.inl n) s := by
  unfold procStep
  simp only [hx]
  split
  · rename_i j ns _ h2
    have h' : LowDeal x.run (.inl (x.task, ns)) ω ω' := h ns h2
    rw [signAt_near expandA (h ns h2) h2]
    refine congrArg _ (stepPlan_near _ j (fit_signPlan expandA ω' x x.view) (fun k i hi => held_covers_near h' few _ k hi)
      (fun k nm c hr hc => ?_) mv s.said)
    exact congrArg (List.map · _) (sent_near h' p.κ _ k hr hc j)
  · rfl
theorem batchFacts (sl : Key.Slots L) (_hp : p.Ok) : BatchFacts expandA sl ω ω' :=
  ⟨fun _ _ h hn => signAt_near expandA h hn, fun _ _ plant plant' mv _ _ _ hx few h =>
    procStep_batch_near expandA sl plant plant' mv hx few h⟩
end GyreHelped.Engine.Lazy
