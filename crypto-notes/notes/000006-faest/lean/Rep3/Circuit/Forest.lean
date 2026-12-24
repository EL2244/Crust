import Rep3.Spec.Forest
import Rep3.Circuit.SboxCircuit
import Rep3.Circuit.ForestAffine
import Rep3.Circuit.ForestValue
/-! The circuit for the trees and the witness is correct. -/
namespace Faest.Rep3
open Trees
attribute [local irreducible] Faest.aes

/-- Session `j` of `F` is affine for `R`, and in the state `σ` it has the values of `Ctx.preSign` for the root `r`. -/
structure Forest.Session {C : Ctx} (F : Forest C) (R : Quads State) (σ : State) (j : Nat) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam))
    (r : C.Key) : Prop where
  node : ∀ α, α < 2 * C.P.L - 1 → Aff R (F.node j α) ∧
    F.node j α σ = (C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)).getD α 0
  coms : Aff R (F.coms j) ∧
    F.coms j σ = (C.leaves uh iv (C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r))).map (·.map (·.2))
  streams : Aff R (F.streams j) ∧
    F.streams j σ = C.streams iv (C.leaves uh iv (C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)))
  uhi : Aff R (F.uhi j) ∧ F.uhi j σ = C.prg r iv (2 ^ 31 - 1) _

theorem forestDepths : ForestDepths := by unfold ForestDepths; decide +kernel

variable {Γ : Frame} {s : ParamSet} {T : Tables s.params} {sk : Bool} {plan : List Stretch} {t : Nat}
  {x : BitVec (faest s T sk).P.nx} {k : Sec (faest s T sk).Key}

private theorem std (hl : s.params.lam = 128) : Trees.Std (faest s T sk) := ⟨hl, rfl, s.paramsOK⟩

private theorem owf_value (hl : s.params.lam = 128) (W : Wiring (faest s T sk)) (size) (k : (faest s T sk).Key) (root) {n} (hn : 10 ≤ n) :
    W.image (evalLayers W.layer (load size k root) n) = (faest s T sk).owf W.x k ∧
    W.witness (evalLayers W.layer (load size k root) n) = (faest s T sk).ext W.x k := by
  have e : (⟨128, (faest s T sk).P.em⟩ : OWF) = s.owf := hl ▸ rfl
  have := owf_eq (W := W) (std hl) (show s.owf.nx = 128 by rw [← e]; cases (faest s T sk).P.em <;> rfl) size k root hn
  rwa [e] at this

theorem Holds.forestCircuit {size : Nat} {iv : Nat → BitVec 128} {uh : Nat → BitVec (3 * (faest s T sk).P.lam)}
    {root : Nat → Sec (faest s T sk).Key} (hl : s.params.lam = 128) (hd : (plan.map Stretch.depth).sum = forestDepth s)
    (ht : t + (plan.map Stretch.rounds).sum ≤ Γ.last) (hk : Aff (Γ.At t) k) (hr : ∀ j, j < size → Aff (Γ.At t) (root j)) :
    Holds Γ (forestCircuit s T sk plan t size iv uh x k root) fun F =>
      (Aff (Γ.At (t + (plan.map Stretch.rounds).sum)) F.witness ∧ F.witness Γ.s = (faest s T sk).ext x (k Γ.s)) ∧
      ∀ j, j < size → F.Session (Γ.At (t + (plan.map Stretch.rounds).sum)) Γ.s j (iv j) (uh j) (root j Γ.s) := by
  let W : Wiring (faest s T sk) := ⟨size, iv, x⟩
  refine (Holds.sboxCircuit (layer_affine W) ht (aff_load hk hr)).bind fun v ⟨hv, e⟩ => .pure ?_
  rw [hd] at e
  have deep : 10 * height (faest s T sk).P + 10 ≤ forestDepth s := by
    show 10 * height s.params + 10 ≤ _; unfold forestDepth; split <;> omega
  refine ⟨⟨aff_witness W hv, (congrArg W.witness e).trans (owf_value hl W _ _ _ (by omega)).2⟩, fun j hj => ?_⟩
  have leaf {i l} hi hl' := leaf_eq (W := W) (n := forestDepth s) (i := i) (l := l) (std hl) (k Γ.s) (root · Γ.s) hj hi hl' (uh j) (Nat.le_refl _)
  refine ⟨fun α hα => ⟨aff_node W hv j α, ?_⟩, ⟨.tab fun _ _ => .tab fun _ _ => aff_commitment W hv .., ?_⟩,
    ⟨.tab fun _ _ => .tab fun _ _ => aff_stream W hv .., ?_⟩, aff_uhi W hv j, ?_⟩ <;> dsimp only <;> rw [e]
  · have := log2_le_height hα
    exact node_eq (W := W) (std hl) _ _ hj hα (by omega)
  · rw [Ctx.leaves_coms_eq]; exact tab_congr fun i hi => tab_congr fun l h => (leaf hi h).1
  · rw [Ctx.streams_leaves]; exact tab_congr fun i hi => tab_congr fun l h => (leaf hi h).2
  · exact uhi_eq (W := W) (std hl) _ _ hj (by omega)

theorem Holds.owfCircuit (hl : s.params.lam = 128) (hd : (plan.map Stretch.depth).sum = 10)
    (ht : t + (plan.map Stretch.rounds).sum ≤ Γ.last) (hk : Aff (Γ.At t) k) :
    Holds Γ (owfCircuit s T sk plan t x k) fun y =>
      Aff (Γ.At (t + (plan.map Stretch.rounds).sum)) y ∧ y Γ.s = (faest s T sk).owf x (k Γ.s) := by
  let W : Wiring (faest s T sk) := ⟨0, fun _ => 0, x⟩
  exact (Holds.sboxCircuit (layer_affine W) ht (aff_load (size := 0) (root := fun _ _ => 0) hk nofun)).bind fun v ⟨hv, e⟩ =>
    .pure ⟨aff_image W hv, (congrArg W.image e).trans (owf_value hl W _ _ _ (by omega)).1⟩

end Faest.Rep3
