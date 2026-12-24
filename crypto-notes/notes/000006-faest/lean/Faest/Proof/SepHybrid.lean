import Faest.Proof.SepHybridRun
import Faest.Proof.SepHybridVia
/-! The proof from single-key security is in the class. -/
namespace Faest.Sep.Hybrid
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge

variable {C : Ctx}

noncomputable def hybrid (hV : ViaCalls C) (det : Bool) (qs : Nat) : C.Reduction where
  prp A := prpList hV qs (treeX det A)
  ow A := [owX det A]
  prg _ := []
  inj A := [injX det A]
  Y := .pure 0

theorem sum_bound {γ : Type} {l : List γ} {f : γ → Rat} {x : Rat} (h : ∀ b ∈ l, f b ≤ x) : (l.map f).sum ≤ l.length * x := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := h b (.head _)
    have := ih fun b hb => h b (.tail _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem hybrid_valid (hC : C.OK) (hV : ViaCalls C) (det qs) {η : Rat} (hη : 0 ≤ η)
    (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) (Q t) :
    C.Relativises (hybrid hV det qs) (C.hybridClaim η Q qs t) det Q qs t := by
  intro X D A h
  let ρ := ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh
  have hP := hC.params
  have w : C.W * qs + t + C.W + 2 * qs * C.W + C.W ≤ C.work t (3 * qs + 1) := by
    simp only [work, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm C.W]; omega
  have wT : (C.hybridClaim η Q qs t).T = C.work t (3 * qs + 1) := rfl
  refine ⟨fun B hB => (prpList_uses hV _ (treeX_trees det hP h) (treeX_uses det hP h) B hB).mono (by omega),
    fun I hI pk => List.mem_singleton.1 hI ▸ (owX_uses det hP h pk).mono (by omega), fun _ hB => (nomatch hB),
    fun J hJ => List.mem_singleton.1 hJ ▸ (injX_uses det hP h).mono (by omega), fun m m₀ m₁ m₃ _ _ _ _ k k₀ _ k₃ => ?_⟩
  have s1 : ((prpList hV qs (treeX det A)).map (D.prp η)).sum ≤ _ := sum_bound k
  rw [prpList_length] at s1
  have s0 : D.ow (owX det A) ≤ m₀ := k₀ _ (.head _)
  have s3 : (if C.P.em then D.inj (injX det A) else 0) ≤ if C.P.em then m₃ else 0 := by
    split
    · exact k₃ ‹_› _ (.head _)
    · exact Rat.le_refl
  have h0 : 0 ≤ ρ := Rat.pow_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by grind))
    (Rat.le_trans (by decide) (one_le_renyi hq hP)))
  have h1 : D.euf det A ≤ D.mean fun E x => probROM (((treeX det A).inWorld E x).lift (C.treeRealE E)) :=
    mean_mono D fun E x => by
      rw [← treeTo_real, inWorld_treeX]
      exact Rat.le_trans (advEUFWire_le (C := C.withE E) det _) (real_le_tree (ok_withE hC E) _)
  have h2 := hybridTree_core hV (treeX det A) hP D hη hq (treeX_trees det hP h)
  have h3 : D.mean (fun E x => probROM (((treeX det A).inWorld E x).lift C.treeIdeal)) ≤
      D.ow (owX det A) + (if C.P.em then D.inj (injX det A) else 0) + C.statPart Q qs := by
    have e : (if C.P.em then D.inj (injX det A) else 0) =
        D.mean fun E x => if C.P.em then (C.withE E).advInj ((injX det A).inWorld E x) else 0 := by
      split
      · rfl
      · exact (mean_const D 0).symm
    rw [e, ← mean_const D (C.statPart Q qs), Law.ow, ← mean_add, ← mean_add]
    refine mean_mono D fun E x => ?_
    have := ideal_le_capped (ok_withE hC E) (forger_bounded det h E x)
    rw [show (C.withE E).restBound (forger det A E x) (fun _ => Q) qs =
      (if C.P.em then (C.withE E).advInj ((C.withE E).injAdv (forger det A E x)) else 0) + (C.withE E).statPart Q qs by
        simp only [restBound, statPart, epsAmb]; split <;> grind] at this
    rw [← treeTo_ideal, inWorld_treeX, inWorld_injX, funext fun pk => inWorld_owX det A pk E x, Rat.add_assoc]
    exact this
  have h4 := Rat.mul_le_mul_of_nonneg_left (show D.mean (fun E x => probROM (((treeX det A).inWorld E x).lift C.treeIdeal)) +
      ((prpList hV qs (treeX det A)).map (D.prp η)).sum ≤
      m₀ + (if C.P.em then m₃ else 0) + C.statPart Q qs + (C.nh * (C.P.tau * qs) : Nat) * m by grind) h0
  change _ ≤ ρ * _ at h2
  show _ ≤ ρ * (C.nh * (C.P.tau * qs) : Nat) * m + ρ * m₀ + 0 * m₁ + (if C.P.em then ρ * m₃ else 0) + ρ * C.statPart Q qs
  refine Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h4 ?_))
  split <;> grind

theorem hybridRelativises_of (hV : ∀ s T b, ViaCalls (faest s T b)) : HybridRelativises := by
  intro s T b hT det qs η hη hq
  refine ⟨hybrid (hV s T b) det qs, fun X A E x => ⟨?_, fun pk => congrArg ([·]) (inWorld_owX det A pk E x),
    congrArg ([·]) (inWorld_injX det A E x)⟩,
    hybrid_valid (faest_OK s T b hT) _ det qs hη hq⟩
  simp only [hybrid, prpList, List.map_flatMap, List.map_map, Function.comp_def, inWorld_prpX, inWorld_treeX]

theorem via_faest (s T b) : ViaCalls (faest s T b) := viaCalls s.paramsOK <|
  show s.params.tau * (nblk (4 * s.params.lam) + nblk s.params.lhat + nblk (10 * s.params.w)) ≤
    (s.params.L - 1) * nblk (2 * s.params.lam) + s.params.L * (nblk ((if s.params.em then 2 else 4) * s.params.lam) +
      nblk s.params.lhat) + nblk (10 * s.params.w) by cases s <;> decide

theorem hybridRelativises : HybridRelativises := hybridRelativises_of via_faest
theorem hybridTree : HybridTree := hybridTree_of via_faest

end Faest.Sep.Hybrid
