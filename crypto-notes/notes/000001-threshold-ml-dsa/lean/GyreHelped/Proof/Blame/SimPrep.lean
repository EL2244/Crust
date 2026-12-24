import GyreHelped.Proof.Blame.SimStep
import GyreHelped.Proof.Blame.SimAff
/-! # Public blame, simulation: a new attempt

The true run draws the honest dealt values of a new attempt and computes its public values from them; `hEngine` draws the
public values uniformly, and `kappa1` then draws the honest dealt values among those that the public values fix. The two
give one law (`mean_new_attempt`), so a new attempt is a shared step at its batch (`batchOK1_prepare`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open Common.Subgaussian (pi pi_apply pi_bind pi_map)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Uniform
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module Fq V] [Fintype V] [Nonempty V]

omit [AddCommGroup V] [Module Fq V] in
theorem pi_unif : pi (fun _ : κ => unif V) = unif (κ → V) := by
  ext y
  simp only [pi_apply, PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]

/-- Values with given sums, one index at a time, are values with a given sum of functions. -/
theorem mean_pi_affU (U : Finset (Fin N)) (s : κ → V) (G : (κ → Fin N → V) → ℝ≥0∞) :
    mean (pi fun k => affU U (s k)) G = mean (affU U s) fun y => G fun k j => y j k := by
  unfold affU
  rw [pi_map, pi_unif, mean_map, mean_map, ← mean_unif_congr (Equiv.piComm fun (_ : Fin N) (_ : κ) => V)]
  refine mean_congr _ fun x _ => congrArg G (funext fun k => funext fun j => ?_)
  by_cases hj : j ∈ U
  · simp [hj, Equiv.piComm_apply, Function.swap, Finset.sum_apply]
  · simp [hj]

/-- Uniform values on `U` with `a` minus their sum are a uniform value with values whose sum is `a` minus it. -/
theorem mean_unif_sub_sum {U : Finset (Fin N)} (hU : U.card < q) (hne : U.Nonempty) (a : V)
    (G : (Fin N → V) → V → ℝ≥0∞) :
    mean (unif (Fin N → V)) (fun R => G (fun j => if j ∈ U then R j else 0) (a - ∑ j ∈ U, R j)) =
      mean (unif V) fun e => mean (affU U (a - e)) fun y => G y e := by
  rw [mean_unif_sum hU hne fun y s => G y (a - s),
    ← mean_unif_equiv (Equiv.subLeft a) fun s => mean (affU U s) fun y => G y (a - s)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- A test that reads the values through a linear map sees the sum through that map. -/
theorem mean_affU_congr (U : Finset (Fin N)) (π : V →ₗ[Fq] V) {s s' : V} (hs : π s = π s') {G : (Fin N → V) → ℝ≥0∞}
    (hG : ∀ y y', (∀ j, π (y j) = π (y' j)) → G y = G y') : mean (affU U s) G = mean (affU U s') G := by
  simp only [mean_affU]
  refine mean_congr _ fun x _ => hG _ _ fun j => ?_
  split
  · simp only [map_add, map_smul, map_sub, hs]
  · rfl

omit [AddCommGroup V] [Module Fq V] in
/-- A value made of parts of two uniform values is uniform, when the parts left over make the other. -/
theorem mean_mix' (mix : V → V → V) (h : ∀ a b, mix (mix a b) (mix b a) = a) (G : V → ℝ≥0∞) :
    mean (unif V) (fun b => mean (unif V) fun a => G (mix a b)) = mean (unif V) G := by
  let e : V × V ≃ V × V := ⟨fun p => (mix p.1 p.2, mix p.2 p.1), fun p => (mix p.1 p.2, mix p.2 p.1),
    fun p => by simp [h], fun p => by simp [h]⟩
  have e2 := mean_unif_equiv e fun p => G p.1
  rw [mean_unif_prod, mean_unif_prod] at e2
  simp only [mean_const] at e2
  rw [mean_comm]; exact e2
end Uniform


section NewAtt
variable (Γ : Setting N) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
  (X : Row → Vec 6 Fq) (P : Fin N → Row → Tag r)

/-- The signers' coins of a new attempt: the adversary's for the corrupt ones, dealt values `D` and pads `P` for the rest. -/
def sgOf (D : Fin N → Row → Msg N r) : Fin N → SignerAtt N r := fun j => if j ∈ Γ.C then sg j else ⟨D j, P j⟩

/-- The public values of a new attempt as `hEngine` draws them. -/
def pubH (sgF : Fin N → SignerAtt N r) (Δ : Row → Vec 6 Fq) (g g₀ : Fin N → Row → Tag r) : AttPub N r :=
  ⟨Δ, fun i => if i ∈ B.S then g i else 0, fun j => if j ∈ B.S \ Γ.C then g₀ j else (attPub B sgF co 0).corr0 j⟩

/-- The dealt values that the corrections fix from `D`, the rest from `D'`. -/
def mixD (D D' : Fin N → Row → Msg N r) : Fin N → Row → Msg N r := fun j row => if j ∈ B.S \ Γ.C then
  ((D j row).1, fun i => if i ∈ B.S then (D j row).2.1 i else (D' j row).2.1 i, (D j row).2.2) else D' j row

theorem mixD_mixD (D D' : Fin N → Row → Msg N r) : mixD Γ B (mixD Γ B D D') (mixD Γ B D' D) = D := by
  funext j row
  by_cases hj : j ∈ B.S \ Γ.C
  · simp only [mixD, if_pos hj]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    by_cases hi : i ∈ B.S <;> simp only [hi, if_true, if_false]
  · simp only [mixD, if_neg hj]

/-- Dealt values as shares, tag shares and coordinator's tags. -/
def joinD : (Fin N → Row → Vec 6 Fq) × (Fin N → Row → Fin N → Tag r) × (Fin N → Row → Tag r) ≃
    (Fin N → Row → Msg N r) where
  toFun p j row := (p.1 j row, p.2.1 j row, p.2.2 j row)
  invFun D := (fun j row => (D j row).1, fun j row => (D j row).2.1, fun j row => (D j row).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row less the corrupt shares. -/
def tgtR : Row → Vec 6 Fq := fun row => X row - ∑ j ∈ B.S ∩ Γ.C, ((sg j).dealt row).1
/-- The tag of the row with the pad, less the corrupt tag shares. -/
def tgtT : Row → Fin N → Tag r := fun row i => mac (B.sg i).key (X row) + (if i ∈ Γ.C then (sg i).pads row else P i row) -
  ∑ j ∈ B.S ∩ Γ.C, ((sg j).dealt row).2.1 i

/-- The new attempt from the honest shares `y` and tag shares `τ` and the public values `Δ`, `g`, `g₀`. -/
def attFrom (D' : Fin N → Row → Msg N r) (y : Fin N → Row → Vec 6 Fq) (Δ : Row → Vec 6 Fq)
    (τ : Fin N → Row → Fin N → Tag r) (g : Row → Fin N → Tag r) (g₀ : Fin N → Row → Tag r) : Attempt N r :=
  newAtt d (sgOf Γ sg P (mixD Γ B (fun j row => (y j row, τ j row,
      mac B.co.key (y j row) + macTags B.co.tagKey B.S (τ j row) + co j row - g₀ j row)) D')) co
    (pubH Γ B co (sgOf Γ sg P D') Δ (fun i row => g row i) g₀)

theorem sum_sgOf {M : Type} [AddCommMonoid M] (D : Fin N → Row → Msg N r) (row : Row) (f : Msg N r → M) :
    ∑ j ∈ B.S, f ((sgOf Γ sg P D j).dealt row) =
      ∑ j ∈ B.S ∩ Γ.C, f ((sg j).dealt row) + ∑ j ∈ B.S \ Γ.C, f (D j row) := by
  rw [← sum_inter_add_sum_sdiff B.S Γ.C]
  congr 1
  · exact sum_congr rfl fun j hj => by simp only [sgOf, if_pos (mem_inter.1 hj).2]
  · exact sum_congr rfl fun j hj => by simp only [sgOf, if_neg (mem_sdiff.1 hj).2]

/-- The true attempt, read through its public values. -/
theorem att_true (D' : Fin N → Row → Msg N r) (R : Fin N → Row → Vec 6 Fq) (τ : Fin N → Row → Fin N → Tag r)
    (τ₀ : Fin N → Row → Tag r) :
    newAtt d (sgOf Γ sg P (mixD Γ B (joinD (R, τ, τ₀)) D')) co
        (attPub B (sgOf Γ sg P (mixD Γ B (joinD (R, τ, τ₀)) D')) co X) =
      attFrom Γ B d sg co P D' (fun j => if j ∈ B.S \ Γ.C then R j else 0) (tgtR Γ B sg X - ∑ j ∈ B.S \ Γ.C, R j)
        (fun j => if j ∈ B.S \ Γ.C then τ j else 0) (tgtT Γ B sg X P - ∑ j ∈ B.S \ Γ.C, τ j)
        (fun j row => mac B.co.key (R j row) + macTags B.co.tagKey B.S (τ j row) + co j row - τ₀ j row) := by
  have hm : mixD Γ B (joinD (R, τ, τ₀)) D' = mixD Γ B (fun j row =>
      ((if j ∈ B.S \ Γ.C then R j else 0) row, (if j ∈ B.S \ Γ.C then τ j else 0) row,
        mac B.co.key ((if j ∈ B.S \ Γ.C then R j else 0) row) +
          macTags B.co.tagKey B.S ((if j ∈ B.S \ Γ.C then τ j else 0) row) + co j row -
          (mac B.co.key (R j row) + macTags B.co.tagKey B.S (τ j row) + co j row - τ₀ j row))) D' := by
    funext j row
    by_cases hj : j ∈ B.S \ Γ.C
    · simp only [mixD, if_pos hj, sub_sub_cancel]; rfl
    · simp only [mixD, if_neg hj]
  refine Attempt.ext' rfl (congrArg (sgOf Γ sg P) hm) rfl ?_ rfl rfl rfl rfl rfl
  show attPub B _ co X = pubH Γ B co _ _ _ _
  refine AttPub.ext' (funext fun row => ?_) (funext fun i => funext fun row => ?_) (funext fun j => funext fun row => ?_)
  · rw [attPub_handed, sum_sgOf Γ B sg P _ row Prod.fst]
    show _ = (tgtR Γ B sg X - ∑ j ∈ B.S \ Γ.C, R j) row
    rw [Pi.sub_apply, Finset.sum_apply, tgtR, sub_sub]
    congr 2
    exact sum_congr rfl fun j hj => by simp only [mixD, if_pos hj]; rfl
  · rw [attPub_corr]
    show _ = (if i ∈ B.S then (fun row => (tgtT Γ B sg X P - ∑ j ∈ B.S \ Γ.C, τ j) row i) else 0) row
    by_cases hi : i ∈ B.S
    · rw [if_pos hi, if_pos hi, sum_sgOf Γ B sg P _ row fun m => m.2.1 i]
      have e1 : ∑ j ∈ B.S \ Γ.C, (mixD Γ B (joinD (R, τ, τ₀)) D' j row).2.1 i = ∑ j ∈ B.S \ Γ.C, τ j row i :=
        sum_congr rfl fun j hj => by simp only [mixD, if_pos hj, if_pos hi]; rfl
      have e2 : (sgOf Γ sg P (mixD Γ B (joinD (R, τ, τ₀)) D') i).pads row =
          if i ∈ Γ.C then (sg i).pads row else P i row := by
        unfold sgOf; split <;> rfl
      rw [e1, e2]
      simp only [Pi.sub_apply, Finset.sum_apply, tgtT, sub_sub]
    · rw [if_neg hi, if_neg hi]; rfl
  · rw [attPub_corr0]
    show _ = (if j ∈ B.S \ Γ.C then
      (fun row => mac B.co.key (R j row) + macTags B.co.tagKey B.S (τ j row) + co j row - τ₀ j row)
      else (attPub B (sgOf Γ sg P D') co 0).corr0 j) row
    by_cases hj : j ∈ B.S \ Γ.C
    · rw [if_pos hj, if_pos (mem_sdiff.1 hj).1]
      have e : (sgOf Γ sg P (mixD Γ B (joinD (R, τ, τ₀)) D') j).dealt row =
          (R j row, fun i => if i ∈ B.S then τ j row i else (D' j row).2.1 i, τ₀ j row) := by
        simp only [sgOf, if_neg (mem_sdiff.1 hj).2, mixD, if_pos hj]; rfl
      rw [e, macTags_congr B.co.tagKey (u := τ j row) fun i hi => by simp only [if_pos hi]]
    · rw [if_neg hj, attPub_corr0]
      by_cases hS : j ∈ B.S
      · have hC : j ∈ Γ.C := by by_contra h; exact hj (mem_sdiff.2 ⟨hS, h⟩)
        simp only [sgOf, if_pos hC]
      · rw [if_neg hS, if_neg hS]
end NewAtt

section NewAttK
variable (Γ : Setting N) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
  (X : Row → Vec 6 Fq) (P : Fin N → Row → Tag r)

/-- The tags of the holders of the batch, with zero for the others. -/
def onS : (Row → Fin N → Tag r) →ₗ[Fq] (Row → Fin N → Tag r) where
  toFun v row i := if i ∈ B.S then v row i else 0
  map_add' v w := by funext row i; by_cases hi : i ∈ B.S <;> simp [hi]
  map_smul' c v := by funext row i; by_cases hi : i ∈ B.S <;> simp [hi]

theorem rowDraw_new (D' : Fin N → Row → Msg N r) (Δ : Row → Vec 6 Fq) (g g₀ : Fin N → Row → Tag r) (row : Row) :
    rowDraw Γ B (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)) (X row) row =
      (affU (B.S \ Γ.C) ((tgtR Γ B sg X - Δ) row)).bind fun R =>
        (affU (B.S \ Γ.C) ((tgtT Γ B sg X P - onS B fun row i => g i row) row)).map fun τ j =>
          if j ∈ B.S \ Γ.C then (R j, τ j, mac B.co.key (R j) + macTags B.co.tagKey B.S (τ j) + co j row - g₀ j row)
          else knownDealt Γ B (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)) j row := by
  have hU : unsent Γ B (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)) row = B.S \ Γ.C :=
    filter_true_of_mem fun _ _ => rfl
  have hk : ∀ j ∈ B.S ∩ Γ.C, knownDealt Γ B (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)) j row =
      (sg j).dealt row := fun j hj => by
    have hC := (mem_inter.1 hj).2
    unfold knownDealt; rw [if_pos hC]
    show (sgOf Γ sg P D' j).dealt row = _
    unfold sgOf; rw [if_pos hC]
  unfold rowDraw
  simp only [hU, sdiff_sdiff_self_left]
  refine congrArg₂ PMF.bind (congrArg (affU _) ?_) (funext fun R => congrArg₂ PMF.map (funext fun τ => funext fun j => ?_)
    (congrArg (affU _) (funext fun i => ?_)))
  · rw [sum_congr rfl fun j hj => congrArg Prod.fst (hk j hj)]
    exact sub_right_comm (X row) (Δ row) _
  · by_cases hj : j ∈ B.S \ Γ.C
    · rw [if_pos hj, if_pos hj]
      have e : (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)).pub.corr0 j row = g₀ j row := by
        show (if j ∈ B.S \ Γ.C then g₀ j else _) row = _
        rw [if_pos hj]
      rw [e]; rfl
    · rw [if_neg hj, if_neg hj]
  · rw [sum_congr rfl fun j hj => congrArg (fun m : Msg N r => m.2.1 i) (hk j hj)]
    have e2 : (sgOf Γ sg P D' i).pads row = if i ∈ Γ.C then (sg i).pads row else P i row := by
      unfold sgOf; split <;> rfl
    have e3 : (pubH Γ B co (sgOf Γ sg P D') Δ g g₀).corr i row = if i ∈ B.S then g i row else 0 := by
      show (if i ∈ B.S then g i else 0) row = _
      split <;> rfl
    show mac (B.sg i).key (X row) + (sgOf Γ sg P D' i).pads row - (pubH Γ B co (sgOf Γ sg P D') Δ g g₀).corr i row - _ =
      tgtT Γ B sg X P row i - (if i ∈ B.S then g i row else 0)
    rw [e2, e3, tgtT]
    exact sub_right_comm _ _ _

/-- **The true coins of `hEngine`'s new attempt.** -/
theorem mean_kAtt_new (D' : Fin N → Row → Msg N r) (Δ : Row → Vec 6 Fq) (g g₀ : Fin N → Row → Tag r)
    (F : Attempt N r → ℝ≥0∞) :
    mean (kAtt Γ B (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)) X) F =
      mean (affU (B.S \ Γ.C) (tgtR Γ B sg X - Δ)) fun y =>
        mean (affU (B.S \ Γ.C) (tgtT Γ B sg X P - fun row i => g i row)) fun τ =>
          F (attFrom Γ B d sg co P D' y Δ τ (fun row i => g i row) g₀) := by
  unfold kAtt
  simp only [rowDraw_new]
  rw [mean_map, pi_bind, mean_bind, mean_pi_affU]
  refine mean_congr _ fun y _ => ?_
  rw [pi_map, mean_map, mean_pi_affU]
  rw [mean_affU_congr (B.S \ Γ.C) (onS B) (s' := tgtT Γ B sg X P - fun row i => g i row)]
  · refine mean_congr _ fun τ _ => congrArg F ?_
    refine Attempt.ext' rfl (funext fun j => ?_) rfl rfl rfl rfl rfl rfl rfl
    by_cases hj : j ∈ B.S \ Γ.C
    · simp only [withDealt, attFrom, newAtt, sgOf, if_pos hj, if_neg (mem_sdiff.1 hj).2]
      exact congrArg (SignerAtt.mk · (P j)) (funext fun row => by simp only [mixD, if_pos hj])
    · by_cases hC : j ∈ Γ.C
      · simp only [withDealt, attFrom, newAtt, sgOf, if_neg hj, if_pos hC]
      · simp only [withDealt, attFrom, newAtt, sgOf, if_neg hj, if_neg hC]
        exact congrArg (SignerAtt.mk · (P j)) (funext fun row => by simp only [mixD, if_neg hj])
  · funext row i
    by_cases hi : i ∈ B.S <;> simp [onS, hi]
  · intro τ τ' h
    have hτ : ∀ j row, ∀ i ∈ B.S, τ j row i = τ' j row i := fun j row i hi => by
      have := congrFun (congrFun (h j) row) i
      simpa [onS, hi] using this
    refine congrArg F (Attempt.ext' rfl (funext fun j => ?_) rfl rfl rfl rfl rfl rfl rfl)
    by_cases hj : j ∈ B.S \ Γ.C
    · simp only [withDealt, if_pos hj]
      refine congrArg (SignerAtt.mk · _) (funext fun row => ?_)
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
      · by_cases hi : i ∈ B.S
        · simp only [if_pos hi, hτ j row i hi]
        · simp only [if_neg hi]
      · simp only [macTags_congr B.co.tagKey (hτ j row)]
    · simp only [withDealt, if_neg hj]
end NewAttK

section Core
variable (Γ : Setting N) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
  (X : Row → Vec 6 Fq) (P : Fin N → Row → Tag r)

/-- **A new attempt**: dealt values with the public values that they give, or uniform public values with the dealt values
that they fix. -/
theorem mean_new_attempt (hU : (B.S \ Γ.C).card < q) (hne : (B.S \ Γ.C).Nonempty) (F : Attempt N r → ℝ≥0∞) :
    mean (unif (Fin N → Row → Msg N r)) (fun D => F (newAtt d (sgOf Γ sg P D) co (attPub B (sgOf Γ sg P D) co X))) =
      mean (unif (Fin N → Row → Msg N r)) fun D' => mean (unif (Row → Vec 6 Fq)) fun Δ =>
        mean (unif (Fin N → Row → Tag r)) fun g => mean (unif (Fin N → Row → Tag r)) fun g₀ =>
          mean (kAtt Γ B (newAtt d (sgOf Γ sg P D') co (pubH Γ B co (sgOf Γ sg P D') Δ g g₀)) X) F := by
  rw [← mean_mix' (mixD Γ B) (mixD_mixD Γ B)]
  refine mean_congr _ fun D' _ => ?_
  rw [← mean_unif_congr joinD, mean_unif_prod]
  simp only [mean_unif_prod, att_true, mean_kAtt_new]
  let G := fun y Δ τ g g₀ => F (attFrom Γ B d sg co P D' y Δ τ g g₀)
  calc _ = mean (unif (Fin N → Row → Vec 6 Fq)) fun R => mean (unif (Fin N → Row → Fin N → Tag r)) fun τ =>
        mean (unif (Fin N → Row → Tag r)) fun g₀ => G (fun j => if j ∈ B.S \ Γ.C then R j else 0)
          (tgtR Γ B sg X - ∑ j ∈ B.S \ Γ.C, R j) (fun j => if j ∈ B.S \ Γ.C then τ j else 0)
          (tgtT Γ B sg X P - ∑ j ∈ B.S \ Γ.C, τ j) g₀ :=
        mean_congr _ fun R _ => mean_congr _ fun τ _ => mean_unif_equiv
          (Equiv.subLeft fun j row => mac B.co.key (R j row) + macTags B.co.tagKey B.S (τ j row) + co j row)
          (G (fun j => if j ∈ B.S \ Γ.C then R j else 0) (tgtR Γ B sg X - ∑ j ∈ B.S \ Γ.C, R j)
            (fun j => if j ∈ B.S \ Γ.C then τ j else 0) (tgtT Γ B sg X P - ∑ j ∈ B.S \ Γ.C, τ j))
    _ = mean (unif (Row → Vec 6 Fq)) fun Δ => mean (affU (B.S \ Γ.C) (tgtR Γ B sg X - Δ)) fun y =>
        mean (unif (Fin N → Row → Fin N → Tag r)) fun τ => mean (unif (Fin N → Row → Tag r)) fun g₀ =>
          G y Δ (fun j => if j ∈ B.S \ Γ.C then τ j else 0) (tgtT Γ B sg X P - ∑ j ∈ B.S \ Γ.C, τ j) g₀ :=
        mean_unif_sub_sum hU hne (tgtR Γ B sg X) fun y Δ => mean (unif (Fin N → Row → Fin N → Tag r)) fun τ =>
          mean (unif (Fin N → Row → Tag r)) fun g₀ => G y Δ (fun j => if j ∈ B.S \ Γ.C then τ j else 0)
            (tgtT Γ B sg X P - ∑ j ∈ B.S \ Γ.C, τ j) g₀
    _ = mean (unif (Row → Vec 6 Fq)) fun Δ => mean (affU (B.S \ Γ.C) (tgtR Γ B sg X - Δ)) fun y =>
        mean (unif (Row → Fin N → Tag r)) fun g => mean (affU (B.S \ Γ.C) (tgtT Γ B sg X P - g)) fun τ =>
          mean (unif (Fin N → Row → Tag r)) fun g₀ => G y Δ τ g g₀ :=
        mean_congr _ fun Δ _ => mean_congr _ fun y _ => mean_unif_sub_sum hU hne (tgtT Γ B sg X P) fun τ g =>
          mean (unif (Fin N → Row → Tag r)) fun g₀ => G y Δ τ g g₀
    _ = mean (unif (Row → Vec 6 Fq)) fun Δ => mean (unif (Row → Fin N → Tag r)) fun g =>
        mean (unif (Fin N → Row → Tag r)) fun g₀ => mean (affU (B.S \ Γ.C) (tgtR Γ B sg X - Δ)) fun y =>
          mean (affU (B.S \ Γ.C) (tgtT Γ B sg X P - g)) fun τ => G y Δ τ g g₀ := by
        refine mean_congr _ fun Δ _ => ?_
        rw [mean_comm]
        refine mean_congr _ fun g _ => ?_
        rw [mean_comm (unif (Fin N → Row → Tag r))]
        exact mean_congr _ fun y _ => mean_comm _ _ _
    _ = _ := mean_congr _ fun Δ _ => (mean_unif_congr (Equiv.piComm fun (_ : Fin N) (_ : Row) => Tag r) fun g =>
        mean (unif (Fin N → Row → Tag r)) fun g₀ => mean (affU (B.S \ Γ.C) (tgtR Γ B sg X - Δ)) fun y =>
          mean (affU (B.S \ Γ.C) (tgtT Γ B sg X P - g)) fun τ => G y Δ τ g g₀).symm
end Core

section Laws
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

theorem mean_prepare_o (st : State N r) (σ : Hidden × Opened) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (B : Batch N r) (hb : st[b]? = some B) (hB : ∀ j, B.bindings j = [])
    (F : Option (AttPub N r) × (State N r × (Hidden × Opened)) → ℝ≥0∞) :
    mean (law (parties up Γ (oEngine Γ A sh s₁) (.inr (.prepare b d sg co)) (st, σ))) F =
      mean (unif (Fin N → Row → Msg N r)) fun D => mean (unif (Fin N → Row → Tag r)) fun P =>
        mean (unif (CoordAtt N r)) fun co₀ => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
          mean maskKey fun e =>
            F (some (attPub B (sgOf Γ sg P D) (if B.honest then co₀ else co) (rowsAt A d xi u e)),
              st.set b { B with attempts := B.attempts ++ [newAtt d (sgOf Γ sg P D) (if B.honest then co₀ else co)
                (attPub B (sgOf Γ sg P D) (if B.honest then co₀ else co) (rowsAt A d xi u e))] },
              update σ.1 (b, B.attempts.length) (rowsAt A d xi u e), σ.2) := by
  simp only [parties, hb, hB, implies_true, if_true, oEngine, trueEngine]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_sample,
    PMF.bind_bind, PMF.pure_bind, SignerAtt.draw, mean_bind, mean_bind', mean_pure, mean_pure']
  rfl

theorem mean_prepare_h (st : State N r) (σ : Hidden × Opened) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (B : Batch N r) (hb : st[b]? = some B) (hB : ∀ j, B.bindings j = [])
    (F : Option (AttPub N r) × (State N r × (Hidden × Opened)) → ℝ≥0∞) :
    mean (law (parties up Γ (hEngine Γ A sh s₁) (.inr (.prepare b d sg co)) (st, σ))) F =
      mean (unif (Fin N → Row → Msg N r)) fun D => mean (unif (Fin N → Row → Tag r)) fun P =>
        mean (unif (CoordAtt N r)) fun co₀ => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
          mean maskKey fun e => mean (unif (Row → Vec 6 Fq)) fun Δ => mean (unif (Fin N → Row → Tag r)) fun g =>
            mean (unif (Fin N → Row → Tag r)) fun g₀ =>
            F (some (pubH Γ B (if B.honest then co₀ else co) (sgOf Γ sg P D) Δ g g₀),
              st.set b { B with attempts := B.attempts ++ [newAtt d (sgOf Γ sg P D) (if B.honest then co₀ else co)
                (pubH Γ B (if B.honest then co₀ else co) (sgOf Γ sg P D) Δ g g₀)] },
              update σ.1 (b, B.attempts.length) (rowsAt A d xi u e), σ.2) := by
  simp only [parties, hb, hB, implies_true, if_true, hEngine, trueEngine]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, LowerBounds.Exact.law_sample,
    PMF.bind_bind, PMF.pure_bind, SignerAtt.draw, mean_bind, mean_bind', mean_pure, mean_pure']
  rfl

theorem law_prepare_bound {σ : Type} (E : Engine Empty (fun _ => Unit) N r σ) (st : State N r) (e : σ) (b : ℕ)
    (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (B : Batch N r) (hb : st[b]? = some B)
    (hB : ¬ ∀ j, B.bindings j = []) :
    law (parties up Γ E (.inr (.prepare b d sg co)) (st, e)) = PMF.pure (none, st, e) := by
  simp only [parties, hb, if_neg hB, LowerBounds.Exact.law_pure]

/-- The key tags and the earlier attempts' dealt values behind a batch. -/
def kOld (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) :
    PMF ((Fin N → Fin 256 → (Fin N → Tag r) × Tag r) × List (Attempt N r)) :=
  (ktDraw Γ sh B).bind fun kt => (B.attempts.zipIdx.mapM fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2)).map (kt, ·)

theorem mean_kBat (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) (F : Batch N r → ℝ≥0∞) :
    mean (kBat Γ sh B Xb) F = mean (kOld Γ sh B Xb) fun p => F { withKt Γ sh B p.1 with attempts := p.2 } := by
  simp only [kBat, kOld, mean_bind, mean_map]; rfl

theorem kOld_length {B : Batch N r} {Xb : ℕ → Row → Vec 6 Fq} :
    ∀ p ∈ (kOld Γ sh B Xb).support, p.2.length = B.attempts.length := by
  intro p hp
  simp only [kOld, PMF.mem_support_bind_iff, PMF.support_map] at hp
  obtain ⟨kt, -, atts, h, rfl⟩ := hp
  rw [mapM_length atts h, List.length_zipIdx]

/-- **A batch with one more attempt**: the earlier draws, then the new attempt's. -/
theorem mean_kBat_concat (B : Batch N r) (t : Attempt N r) {Xb Xb' : ℕ → Row → Vec 6 Fq}
    (hX : ∀ a < B.attempts.length, Xb' a = Xb a) (F : Batch N r → ℝ≥0∞) :
    mean (kBat Γ sh { B with attempts := B.attempts ++ [t] } Xb') F = mean (kOld Γ sh B Xb) fun p =>
      mean (kAtt Γ (withKt Γ sh B p.1) t (Xb' B.attempts.length)) fun t' =>
        F { withKt Γ sh B p.1 with attempts := p.2 ++ [t'] } := by
  simp only [kBat, kOld, mean_bind, mean_map]
  refine mean_congr _ fun kt _ => ?_
  show mean ((B.attempts ++ [t]).zipIdx.mapM fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb' p.2)) _ = _
  rw [List.zipIdx_append, List.zipIdx_singleton, Layer.mapM_concat, mean_bind,
    mapM_congr' (g := fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2)) fun p hp => by
      rw [hX p.2 (by simpa using List.snd_lt_of_mem_zipIdx hp)]]
  simp only [mean_map, zero_add]
  rfl
end Laws

section Prepare
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

theorem mean_comm_congr {α β : Type} (p : PMF α) (p' : PMF β) {g g' : α → β → ℝ≥0∞}
    (h : ∀ b, mean p (fun a => g a b) = mean p fun a => g' a b) :
    mean p (fun a => mean p' fun b => g a b) = mean p fun a => mean p' fun b => g' a b := by
  rw [mean_comm, mean_comm p]; exact mean_congr _ fun b _ => h b

/-- **A new attempt is a shared step at its batch.** -/
theorem batchOK1_prepare (hN : N < q) (hT : Γ.C.card < Γ.T) (z : State N r × (Hidden × Opened)) {b : ℕ}
    {B : Batch N r} (hb : z.1[b]? = some B) (hS : B.S.card = Γ.T) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) : BatchOK1 H expandA Γ sh s₁ (.inr (.prepare b d sg co)) z b B := by
  obtain ⟨st, σ⟩ := z
  have hbl : b < st.length := (List.getElem?_eq_some_iff.1 hb).1
  have hset : ∀ B' : Batch N r, (st.set b B')[b]? = some B' := fun B' => List.getElem?_set_self hbl
  unfold BatchOK1
  by_cases hB : ∀ j, B.bindings j = []
  · have hU : (B.S \ Γ.C).card < q := (card_le_univ _).trans_lt (by simpa using hN)
    have hne : (B.S \ Γ.C).Nonempty := by
      rw [← card_pos]; have := le_card_sdiff Γ.C B.S; omega
    refine ext_mean fun F => ?_
    rw [mean_bind, mean_bind, mean_kBat]
    simp only [mean_map]
    have hH := mean_prepare_h Γ sh s₁ (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) Γ.a.2 st σ b d
      sg co B hb hB fun q => mean (kBat Γ sh (q.2.1[b]?.getD B) (rowsOfB q.2 b)) fun B'' => F (q.1, B'', q.2.2)
    refine Eq.trans ?_ hH.symm
    have hX : ∀ rows (st' : State N r), ∀ a < B.attempts.length,
        rowsOfB (st', update σ.1 (b, B.attempts.length) rows, σ.2) b a = rowsOfB (st, σ) b a := fun rows st' a ha =>
      update_of_ne (fun h => by simp at h; omega) _ _
    have hX' : ∀ rows (st' : State N r),
        rowsOfB (st', update σ.1 (b, B.attempts.length) rows, σ.2) b B.attempts.length = rows := fun rows st' =>
      update_self _ _ _
    simp only [hset, Option.getD_some, mean_kBat_concat Γ sh B _ (hX _ _), hX']
    have hl := kOld_length Γ sh (B := B) (Xb := rowsOfB (st, σ) b)
    generalize kOld Γ sh B (rowsOfB (st, σ) b) = K at hl ⊢
    simp only [← mean_comm K]
    refine mean_congr _ fun p hp => ?_
    have hO := mean_prepare_o Γ sh s₁ (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) Γ.a.2
      (st.set b { withKt Γ sh B p.1 with attempts := p.2 }) σ b d sg co _ (hset _) hB
      fun q => F (q.1, q.2.1[b]?.getD { withKt Γ sh B p.1 with attempts := p.2 }, q.2.2)
    refine hO.trans ?_
    simp only [List.set_set, hset, Option.getD_some, hl p hp]
    refine mean_comm_congr _ _ fun P => mean_comm_congr _ _ fun co₀ => mean_comm_congr _ _ fun xi =>
      mean_comm_congr _ _ fun u => mean_comm_congr _ _ fun e => ?_
    refine (mean_new_attempt Γ (withKt Γ sh B p.1) d sg (if B.honest then co₀ else co) (rowsAt Γ.a.2 d xi u e) P hU hne
      fun t' => F (some t'.pub, { withKt Γ sh B p.1 with attempts := p.2 ++ [t'] },
        update σ.1 (b, B.attempts.length) (rowsAt Γ.a.2 d xi u e), σ.2)).trans ?_
    refine mean_congr _ fun D _ => mean_congr _ fun Δ _ => mean_congr _ fun g _ => mean_congr _ fun g₀ _ =>
      mean_congr _ fun t' ht' => ?_
    rw [(kAtt_same Γ t' ht').2.2.1]
    rfl
  · have hH : hostH H expandA Γ sh s₁ (.inr (.prepare b d sg co)) (st, σ) = PMF.pure (none, st, σ) :=
      law_prepare_bound Γ (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) _ st σ b d sg co B hb hB
    rw [hH, PMF.pure_bind]
    simp only [show st[b]? = some B from hb, Option.getD_some]
    rw [PMF.map]
    refine bind_congr_supp _ fun B' hB' => ?_
    have hb' : ¬ ∀ j, B'.bindings j = [] := by rw [(kBat_same Γ sh B' hB').2.2.2.2.2.1]; exact hB
    have hO : hostO H expandA Γ sh s₁ (.inr (.prepare b d sg co)) (st.set b B', σ) = PMF.pure (none, st.set b B', σ) :=
      law_prepare_bound Γ (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) _ _ σ b d sg co B' (hset _) hb'
    rw [hO, PMF.pure_map]
    simp only [hset, Option.getD_some]
    rfl
end Prepare

end GyreHelped.Blame
