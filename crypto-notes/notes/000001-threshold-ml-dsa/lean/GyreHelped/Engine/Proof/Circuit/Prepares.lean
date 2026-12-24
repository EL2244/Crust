import GyreHelped.Engine.Proof.Circuit.GroupShift
import GyreHelped.Engine.Proof.Circuit.Side
/-! # Prepares

The batch's bijection is the shift of each group on its own places of the tape (`Θb`): a group reads these alone, and the shift of a group is its own inverse, keeps the run's answers, and gives each moved lane the values of
its draw. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common

attribute [local irreducible] size freshList keptList place unplace

section Batch
variable {κ B : ℕ} (A : Mat) (Λ : Finset (Fin B × Fin κ))

theorem size_pos (κ : ℕ) : 0 < size κ := by rw [size_eq]; split_ifs <;> norm_num

/-- The tape of group `b` of `B`, with zeros past its own places. -/
def blkT (B : ℕ) (τ : ℕ → Fin κ → Fq) (b : ℕ) : ℕ → Fin κ → Fq := fun i => if i < size κ then τ (place κ B b i) else 0
/-- The lanes of group `b` in `Λ`. -/
def lanesOf (b : ℕ) : Finset (Fin κ) := Finset.univ.filter fun s => ∃ h : b < B, ((⟨b, h⟩ : Fin B), s) ∈ Λ
/-- Group `b`'s part: its tape and its lanes' draws. -/
def partOf (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) (b : ℕ) : (ℕ → Fin κ → Fq) × (Fin κ → Draw) :=
  (blkT B x.1 b, fun s => if h : b < B then x.2 (⟨b, h⟩, s) else 0)

/-- The batch's shift: each group's shift on its places. -/
def Θb (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw) :=
  (fun i s => if i < B * size κ then (θg A (lanesOf Λ (unplace κ B i).1) (partOf x (unplace κ B i).1)).1 (unplace κ B i).2 s else x.1 i s,
   fun bs => (θg A (lanesOf Λ bs.1.val) (partOf x bs.1.val)).2 bs.2)

theorem Θb_fst (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) (i : ℕ) (s : Fin κ) :
    (Θb A Λ x).1 i s =
      if i < B * size κ then (θg A (lanesOf Λ (unplace κ B i).1) (partOf x (unplace κ B i).1)).1 (unplace κ B i).2 s else x.1 i s := rfl
theorem Θb_snd (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) (bs : Fin B × Fin κ) :
    (Θb A Λ x).2 bs = (θg A (lanesOf Λ bs.1.val) (partOf x bs.1.val)).2 bs.2 := rfl

theorem θg_high (Λ' : Finset (Fin κ)) (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) {i : ℕ} (hi : size κ ≤ i) (s : Fin κ) :
    (θg A Λ' x).1 i s = x.1 i s := by
  rw [θg_fst]
  by_cases h : sel A Λ' x.1 s
  · rw [if_pos h]; exact laneMove_high A _ _ _ _ κ hi
  · rw [if_neg h]

/-- Each group of the shifted batch holds its group's shifted part. -/
theorem partOf_Θb (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) {b : ℕ} (hb : b < B) :
    partOf (Θb A Λ x) b = θg A (lanesOf Λ b) (partOf x b) := by
  refine Prod.ext (funext fun i => funext fun s => ?_) (funext fun s => ?_)
  · show blkT B (Θb A Λ x).1 b i s = _
    by_cases hi : i < size κ
    · rw [blkT, if_pos hi, Θb_fst, if_pos (place_lt hb hi), unplace_place hb hi]
    · rw [θg_high A _ _ (not_lt.1 hi)]
      simp only [blkT, partOf, if_neg hi]
  · show (if h : b < B then (Θb A Λ x).2 (⟨b, h⟩, s) else 0) = _
    rw [dif_pos hb, Θb_snd]

/-- The batch's shift is its own inverse. -/
theorem Θb_Θb (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) : Θb A Λ (Θb A Λ x) = x := by
  refine Prod.ext (funext fun i => funext fun s => ?_) (funext fun bs => ?_)
  · by_cases h : i < B * size κ
    · obtain ⟨h1, h2, h3⟩ := place_unplace h
      rw [Θb_fst, if_pos h, partOf_Θb A Λ x h1, θg_θg]
      simp only [partOf, blkT, if_pos h2]
      rw [h3]
    · rw [Θb_fst, if_neg h, Θb_fst, if_neg h]
  · rw [Θb_snd, partOf_Θb A Λ x bs.1.2, θg_θg]
    simp only [partOf, dif_pos bs.1.2]
end Batch

/-! ## The claim -/

section Claim
variable {κ B : ℕ} (A : Mat) (Λ : Finset (Fin B × Fin κ))

theorem groups_blk (τ : ℕ → Fin κ → Fq) :
    groups LinearMap.id B A τ = Circ.all B fun b => prepare LinearMap.id A (blkT B τ b) := by
  unfold groups
  refine congrArg (Circ.all B) (funext fun b => ?_)
  exact prepareBy_reads LinearMap.id _ A fun i hi => by simp only [blkT, if_pos hi]

theorem blkT_Θb (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) (b : Fin B) :
    blkT B (Θb A Λ x).1 b = (θg A (lanesOf Λ b) (partOf x b)).1 := congrArg Prod.fst (partOf_Θb A Λ x b.2)

theorem outOf_d {pub : (Fin κ → Fq) →ₗ[Fq] Fin κ → Fq} {step : Fin 3 → Fq → Fq → Fq → Fq} (τ : ℕ → Fin κ → Fq) (an : Ans κ) :
    (outOf pub step τ an).d = an.o6 := rfl
theorem outOf_void {pub : (Fin κ → Fq) →ₗ[Fq] Fin κ → Fq} {step : Fin 3 → Fq → Fq → Fq → Fq} (τ τ' : ℕ → Fin κ → Fq)
    (an : Ans κ) : (outOf pub step τ an).void = (outOf pub step τ' an).void := rfl

theorem mem_lanesOf {b : Fin B} {s : Fin κ} : s ∈ lanesOf Λ b.val ↔ (b, s) ∈ Λ := by
  simp only [lanesOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨b.2, h⟩⟩
theorem partOf_snd (x : (ℕ → Fin κ → Fq) × (Fin B × Fin κ → Draw)) (b : Fin B) (s : Fin κ) :
    (partOf x b.val).2 s = x.2 (b, s) := by
  simp only [partOf, dif_pos b.2]

/-- **Prepares.** -/
theorem prepares : Prepares := by
  intro κ B A Λ
  refine ⟨⟨Θb A Λ, Θb A Λ, Θb_Θb A Λ, Θb_Θb A Λ⟩, fun x i hi => ?_, fun τ δ => ?_⟩
  · funext s
    show (Θb A Λ x).1 i s = x.1 i s
    rw [Θb_fst, if_neg (not_lt.2 hi)]
  · simp only [Equiv.coe_fn_mk]
    rw [groups_blk, groups_blk]
    have hans (b : Fin B) : clearAns cs A (blkT B (Θb A Λ (τ, δ)).1 b) = clearAns cs A (blkT B τ b) := by
      rw [blkT_Θb]; exact θg_ans (partOf (τ, δ) b)
    have hrun (τ' : ℕ → Fin κ → Fq) (b : Fin B) : ((Circ.all B fun b => prepare LinearMap.id A (blkT B τ' b)).run.2 b) =
        outOf LinearMap.id cs (blkT B τ' b) (clearAns cs A (blkT B τ' b)) := by
      rw [Circ.all_run]; exact run_prepareBy _ A _
    refine ⟨Circ.all_opened_congr B fun b => ?_, fun b => ?_⟩
    · show (prepareBy LinearMap.id cs A _).opened = (prepareBy LinearMap.id cs A _).opened
      rw [opened_prepareBy, opened_prepareBy, hans]
    · rw [hrun, hrun, hans, outOf_d, outOf_d, outOf_void (blkT B (Θb A Λ (τ, δ)).1 b) (blkT B τ b)]
      refine ⟨rfl, rfl, fun s => ⟨?_, fun hs => ?_⟩⟩
      · rw [blkT_Θb]
        have hl := θg_lane (A := A) (Λ := lanesOf Λ b) (partOf (τ, δ) b) s
        have hp1 : (partOf (τ, δ) ↑b).1 = blkT B τ b := rfl
        rw [hp1] at hl
        rw [hl]
        have hsel : sel A (lanesOf Λ b) (blkT B τ b) s ↔
            (b, s) ∈ Λ ∧ (outOf LinearMap.id cs (blkT B τ b) (clearAns cs A (blkT B τ b))).void s = false := by
          simp only [sel, mem_lanesOf]
        by_cases h : (b, s) ∈ Λ ∧ (outOf LinearMap.id cs (blkT B τ b) (clearAns cs A (blkT B τ b))).void s = false
        · rw [if_pos (hsel.2 h), if_pos h, partOf_snd]
        · rw [if_neg (fun e => h (hsel.1 e)), if_neg h]
      · have hns : ¬ sel A (lanesOf Λ b) (partOf (τ, δ) b).1 s := by
          rintro ⟨h1, h2⟩
          rcases hs with hs | hs
          · exact hs (mem_lanesOf Λ |>.1 h1)
          · have : (outOf LinearMap.id cs (blkT B τ b) (clearAns cs A (blkT B τ b))).void s = false := h2
            rw [hs] at this; exact Bool.noConfusion this
        refine ⟨?_, fun i hi => ?_⟩
        · show (Θb A Λ (τ, δ)).2 (b, s) = δ (b, s)
          rw [Θb_snd, θg_snd, if_neg hns, partOf_snd]
        · show (Θb A Λ (τ, δ)).1 (place κ B b.val i) s = _
          rw [Θb_fst, if_pos (place_lt b.2 hi), unplace_place b.2 hi, θg_fst, if_neg hns]
          simp only [partOf, blkT, if_pos hi]
end Claim
end GyreHelped.Engine.Circuit
