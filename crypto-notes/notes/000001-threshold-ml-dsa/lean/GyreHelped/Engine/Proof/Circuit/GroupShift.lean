import GyreHelped.Engine.Proof.Circuit.LaneMove
/-! # The shift of a group

For a set `Λ` of lanes of one group, the shift moves each lane of `Λ` that the run leaves live to the hidden values of its
draw (`θg`), keeps the other lanes and draws, and is its own inverse. The run on the shifted tape has the old answers, so it
opens the same, and each moved lane gives the values of its draw. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)

/-- The design's rule after the character tests. -/
abbrev cs : Fin 3 → Fq → Fq → Fq → Fq := fun _ => charStep

section Group
variable {κ : ℕ} (A : Mat) (Λ : Finset (Fin κ))
/-- Lane `s` of a group tape. -/
def laneOf (τ : ℕ → Fin κ → Fq) (s : Fin κ) : ℕ → Fq := fun i => τ i s
/-- The lane is moved: it is in `Λ`, and the run leaves it live. -/
def sel (τ : ℕ → Fin κ → Fq) (s : Fin κ) : Prop :=
  s ∈ Λ ∧ (outOf LinearMap.id cs τ (clearAns cs A τ)).void s = false
/-- The lane's picks for `ξ` and for `R`. -/
def pfX (τ : ℕ → Fin κ → Fq) (s : Fin κ) : Fin (5 * 256) → Fin 1292 :=
  (ownX (clearAns cs A τ) s).getD (Fin.castLE (by norm_num))
def pfR (τ : ℕ → Fin κ → Fq) (s : Fin κ) : Fin (6 * 256) → Fin 1550 :=
  (ownR (clearAns cs A τ) s).getD (Fin.castLE (by norm_num))
/-- The lane's hidden values. -/
def hOld (τ : ℕ → Fin κ → Fq) (s : Fin κ) : Draw := Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf (laneOf τ s)) (pfX A τ s)
/-- The shift of a group: each moved lane takes the hidden values of its draw, whose old values it gives back. -/
def θg (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) : (ℕ → Fin κ → Fq) × (Fin κ → Draw) :=
  (fun i s => if sel A Λ x.1 s then
      laneMove A (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s) (moveTo A (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s) (x.2 s)) κ i
    else x.1 i s,
   fun s => if sel A Λ x.1 s then hOld A x.1 s else x.2 s)

variable {A Λ}
theorem sel_ok {τ : ℕ → Fin κ → Fq} {s : Fin κ} (h : sel A Λ τ s) :
    LaneOk A (laneOf τ s) (clearAns cs A τ) s (pfX A τ s) (pfR A τ s) := by
  obtain ⟨f, g, hL⟩ := laneOk_of_live A τ s h.2
  have ef : pfX A τ s = f := by rw [pfX, hL.ownX]; rfl
  have eg : pfR A τ s = g := by rw [pfR, hL.ownR]; rfl
  rw [ef, eg]; exact hL

theorem laneOf_θg (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (s : Fin κ) :
    laneOf (θg A Λ x).1 s = if sel A Λ x.1 s then laneMove A (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s)
      (moveTo A (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s) (x.2 s)) κ else laneOf x.1 s := by
  funext i; simp only [laneOf, θg]; split_ifs <;> rfl

/-- The shifted group has the old run's answers. -/
theorem θg_ans (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) : clearAns cs A (θg A Λ x).1 = clearAns cs A x.1 := by
  refine clearAns_of_lanes A x.1 (θg A Λ x).1 fun s => ?_
  by_cases h : sel A Λ x.1 s
  · right
    refine ⟨pfX A x.1 s, pfR A x.1 s, ?_⟩
    have := (laneOk_move (κ := κ) (sel_ok h) (x.2 s)).1
    rw [show (fun i => (θg A Λ x).1 i s) = laneOf (θg A Λ x).1 s from rfl, laneOf_θg, if_pos h]
    exact this
  · left
    intro i
    simp only [θg, if_neg h]

theorem sel_θg (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (s : Fin κ) : sel A Λ (θg A Λ x).1 s ↔ sel A Λ x.1 s := by
  simp only [sel, θg_ans]; rfl
theorem pfX_θg (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (s : Fin κ) : pfX A (θg A Λ x).1 s = pfX A x.1 s := by
  simp only [pfX, θg_ans]
theorem pfR_θg (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (s : Fin κ) : pfR A (θg A Λ x).1 s = pfR A x.1 s := by
  simp only [pfR, θg_ans]

theorem θg_fst (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (i : ℕ) (s : Fin κ) :
    (θg A Λ x).1 i s = if sel A Λ x.1 s then laneMove A (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s)
      (moveTo A (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s) (x.2 s)) κ i else x.1 i s := rfl
theorem θg_snd (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (s : Fin κ) :
    (θg A Λ x).2 s = if sel A Λ x.1 s then hOld A x.1 s else x.2 s := rfl

/-- The shift of a group is its own inverse. -/
theorem θg_θg (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) : θg A Λ (θg A Λ x) = x := by
  refine Prod.ext (funext fun i => funext fun s => ?_) (funext fun s => ?_)
  · rw [θg_fst]
    by_cases h : sel A Λ x.1 s
    · rw [if_pos ((sel_θg x s).2 h), pfX_θg, pfR_θg, laneOf_θg, if_pos h, θg_snd, if_pos h, hOld]
      exact congrFun (laneMove_back (sel_ok h) (x.2 s)) i
    · rw [if_neg (fun e => h ((sel_θg x s).1 e)), θg_fst, if_neg h]
  · rw [θg_snd]
    by_cases h : sel A Λ x.1 s
    · rw [if_pos ((sel_θg x s).2 h), hOld, pfX_θg, laneOf_θg, if_pos h]
      exact (laneOk_move (κ := κ) (sel_ok h) (x.2 s)).2.1
    · rw [if_neg (fun e => h ((sel_θg x s).1 e)), θg_snd, if_neg h]
end Group

/-! ## What the shifted group gives -/

section Out
variable {κ : ℕ} {A : Mat} {Λ : Finset (Fin κ)}

/-- A lane's values on all lanes are those of its lane alone. -/
theorem lane_proj (τ : ℕ → Fin κ → Fq) (an : Ans κ) (s : Fin κ) :
    (outOf LinearMap.id cs τ an).lane s = ⟨fun i => (outOf (prj s) cs (laneOf τ s) an).xi i,
      fun k => (outOf (prj s) cs (laneOf τ s) an).x k, fun k => (outOf (prj s) cs (laneOf τ s) an).e k,
      fun i => ((outOf (prj s) cs (laneOf τ s) an).m i).value⟩ := by
  have e := map_outOf (f := prj s) (laneHp s) cs (τ := τ) (τ' := laneOf τ s) (laneHF τ s) (laneHM τ s) an
  rw [← e]
  simp only [Out.lane, Out.map, Function.comp_def, value_map_prj]
  rfl

/-- Each moved lane gives the values of its draw under its `D`, and the others keep theirs. -/
theorem θg_lane (x : (ℕ → Fin κ → Fq) × (Fin κ → Draw)) (s : Fin κ) :
    (outOf LinearMap.id cs (θg A Λ x).1 (clearAns cs A x.1)).lane s =
      if sel A Λ x.1 s then (x.2 s).lane A (fun k => (clearAns cs A x.1).o6 k s)
      else (outOf LinearMap.id cs x.1 (clearAns cs A x.1)).lane s := by
  rw [lane_proj, lane_proj, laneOf_θg]
  by_cases h : sel A Λ x.1 s
  · rw [if_pos h, if_pos h]
    have hL := sel_ok h
    obtain ⟨hL', hδ, hD⟩ := laneOk_move (κ := κ) hL (x.2 s)
    obtain ⟨o1, o2, o3, o4⟩ := outputs hL'.h1 hL'.h2 hL'.h5 hL'.h6 hL'.h10 hL'.h12 hL'.h13 hL'.hz hL'.ht hL'.hτ hL'.hX hL'.hR
      (fun _ => rfl)
    have hl := lane_eq A hL'.nonZero hL'.pickX hL'.pickR
    rw [hδ, hD] at hl
    have hd : (fun k => (clearAns cs A x.1).o6 k s) = tvD (laneOf x.1 s) (pfX A x.1 s) (pfR A x.1 s) A := funext hL.h6
    rw [hd, hl]
    simp only [o1, o2, o3, o4, hD]
  · rw [if_neg h, if_neg h]
end Out
end GyreHelped.Engine.Circuit
