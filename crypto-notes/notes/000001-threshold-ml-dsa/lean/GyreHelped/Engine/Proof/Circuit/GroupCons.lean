import GyreHelped.Engine.Proof.Circuit.LaneRun
/-! # A group whose lanes are live or kept

Let a new group tape keep each lane of an old one, or make it live, with the same picks, along the old run's answers. Then
those answers are the new run's too (`clearAns_of_lanes`): the run in the clear opens the same. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)

theorem ansOf_not_mem {κ : ℕ} {P : Type} [DecidableEq P] {l : List P} {sh : P → Show (Fin κ → Fq)} {p : P} (hp : p ∉ l) :
    ansOf l sh p = 0 := by
  rw [ansOf, List.getD_eq_default]
  rw [List.length_map]
  exact le_of_eq (List.idxOf_eq_length hp).symm

theorem ansOf_eq_of {κ : ℕ} {P : Type} [DecidableEq P] {l : List P} {sh : P → Show (Fin κ → Fq)} {o : P → Fin κ → Fq}
    (h : ∀ p ∈ l, ∀ s, o p s = (sh p).value s) (h0 : ∀ p ∉ l, o p = 0) : o = ansOf l sh := by
  funext p
  by_cases hp : p ∈ l
  · rw [ansOf_mem hp]; exact funext (h p hp)
  · rw [ansOf_not_mem hp, h0 p hp]

section Vals
variable {κ : ℕ} {A : Mat} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292}
  {g : Fin (6 * 256) → Fin 1550} (h : LaneOk A z an s f g)
include h
namespace LaneOk
theorem v1 (n : N1) : (sh1 (κ := κ) z n).value = an.o1 n s := by rw [step1, h.h1]
theorem v2 (n : N2) (hn : n ∈ l2 κ) : (sh2 (prj s) z an n).value = an.o2 n s := by rw [step2 h.h1 h.hz, h.h2 n hn]
theorem v3 (n : N3) : (sh3 (prj s) z an n).value = an.o3 n s := by rw [step3 h.h1 h.h2 h.hz, h.h3]
theorem v4 (c : Cand) : (sh4 (prj s) z an c).value = an.o4 c s := by rw [step4 h.h3, h.h4]
theorem v5 (n : N5) (hn : n ∈ l5 κ) : (sh5 (prj s) z an n).value = an.o5 n s := by
  rw [step5 h.h1 h.h2 h.hz h.ht h.hX h.hR, h.h5 n hn]
theorem v6 (k : NK) : (sh6 (prj s) A z an k).value = an.o6 k s := by
  rw [step6 A h.h1 h.h2 h.h5 h.hz h.ht h.hX h.hR, h.h6]
theorem v7 (k : NK) (hk : k ∈ lS κ) : (sh7 (prj s) z an k).value = an.o7 k s := by
  rw [step7 h.h1 h.hz h.hR h.h6, h.h7 k hk]
theorem v8 (k : NK) : (sh8 (prj s) z an k).value = an.o8 k s := by rw [step8 h.h1 h.h2 h.hz h.hR h.h6 h.h7, h.h8]
theorem v9 (k : NK) (hk : k ∈ lS κ) : (sh9 (prj s) (fun _ => charStep) z an k).value = an.o9 k s := by
  rw [step9 h.h1 h.hz h.hR h.h6 h.h8 rfl (fun k => h.hτ k 0), h.h9 k hk]
theorem v10 (k : NK) : (sh10 (prj s) (fun _ => charStep) z an k).value = an.o10 k s := by
  rw [step10 h.h1 h.h2 h.hz h.hR h.h6 h.h8 rfl (fun k => h.hτ k 0) h.h9, h.h10]
theorem v11 (k : NK) (hk : k ∈ lS κ) : (sh11 (prj s) (fun _ => charStep) z an k).value = an.o11 k s := by
  rw [step11 h.h1 h.hz h.hR h.h10 rfl (fun k => h.hτ k 1), h.h11 k hk]
theorem v12 (k : NK) : (sh12 (prj s) (fun _ => charStep) z an k).value = an.o12 k s := by
  rw [step12 h.h1 h.h2 h.hz h.hR h.h10 rfl (fun k => h.hτ k 1) h.h11, h.h12]
theorem v13 (k : NK) (hk : k ∈ lS κ) : (sh13 (prj s) (fun _ => charStep) z an k).value = an.o13 k s := by
  rw [step13 h.h1 h.hz h.hR h.h10 h.h12 (fun _ => rfl) h.hτ, h.h13 k hk]
end LaneOk
end Vals

theorem cons_round {κ : ℕ} {P : Type} [DecidableEq P] {l : List P} {o : P → Fin κ → Fq} {shO shT : P → Show (Fin κ → Fq)}
    (hcl : o = ansOf l shO) (hval : ∀ p ∈ l, ∀ s, o p s = (shT p).value s) : o = ansOf l shT :=
  ansOf_eq_of hval fun p hp => by rw [hcl, ansOf_not_mem hp]

set_option maxHeartbeats 1000000 in
/-- A group tape that keeps each lane, or makes it live along the old answers, has the old run's answers. -/
theorem clearAns_of_lanes {κ : ℕ} (A : Mat) (τ τ' : ℕ → Fin κ → Fq)
    (hL : ∀ s, (∀ i, τ' i s = τ i s) ∨
      ∃ f g, LaneOk A (fun i => τ' i s) (clearAns (fun _ => charStep) A τ) s f g) :
    clearAns (fun _ => charStep) A τ' = clearAns (fun _ => charStep) A τ := by
  set cs : Fin 3 → Fq → Fq → Fq → Fq := fun _ => charStep
  set an := clearAns cs A τ
  have c1 := cons_round ((cons_clearAns cs A τ).1) (shT := sh1 (κ := κ) τ') fun n hn s => by
    rw [← value_map_prj, map_sh1 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at1 cs A τ s n]
    · exact (h.v1 n).symm
  have c2 := cons_round ((cons_clearAns cs A τ).2.1) (shT := sh2 LinearMap.id τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh2 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at2 cs A τ s hn]
    · exact (h.v2 n hn).symm
  have c3 := cons_round ((cons_clearAns cs A τ).2.2.1) (shT := sh3 LinearMap.id τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh3 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at3 cs A τ s n]
    · exact (h.v3 n).symm
  have c4 := cons_round ((cons_clearAns cs A τ).2.2.2.1) (shT := sh4 LinearMap.id τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh4 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at4 cs A τ s n]
    · exact (h.v4 n).symm
  have c5 := cons_round ((cons_clearAns cs A τ).2.2.2.2.1) (shT := sh5 LinearMap.id τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh5 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at5 cs A τ s hn]
    · exact (h.v5 n hn).symm
  have c6 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.1) (shT := sh6 LinearMap.id A τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh6 (laneHp s) A (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at6 cs A τ s n]
    · exact (h.v6 n).symm
  have c7 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.1) (shT := sh7 LinearMap.id τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh7 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at7 cs A τ s hn]
    · exact (h.v7 n hn).symm
  have c8 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.2.1) (shT := sh8 LinearMap.id τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh8 (laneHp s) (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at8 cs A τ s n]
    · exact (h.v8 n).symm
  have c9 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.2.2.1) (shT := sh9 LinearMap.id cs τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh9 (laneHp s) cs (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at9 cs A τ s hn]
    · exact (h.v9 n hn).symm
  have c10 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.2.2.2.1) (shT := sh10 LinearMap.id cs τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh10 (laneHp s) cs (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at10 cs A τ s n]
    · exact (h.v10 n).symm
  have c11 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.2.2.2.2.1) (shT := sh11 LinearMap.id cs τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh11 (laneHp s) cs (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at11 cs A τ s hn]
    · exact (h.v11 n hn).symm
  have c12 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.2.2.2.2.2.1) (shT := sh12 LinearMap.id cs τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh12 (laneHp s) cs (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at12 cs A τ s n]
    · exact (h.v12 n).symm
  have c13 := cons_round ((cons_clearAns cs A τ).2.2.2.2.2.2.2.2.2.2.2.2) (shT := sh13 LinearMap.id cs τ' an) fun n hn s => by
    rw [← value_map_prj, map_sh13 (laneHp s) cs (laneHF τ' s) (laneHM τ' s)]
    rcases hL s with e | ⟨f, g, h⟩
    · rw [show (fun j => τ' j s) = fun j => τ j s from funext e, ← at13 cs A τ s hn]
    · exact (h.v13 n hn).symm
  exact clearAns_eq cs A τ' ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩
end GyreHelped.Engine.Circuit
