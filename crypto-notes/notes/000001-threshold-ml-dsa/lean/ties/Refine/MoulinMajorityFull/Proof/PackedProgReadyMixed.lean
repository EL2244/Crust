import Refine.MoulinMajorityFull.Proof.PackedCheckReady
import Refine.MoulinMajorityFull.Proof.PackedProgReadyKind
open Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def mixAt (t : MoulinMajority.Task G) (V : Dealt) (e j : ℕ) : List (Kd × Fp) :=
  if e = 3 then [(.square, 0), (.square, 0)]
  else [(kdOf (kindOf t e j), if kindOf t e j = .Mixed then MoulinMajority.read V (Packed.mixed t j) else 0)]

theorem mixed_index {A R : List (Kd × Fp)} {B : ℕ} {g : ℕ → Fp} (hA : ∀ x ∈ A, x.1 ≠ .mixed) (hR : ∀ x ∈ R, x.1 ≠ .mixed)
    (j : ℕ) (hj : j < (A ++ (List.range B).map (fun p => (Kd.mixed, g p)) ++ R).length) :
    ((A ++ (List.range B).map (fun p => (Kd.mixed, g p)) ++ R)[j].1 = .mixed ↔ A.length ≤ j ∧ j < A.length + B) ∧
    ((A ++ (List.range B).map (fun p => (Kd.mixed, g p)) ++ R)[j].1 = .mixed →
      (A ++ (List.range B).map (fun p => (Kd.mixed, g p)) ++ R)[j].2 = g (j - A.length)) := by
  simp only [List.append_assoc] at hj ⊢
  by_cases h1 : j < A.length
  · rw [List.getElem_append_left h1]
    exact ⟨⟨fun e => absurd e (hA _ (List.getElem_mem h1)), fun e => by omega⟩, fun e => absurd e (hA _ (List.getElem_mem h1))⟩
  · rw [List.getElem_append_right (by omega)]
    by_cases h2 : j - A.length < B
    · rw [List.getElem_append_left (by simpa using h2)]
      simp only [List.getElem_map, List.getElem_range]
      simp only [true_iff, forall_const]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
    · rw [List.getElem_append_right (by simpa using h2)]
      have hm : ∀ (k : ℕ) (hk : k < R.length), R[k].1 ≠ .mixed := fun k hk => hR _ (List.getElem_mem hk)
      exact ⟨⟨fun e => absurd e (hm _ _), fun e => by omega⟩, fun e => absurd e (hm _ _)⟩

theorem mixAt_split (V : Dealt) : ∃ A R, (∀ x ∈ A, x.1 ≠ .mixed) ∧ (∀ x ∈ R, x.1 ≠ .mixed) ∧
    A.length = mixBase t ∧ (valuesTo t 12).flatMap (fun x : ℕ × ℕ => mixAt t V x.1 x.2) =
      A ++ (List.range (polysPerVector t)).map (fun p => (Kd.mixed, MoulinMajority.read V (Packed.mixed t p))) ++ R := by
  have hnot5 : ∀ e j, e ≠ 5 → kindOf t e j ≠ .Mixed := by
    intro e j he; unfold kindOf; split_ifs <;> simp_all
  have hsplit : valuesTo t 12 = ((List.range (openedIn t 3)).map (3, ·) ++ (List.range (openedIn t 4)).map (4, ·)) ++
      ((List.range (polysPerVector t)).map (5, ·) ++ ((List.range (zeroed t 5)).map (polysPerVector t + ·)).map (5, ·)) ++
      (List.range' 6 6).flatMap (fun e => (List.range (openedIn t e)).map (e, ·)) := by
    have h5 : openedIn t 5 = polysPerVector t + zeroed t 5 := by simp [openedIn, Packed.ahead]
    unfold valuesTo
    rw [show List.range' 3 (12 - 3) = [3, 4, 5] ++ List.range' 6 6 by rfl, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h5, List.range_add]
    simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  refine ⟨((List.range (openedIn t 3)).map (3, ·) ++ (List.range (openedIn t 4)).map (4, ·)).flatMap (fun x : ℕ × ℕ => mixAt t V x.1 x.2),
    (((List.range (zeroed t 5)).map (polysPerVector t + ·)).map (5, ·) ++
      (List.range' 6 6).flatMap (fun e => (List.range (openedIn t e)).map (e, ·))).flatMap (fun x : ℕ × ℕ => mixAt t V x.1 x.2),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at hx
    obtain ⟨y, hy, hx⟩ := hx
    rcases hy with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · simp [mixAt] at hx; rcases hx with rfl | rfl <;> simp
    · simp only [mixAt, if_neg (show (4 : ℕ) ≠ 3 by omega), List.mem_singleton] at hx
      subst hx
      have : kindOf t 4 j = .Masked := by simp [kindOf]
      simp [this, kdOf]
  · intro x hx
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at hx
    obtain ⟨y, hy, hx⟩ := hx
    rcases hy with ⟨j, ⟨q, -, rfl⟩, rfl⟩ | ⟨e, he, ⟨j, -, rfl⟩⟩
    · simp only [mixAt, if_neg (show (5 : ℕ) ≠ 3 by omega), List.mem_singleton] at hx
      subst hx
      have : kindOf t 5 (polysPerVector t + q) = .Masked := by simp [kindOf]
      simp [this, kdOf]
    · rw [List.mem_range'] at he
      simp only [mixAt, if_neg (show e ≠ 3 by omega), List.mem_singleton] at hx
      subst hx
      have h5 := hnot5 e j (by omega)
      revert h5; cases kindOf t e j <;> simp [kdOf]
  · simp only [List.flatMap_append, List.length_append, List.length_flatMap, List.map_map, Function.comp_def, mixAt]
    simp [List.sum_replicate, openedIn, Packed.ahead, zeroed, mixBase]
    ring
  · rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_append]
    have hm : ((List.range (polysPerVector t)).map (5, ·)).flatMap (fun x : ℕ × ℕ => mixAt t V x.1 x.2) =
        (List.range (polysPerVector t)).map (fun p => (Kd.mixed, MoulinMajority.read V (Packed.mixed t p))) := by
      rw [List.flatMap_map]
      simp only [mixAt, if_neg (show (5 : ℕ) ≠ 3 by omega)]
      rw [flatMap_single]
      refine List.map_congr_left fun p hp => ?_
      rw [List.mem_range] at hp
      have : kindOf t 5 p = .Mixed := by simp [kindOf, hp]
      simp [this, kdOf]
    simp only [List.flatMap_append, hm, List.append_assoc]
end Refine.MoulinMajorityFull.Packed
