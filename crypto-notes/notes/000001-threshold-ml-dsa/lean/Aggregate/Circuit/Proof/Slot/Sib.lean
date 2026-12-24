import Aggregate.Circuit.Proof.Ball.All
import Aggregate.Circuit.Proof.Ball.Len
import Aggregate.Circuit.Proof.Gates.MldsaSound
import Aggregate.Circuit.Proof.Slot.Free

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem sL_nodup : sL.Nodup := by
  rw [sL_eq]; unfold SibLayout8.Nodup; decide +kernel

theorem row0_masked (m : List Octet) : ∀ x ∈ row0 m, x.Masked :=
  push_masked [] (by simp) _ _ _ _

theorem glueAnds_masked : ∀ x ∈ glueAnds, x.Masked := by
  intro x hx
  simp only [glueAnds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨p, -, hx⟩ := hx
  rcases hx with rfl | rfl | rfl
  · exact pushW_masked _ _ _ _
  · exact pushW_masked _ _ _ _
  · exact pushW_masked _ _ _ _

theorem selAnds_masked : ∀ x ∈ selAnds, x.Masked := by
  intro x hx
  simp only [selAnds, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with (⟨l, -, rfl⟩ | ⟨l, -, rfl⟩) | rfl
  · exact pushW_masked _ _ _ _
  · exact pushW_masked _ _ _ _
  · exact pushW_masked _ _ _ _

theorem pre_masked (m : List Octet) : ∀ x ∈ row0 m ++ glueAnds ++ selAnds ++ sibAnds8 sL, x.Masked := by
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact row0_masked m x h
  · exact glueAnds_masked x h
  · exact selAnds_masked x h
  · exact sibAnds8_masked sL x h

theorem ands_split (m : List Octet) (z : ℕ → W) (h : ∀ x ∈ ands m, x.Ok z) :
    (∀ x ∈ row0 m ++ glueAnds ++ selAnds ++ sibAnds8 sL, x.Ok z) ∧
    (linCol sL.proj).eval z &&& low 49 = 0 ∧ (linSp sL.proj).eval z &&& low 49 = 0 ∧
    (linSign sL.proj).eval z &&& low 49 = 0 ∧ ∀ x ∈ b3Ands, x.Ok z := by
  have hA : ∀ x ∈ andsA m, x.Ok z := fun x hx => h x (List.mem_append_left _ hx)
  have hB : ∀ x ∈ b3Ands, x.Ok z := fun x hx => h x (List.mem_append_right _ hx)
  obtain ⟨m1, e1⟩ := linear_spec _ (pre_masked m) (linCol sL.proj) 49 (by norm_num)
  obtain ⟨m2, e2⟩ := linear_spec _ m1 (linSp sL.proj) 49 (by norm_num)
  obtain ⟨-, e3⟩ := linear_spec _ m2 (linSign sL.proj) 49 (by norm_num)
  obtain ⟨h2, hsign⟩ := (e3 z).1 hA
  obtain ⟨h1, hspc⟩ := (e2 z).1 h2
  obtain ⟨h0, hcol⟩ := (e1 z).1 h1
  exact ⟨h0, hcol, hspc, hsign, hB⟩

theorem slotCirc_rows (m : List Octet) : (slotCirc m).genRows = pairUp (ands m) := by simp only [slotCirc]
theorem slotCirc_units (m : List Octet) : (slotCirc m).units = u0 m ++ [u1 m] ++ u2 ++ u3 := by simp only [slotCirc]
theorem slotCirc_tl (m : List Octet) : (slotCirc m).tl = tl := by simp only [slotCirc]

theorem check_ands (m : List Octet) (z : ℕ → W) (h : (slotCirc m).check z) : ∀ x ∈ ands m, x.Ok z := by
  have h2 := h.2
  rw [slotCirc_rows] at h2
  exact (pairUp_ok z (ands m)).1 h2

theorem slot_sib (m : List Octet) (z : ℕ → W) (h : (slotCirc m).check z) :
    ∃ c, Ball.sampleInBall (lanesBytes (xofLanes8 sL z) 33) = some c ∧ outPairs sL.proj z = pairsOf c := by
  obtain ⟨h0, hcol, hspc, hsign, -⟩ := ands_split m z (check_ands m z h)
  have hs : ∀ x ∈ sibAnds8 sL, x.Ok z := fun x hx => h0 x (List.mem_append_right _ hx)
  exact sib_sound8 sL sL_nodup z hs hcol hspc hsign

end Aggregate.Circuit.Rounds.Circ.Slot
