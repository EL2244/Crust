import GyreHelped.Engine.Proof.Circuit.LaneStep
/-! # A live lane of the run in the clear

Along the answers of the run in the clear, each round's answer at lane `s` is the value of the same show on lane `s` alone
(`at1` to `at13`). A lane that ends live has nonzero fresh values and its own picks, and every answer there is its true
value (`laneOk_of_live`). -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)
open Gyre.Circuit (root)

theorem mem_l1 (n : N1) : n ∈ l1 := by
  rcases n with p | p | t
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_bitList p)))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (mem_tritList p)))
  · exact List.mem_append_right _ (List.mem_map_of_mem (mem_testList t))
theorem mem_l3 (n : N3) : n ∈ l3 := mem_pairs (fun c h => (c, h)) n.1 n.2
theorem mem_lK (k : NK) : k ∈ lK := List.mem_finRange k

section At
variable {κ : ℕ} (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → Fin κ → Fq) (s : Fin κ)
theorem laneHp : ∀ c : Fin κ → Fq, prj s ((LinearMap.id : (Fin κ → Fq) →ₗ[Fq] (Fin κ → Fq)) c) = prj s c := fun _ => rfl
theorem laneHF : ∀ p, prj s (fresh τ p) = fresh (fun j => τ j s) p := fun _ => rfl
theorem laneHM : ∀ k, prj s (mask κ τ k) = mask κ (fun j => τ j s) k := fun _ => rfl

theorem at1 (n : N1) : (clearAns step A τ).o1 n s = (sh1 (κ := κ) (fun j => τ j s) n).value := by
  rw [(cons_clearAns step A τ).1, ansOf_mem (mem_l1 n), ← value_map_prj, map_sh1 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at2 {n : N2} (hn : n ∈ l2 κ) :
    (clearAns step A τ).o2 n s = (sh2 (prj s) (fun j => τ j s) (clearAns step A τ) n).value := by
  rw [(cons_clearAns step A τ).2.1, ansOf_mem hn, ← value_map_prj, map_sh2 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at3 (n : N3) : (clearAns step A τ).o3 n s = (sh3 (prj s) (fun j => τ j s) (clearAns step A τ) n).value := by
  rw [(cons_clearAns step A τ).2.2.1, ansOf_mem (mem_l3 n), ← value_map_prj, map_sh3 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at4 (c : Cand) : (clearAns step A τ).o4 c s = (sh4 (prj s) (fun j => τ j s) (clearAns step A τ) c).value := by
  rw [(cons_clearAns step A τ).2.2.2.1, ansOf_mem (mem_cands c), ← value_map_prj, map_sh4 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at5 {n : N5} (hn : n ∈ l5 κ) :
    (clearAns step A τ).o5 n s = (sh5 (prj s) (fun j => τ j s) (clearAns step A τ) n).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.1, ansOf_mem hn, ← value_map_prj, map_sh5 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at6 (k : NK) : (clearAns step A τ).o6 k s = (sh6 (prj s) A (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.1, ansOf_mem (mem_lK k), ← value_map_prj, map_sh6 (laneHp s) A (laneHF τ s) (laneHM τ s)]
theorem at7 {k : NK} (hk : k ∈ lS κ) :
    (clearAns step A τ).o7 k s = (sh7 (prj s) (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.1, ansOf_mem hk, ← value_map_prj, map_sh7 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at8 (k : NK) : (clearAns step A τ).o8 k s = (sh8 (prj s) (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.2.1, ansOf_mem (mem_lK k), ← value_map_prj, map_sh8 (laneHp s) (laneHF τ s) (laneHM τ s)]
theorem at9 {k : NK} (hk : k ∈ lS κ) :
    (clearAns step A τ).o9 k s = (sh9 (prj s) step (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.2.2.1, ansOf_mem hk, ← value_map_prj, map_sh9 (laneHp s) step (laneHF τ s) (laneHM τ s)]
theorem at10 (k : NK) :
    (clearAns step A τ).o10 k s = (sh10 (prj s) step (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.2.2.2.1, ansOf_mem (mem_lK k), ← value_map_prj,
    map_sh10 (laneHp s) step (laneHF τ s) (laneHM τ s)]
theorem at11 {k : NK} (hk : k ∈ lS κ) :
    (clearAns step A τ).o11 k s = (sh11 (prj s) step (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.2.2.2.2.1, ansOf_mem hk, ← value_map_prj, map_sh11 (laneHp s) step (laneHF τ s) (laneHM τ s)]
theorem at12 (k : NK) :
    (clearAns step A τ).o12 k s = (sh12 (prj s) step (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.2.2.2.2.2.1, ansOf_mem (mem_lK k), ← value_map_prj,
    map_sh12 (laneHp s) step (laneHF τ s) (laneHM τ s)]
theorem at13 {k : NK} (hk : k ∈ lS κ) :
    (clearAns step A τ).o13 k s = (sh13 (prj s) step (fun j => τ j s) (clearAns step A τ) k).value := by
  rw [(cons_clearAns step A τ).2.2.2.2.2.2.2.2.2.2.2.2, ansOf_mem hk, ← value_map_prj, map_sh13 (laneHp s) step (laneHF τ s) (laneHM τ s)]
end At

/-! ## A live lane -/

/-- Lane `s` along the answers `an` is live with the picks `f` and `g`: its fresh values are nonzero, it keeps its own picks, and
every answer there is its true value, opened or less its mask. -/
structure LaneOk {κ : ℕ} (A : Mat) (z : ℕ → Fq) (an : Ans κ) (s : Fin κ) (f : Fin (5 * 256) → Fin 1292)
    (g : Fin (6 * 256) → Fin 1550) : Prop where
  hz : ∀ p, fresh z (.bit p) ≠ 0
  ht : ∀ p, fresh z (.trit p) ≠ 0
  hc : ∀ c, fresh z (.cand c) ≠ 0
  hτ : ∀ k j, fresh z (.test (k, j)) ≠ 0
  ownX : ownX an s = some f
  ownR : ownR an s = some g
  hX : ∀ i, pickX an s i = f i
  hR : ∀ k, pickR an s k = g k
  h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n
  h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n
  h3 : ∀ n, an.o3 n s = ideal3 (κ := κ) z n
  h4 : ∀ c, an.o4 c s = ideal4 z c
  h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n
  h6 : ∀ k, an.o6 k s = tvD z f g A k
  h7 : ∀ k ∈ lS κ, an.o7 k s = tvForm z f g A 0 k - mask κ z (.form 0 k)
  h8 : ∀ k, an.o8 k s = tvTest z f g A 0 k
  h9 : ∀ k ∈ lS κ, an.o9 k s = tvForm z f g A 1 k - mask κ z (.form 1 k)
  h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k
  h11 : ∀ k ∈ lS κ, an.o11 k s = tvForm z f g A 2 k - mask κ z (.form 2 k)
  h12 : ∀ k, an.o12 k s = tvTest z f g A 2 k
  h13 : ∀ k ∈ lS κ, an.o13 k s = tvE z f g A k - mask κ z (.e k)

section Live
variable {κ : ℕ} (A : Mat) (τ : ℕ → Fin κ → Fq) (s : Fin κ)

theorem ne_of_mul_self_ne {x : Fq} (h : x * x ≠ 0) : x ≠ 0 := fun e => h (by rw [e, mul_zero])

/-- A lane that the run in the clear leaves live is live along its answers, with its own picks. -/
theorem laneOk_of_live (hv : (outOf LinearMap.id (fun _ => charStep) τ (clearAns (fun _ => charStep) A τ)).void s = false) :
    ∃ f g, LaneOk A (fun j => τ j s) (clearAns (fun _ => charStep) A τ) s f g := by
  set an := clearAns (fun _ => charStep) A τ with han
  set z : ℕ → Fq := fun j => τ j s
  have hv' : live an s = true ∧ ¬ ∃ k, an.o8 k s = 0 ∨ an.o10 k s = 0 ∨ an.o12 k s = 0 := by
    simp only [outOf, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hv
    exact hv
  obtain ⟨hl, ht0⟩ := hv'
  simp only [live, Bool.and_eq_true, Bool.not_eq_true', early, decide_eq_false_iff_not, not_or] at hl
  obtain ⟨⟨⟨hP1, hP2, hP3⟩, hxs⟩, hrs⟩ := hl
  push_neg at hP1 hP2 hP3
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hxs
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hrs
  have hlive : live an s = true := by simp [live, early, hf, hg, hP1, hP2, hP3]
  have hX : ∀ i, pickX an s i = f i := fun i => by simp [pickX, lanePicks, hlive, hf]
  have hR : ∀ k, pickR an s k = g k := fun k => by simp [pickR, lanePicks, hlive, hg]
  have h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n := fun n => by rw [at1, step1]
  have hz : ∀ p, fresh z (.bit p) ≠ 0 := fun p => ne_of_mul_self_ne (by have := (hP1 p).1; rwa [h1] at this)
  have h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n := fun n hn => by rw [at2 _ _ _ _ hn, step2 h1 hz]
  have ht : ∀ p, fresh z (.trit p) ≠ 0 := fun p => by
    have := (hP2 p).1; rw [h2 _ (mem_l2_cube p)] at this
    exact ne_of_mul_self_ne (left_ne_zero_of_mul (show fresh z (.trit p) * fresh z (.trit p) * fresh z (.trit p) ≠ 0 by
      rw [mul_assoc]; exact this))
  have h3 : ∀ n, an.o3 n s = ideal3 (κ := κ) z n := fun n => by rw [at3, step3 h1 h2 hz]
  have h4 : ∀ c, an.o4 c s = ideal4 z c := fun c => by rw [at4, step4 h3]
  have hc : ∀ c, fresh z (.cand c) ≠ 0 := fun c => by
    have := hP3 c; rw [h4] at this
    exact left_ne_zero_of_mul (left_ne_zero_of_mul this)
  have h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n := fun n hn => by rw [at5 _ _ _ _ hn, step5 h1 h2 hz ht hX hR]
  have h6 : ∀ k, an.o6 k s = tvD z f g A k := fun k => by rw [at6, step6 A h1 h2 h5 hz ht hX hR]
  have h7 : ∀ k ∈ lS κ, an.o7 k s = tvForm z f g A 0 k - mask κ z (.form 0 k) := fun k hk => by
    rw [at7 _ _ _ _ hk, step7 h1 hz hR h6]
  have h8 : ∀ k, an.o8 k s = tvTest z f g A 0 k := fun k => by rw [at8, step8 h1 h2 hz hR h6 h7]
  push_neg at ht0
  have hτ' (j : Fin 3) (k : NK) (h : tvTest z f g A j k ≠ 0) : fresh z (.test (k, j)) ≠ 0 :=
    ne_of_mul_self_ne (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hτ0 : ∀ k, fresh z (.test (k, 0)) ≠ 0 := fun k => hτ' 0 k (by rw [← h8]; exact (ht0 k).1)
  have h9 : ∀ k ∈ lS κ, an.o9 k s = tvForm z f g A 1 k - mask κ z (.form 1 k) := fun k hk => by
    rw [at9 _ _ _ _ hk, step9 h1 hz hR h6 h8 rfl hτ0]
  have h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k := fun k => by rw [at10, step10 h1 h2 hz hR h6 h8 rfl hτ0 h9]
  have hτ1 : ∀ k, fresh z (.test (k, 1)) ≠ 0 := fun k => hτ' 1 k (by rw [← h10]; exact (ht0 k).2.1)
  have h11 : ∀ k ∈ lS κ, an.o11 k s = tvForm z f g A 2 k - mask κ z (.form 2 k) := fun k hk => by
    rw [at11 _ _ _ _ hk, step11 h1 hz hR h10 rfl hτ1]
  have h12 : ∀ k, an.o12 k s = tvTest z f g A 2 k := fun k => by rw [at12, step12 h1 h2 hz hR h10 rfl hτ1 h11]
  have hτ2 : ∀ k, fresh z (.test (k, 2)) ≠ 0 := fun k => hτ' 2 k (by rw [← h12]; exact (ht0 k).2.2)
  have hτ : ∀ k j, fresh z (.test (k, j)) ≠ 0 := fun k j => by
    fin_cases j
    exacts [hτ0 k, hτ1 k, hτ2 k]
  have h13 : ∀ k ∈ lS κ, an.o13 k s = tvE z f g A k - mask κ z (.e k) := fun k hk => by
    rw [at13 _ _ _ _ hk, step13 h1 hz hR h10 h12 (fun _ => rfl) hτ]
  exact ⟨f, g, hz, ht, hc, hτ, hf, hg, hX, hR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
end Live
end GyreHelped.Engine.Circuit
