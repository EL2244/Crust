-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeReads`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeWalk
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

def PairsIn (C : Submodule Fp Affine) (l : List (Affine × Affine)) : Prop := ∀ z ∈ l, z.1 ∈ C ∧ z.2 ∈ C

variable (F : Facts t)
include F

theorem Facts.block_lt {j : ℕ} (hj : j < 3 * polysPerVector t) : inBlock t 1 (j / (44 * polysPerUnit t) / 3) (j % (44 * polysPerUnit t)) < polysPerVector t := by
  have hc := F.c_pos
  have hB := F.B_blocks
  have h1 : j / (44 * polysPerUnit t) < 3 * (t.attempts / 4) :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [hB] at hj; linarith)
  have h2 : j / (44 * polysPerUnit t) / 3 < t.attempts / 4 := by omega
  have h3 : j % (44 * polysPerUnit t) < 44 * polysPerUnit t := Nat.mod_lt _ (by omega)
  unfold inBlock
  rw [Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3, hB]
  simp only [Nat.mul_zero, zero_add]
  exact split_lt h3 h2
theorem Facts.sign_block {w : Fp} {e p : ℕ} (he : e < 22) (hp : p < polysPerVector t) :
    (sign t w (inBlock t 22 e p)).1 ∈ plainSub t (place t false 4) ∧ (sign t w (inBlock t 22 e p)).2 ∈ plainSub t (place t false 4) :=
  sign_plain (by have := F.inBlock_lt he hp; unfold roots; omega)
theorem Facts.signs_in {w : Fin 14 → ℤ} {p : ℕ} (hp : p < polysPerVector t) : PairsIn (plainSub t (place t false 4)) (signs t w p) := by
  intro z hz
  simp only [signs, List.mem_ofFn] at hz
  obtain ⟨e, rfl⟩ := hz
  exact F.sign_block (by omega) hp

theorem Facts.flight4 : ∀ x ∈ claimsAt t 4, x.v ∈ plainSub t (place t false 4) ∧ PairsIn (plainSub t (place t false 4)) x.pairs := by
  have e : prog t 0 = program t := prog.eq_1 t
  unfold claimsAt
  rw [show (4 : ℕ) - 4 = 0 from rfl, e]
  unfold program
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [zeroed_4] at hj
  have C := plainSub t (place t false 4)
  split_ifs with h1 h2 h3
  · refine ⟨Submodule.smul_mem _ _ (one_plain _), fun z hz => ?_⟩
    simp only [List.mem_singleton] at hz; subst hz
    exact sign_plain (by unfold roots; omega)
  · exact ⟨Submodule.zero_mem _, F.signs_in (F.block_lt (by omega))⟩
  · refine ⟨Submodule.smul_mem _ _ (one_plain _), fun z hz => ?_⟩
    simp only [List.mem_map, List.mem_range'] at hz
    obtain ⟨e, he, rfl⟩ := hz
    exact F.sign_block (by omega) (F.block_lt (by omega))
  · refine ⟨Submodule.zero_mem _, fun z hz => ?_⟩
    simp only [List.mem_singleton] at hz; subst hz
    exact F.sign_block (by omega) (F.block_lt (by omega))

theorem Facts.claims_in (hc : CoinsProf) {n : ℕ} (hn : n ∈ Icc 4 11) : ∀ x ∈ claimsAt t n, x.v ∈ plainSub t (place t false n) ∧
    PairsIn (plainSub t (place t false n)) x.pairs := by
  by_cases h4 : n = 4
  · subst h4; exact F.flight4
  intro x hx
  obtain ⟨hv, hp⟩ := claims_read F hc (n := n) (by simp at hn ⊢; omega) x hx
  exact ⟨hv, hp⟩

theorem Facts.paley_lt {p e : ℕ} (hp : p < polysPerVector t) (he : e < 44) :
    polysPerUnit t * (p / polysPerUnit t - p / polysPerUnit t % 44 + e) + p % polysPerUnit t < polysPerVector t := by
  have hc := F.c_pos
  obtain ⟨q, hq⟩ := F.Kdvd
  have hu : p / polysPerUnit t < 11 * t.attempts := (Nat.div_lt_iff_lt_mul (by omega)).2 (by unfold polysPerVector at hp; linarith)
  have h44 : p / polysPerUnit t - p / polysPerUnit t % 44 + e < 11 * t.attempts := by
    have := Nat.div_add_mod (p / polysPerUnit t) 44
    have : p / polysPerUnit t / 44 < q := by rw [hq] at hu; omega
    omega
  have : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
  rw [this]
  exact split_lt (Nat.mod_lt _ (by omega)) h44
theorem Facts.leading_in (r : Broadcast G) {n : ℕ} (hn : n ∈ Icc 4 10) : ∀ x ∈ leading t r n, x.l = 0 ∧
    PairsIn (plainSub t (place t false n)) x.pairs ∧ ∀ s < t.slots, x.z s ∈ keptSub t (place t true 7) := by
  intro x hx
  simp only [leading, List.mem_map, List.mem_range] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hp' : p < polysPerVector t := by unfold ahead at hp; split_ifs at hp <;> omega
  have h5 : n = 5 ∨ n = 6 := by unfold ahead at hp; split_ifs at hp with h <;> omega
  have hl5 : place t false 5 ≤ place t false n := place_mono t false (by omega)
  split_ifs with h
  · subst h
    refine ⟨rfl, fun z hz => ?_, fun s _ => Submodule.zero_mem _⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact (F.signs_in hp' z hz).imp (fun h => plain_mono (place_mono t false (by norm_num)) h)
        (fun h => plain_mono (place_mono t false (by norm_num)) h)
    · simp only [List.mem_singleton] at hz; subst hz
      have i3 (i : ℕ) (hi : i < 3) : inBlock t 3 i p < zeroed t 4 := by
        have := F.inBlock_lt hi hp'; rw [zeroed_4]; omega
      exact ⟨out_plain (by norm_num) (i3 0 (by norm_num)), out_plain (by norm_num) (i3 1 (by norm_num))⟩
  · have h6 : n = 6 := by omega
    subst h6
    refine ⟨rfl, fun z hz => ?_, fun s hs => F.nx_kept r hp' hs⟩
    simp only [List.mem_singleton] at hz; subst hz
    refine ⟨plain_mono (place_mono t false (by norm_num)) (out_plain (by norm_num) ?_), ?_⟩
    · have := F.inBlock_lt (show 2 < 3 by norm_num) hp'; rw [zeroed_4]; omega
    · have key : ∀ w : ℕ → Fp, (∑ e ∈ range 44, w e • mixed t (polysPerUnit t * (p / polysPerUnit t - p / polysPerUnit t % 44 + e) + p % polysPerUnit t)) ∈
          plainSub t (place t false 6) := fun w =>
        Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (F.mixed_plain (F.paley_lt hp' (Finset.mem_range.1 he)))
      dsimp only
      exact key fun e => (Nonce.Pal (p / polysPerUnit t % 44) e : Fp)
end MoulinMajority.Adaptive.Packed
