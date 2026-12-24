-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeProg`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapePlan
import MoulinMajority.Adaptive.Static.Proof.Packed.SizePlaces
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

def progProf (t : Task G) (j : ℕ) : List (Option Bool) × ℕ :=
  if j = 0 then (List.replicate (zeroed t 4) (some false), 22 * polysPerVector t + 764 * attemptGroups t) else coinProf (attemptGroups t) (j - 1)

theorem sum_blocks (a n : ℕ) (ha : 0 < a) (f : ℕ → ℕ) :
    ((List.range (a * n)).map fun j => f (j / a)).sum = a * ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, ih, List.range_succ, List.map_append,
      List.sum_append, List.map_map]
    have e : ∀ i ∈ List.range a, ((fun j => f (j / a)) ∘ (a * n + ·)) i = f n := fun i hi => by
      simp only [Function.comp, List.mem_range] at hi ⊢
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hi, zero_add]
    rw [List.map_congr_left e, List.map_const', List.sum_replicate, smul_eq_mul]
    simp; ring
theorem sum_mod3 (M : ℕ) (f : ℕ → ℕ) : ((List.range (3 * M)).map fun e => f (e % 3)).sum = M * (f 0 + f 1 + f 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, ih, List.map_map]
    have : (List.range 3).map ((fun e => f (e % 3)) ∘ (3 * M + ·)) = [f 0, f 1, f 2] := by
      simp [List.range_succ, Nat.add_mod]
    rw [this]; simp; ring

theorem program_products (F : Facts t) : ∀ (cl : List (Relation Affine)) k, program t = .step cl k →
    cl.map (·.mask) = List.replicate (zeroed t 4) (some false) ∧ productsOf cl = 22 * polysPerVector t + 764 * attemptGroups t := by
  intro cl k h
  unfold program at h
  injection h with hc hk
  subst hc
  constructor
  · simp only [List.map_map]
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨j, -, rfl⟩ := hx
    split_ifs <;> rfl
  · have hc := F.c_pos
    have len : ∀ j, (((fun j => let e := j / (44 * polysPerUnit t); let p := inBlock t 1 (e / 3) (j % (44 * polysPerUnit t))
        if 3 * polysPerVector t ≤ j then (⟨[sign t 2⁻¹ (19 * polysPerVector t + j)], (2⁻¹ : Fp) • 1, false⟩ : Relation Affine)
        else if e % 3 = 0 then ⟨signs t Nonce.V p, 0, false⟩
        else if e % 3 = 1 then ⟨(List.range' 14 7).map fun e => sign t 2⁻¹ (inBlock t 22 e p), (7 / 2 : Fp) • 1, false⟩
        else ⟨[sign t 1 (inBlock t 22 21 p)], 0, false⟩) j).pairs.length) =
        if 3 * polysPerVector t ≤ j then 1 else (fun e => if e % 3 = 0 then 14 else if e % 3 = 1 then 7 else 1) (j / (44 * polysPerUnit t)) := by
      intro j
      dsimp only
      split_ifs <;> simp [signs]
    unfold productsOf
    rw [List.map_map]
    rw [show (fun x : Relation Affine => x.pairs.length) ∘ _ = _ from funext len]
    have hB := F.B_blocks
    rw [zeroed_4, List.range_add, List.map_append, List.sum_append, List.map_map]
    have e1 : (List.range (3 * polysPerVector t)).map (fun j => if 3 * polysPerVector t ≤ j then 1 else
        (fun e => if e % 3 = 0 then 14 else if e % 3 = 1 then 7 else 1) (j / (44 * polysPerUnit t))) =
        (List.range (44 * polysPerUnit t * (3 * (t.attempts / 4)))).map fun j =>
          (fun e => if e % 3 = 0 then 14 else if e % 3 = 1 then 7 else 1) (j / (44 * polysPerUnit t)) := by
      rw [show 44 * polysPerUnit t * (3 * (t.attempts / 4)) = 3 * polysPerVector t by rw [hB]; ring]
      refine List.map_congr_left fun j hj => ?_
      rw [if_neg (by simp at hj; omega)]
    have e2 : (List.range (764 * attemptGroups t)).map ((fun j => if 3 * polysPerVector t ≤ j then 1 else
        (fun e => if e % 3 = 0 then 14 else if e % 3 = 1 then 7 else 1) (j / (44 * polysPerUnit t))) ∘ (3 * polysPerVector t + ·)) =
        List.replicate (764 * attemptGroups t) 1 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_map, List.mem_range, Function.comp] at hx
      obtain ⟨j, -, rfl⟩ := hx
      rw [if_pos (by omega)]
    have h3 := sum_mod3 (t.attempts / 4) (fun r => if r = 0 then 14 else if r = 1 then 7 else 1)
    simp only at h3
    rw [e1, e2, sum_blocks (44 * polysPerUnit t) (3 * (t.attempts / 4)) (by omega) (fun e => if e % 3 = 0 then 14 else if e % 3 = 1 then 7 else 1),
      h3, List.sum_replicate, smul_eq_mul, hB]
    simp; ring

theorem program_prof (F : Facts t) (hc : CoinsProf) : (program t).Prof (fun _ => True) 8 (progProf t) := by
  have hp := program_products F
  unfold program at hp ⊢
  obtain ⟨h1, h2⟩ := hp _ _ rfl
  refine ⟨by rw [h1]; rfl, by rw [h2]; rfl, fun r _ => ?_⟩
  have e : (fun j => progProf t (j + 1)) = coinProf (attemptGroups t) := funext fun j => by simp [progProf]
  rw [e]
  exact hc (attemptGroups t) F.T_le.1 _
theorem prog_prof (F : Facts t) (hc : CoinsProf) :
    ∀ m ≤ 8, (prog t m).Prof (fun _ => True) (8 - m) (fun j => progProf t (j + m)) := by
  intro m hm
  induction m with
  | zero => exact program_prof F hc
  | succ m ih =>
    have ih := ih (by omega)
    rw [show 8 - m = (7 - m) + 1 by omega] at ih
    cases h : prog t m with
    | done b => rw [h] at ih; exact ih.elim
    | fail => rw [h] at ih; exact ih.elim
    | step cl k =>
      rw [h] at ih
      obtain ⟨-, -, hk⟩ := ih
      have e : prog t (m + 1) = k ((List.range cl.length).map fun j => (0, out t (m + 4) j)) := by
        rw [prog.eq_2, h]
      rw [e, show 8 - (m + 1) = 7 - m by omega]
      have := hk ((List.range cl.length).map fun j => (0, out t (m + 4) j)) (by simp)
      convert this using 1
      funext j
      simp only
      congr 1
      omega
theorem claims_prof (F : Facts t) (hc : CoinsProf) {n : ℕ} (hn : n ∈ Icc 4 11) : ∃ k, prog t (n - 4) = .step (claimsAt t n) k ∧
    (claimsAt t n).map (·.mask) = (progProf t (n - 4)).1 ∧ productsOf (claimsAt t n) = (progProf t (n - 4)).2 := by
  rw [Finset.mem_Icc] at hn
  have := prog_prof F hc (n - 4) (by omega)
  rw [show 8 - (n - 4) = (7 - (n - 4)) + 1 by omega] at this
  unfold claimsAt
  cases h : prog t (n - 4) with
  | done b => rw [h] at this; exact this.elim
  | fail => rw [h] at this; exact this.elim
  | step cl k =>
    rw [h] at this
    refine ⟨k, rfl, ?_, ?_⟩
    · simpa using this.1
    · simpa using this.2.1

theorem claims_length (F : Facts t) (hc : CoinsProf) {n : ℕ} (hn : n ∈ Icc 4 11) :
    (claimsAt t n).length = (progProf t (n - 4)).1.length := by
  obtain ⟨-, -, h, -⟩ := claims_prof F hc hn
  rw [← h, List.length_map]
theorem kinds_of (F : Facts t) (hc : CoinsProf) : (∀ n ∈ Icc 4 10, ∀ x ∈ claimsAt t n, x.mask = some false) ∧
    (claimsAt t 11).map (·.mask) = List.replicate (2 * attemptGroups t) none ++ List.replicate (242 * attemptGroups t) (some true) := by
  constructor
  · intro n hn x hx
    have hn' : n ∈ Icc 4 11 := by simp at hn ⊢; omega
    obtain ⟨-, -, h, -⟩ := claims_prof F hc hn'
    have hm : x.mask ∈ (claimsAt t n).map (·.mask) := List.mem_map_of_mem hx
    rw [h] at hm
    simp only [Finset.mem_Icc] at hn
    unfold progProf coinProf at hm
    split_ifs at hm with h1 h2 <;> first | exact List.eq_of_mem_replicate hm | omega
  · obtain ⟨-, -, h, -⟩ := claims_prof F hc (n := 11) (by simp)
    rw [h]; simp [progProf, coinProf]
end MoulinMajority.Adaptive.Packed
