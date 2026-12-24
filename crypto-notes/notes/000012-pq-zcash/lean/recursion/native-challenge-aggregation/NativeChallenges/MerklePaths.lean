import NativeChallenges.ExtractorLoop
import Mathlib.Analysis.Complex.Exponential
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Classical
noncomputable section
namespace ChallengeRewinding

/-- numeric form of the tail term -/
theorem tail_num (L N : ℕ) (h : 4 * L ≤ N) : (3:ℝ) ^ L * (2/3) ^ N ≤ Real.exp (-(N:ℝ) / 8) := by
  have e1 : Real.exp (1/8) ≤ 8/7 - 1/200 := by
    have := Real.exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    simp [sum_range_succ, Nat.factorial]; norm_num
  set t := Real.exp (1/8) with ht
  have t0 : 0 < t := Real.exp_pos _
  have e2 : Real.exp (-(N:ℝ) / 8) = (t ^ N)⁻¹ := by
    rw [ht, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [e2, ← one_div, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
  have u1 : 2/3 * t ≤ 2/3 * (8/7 - 1/200) := by linarith
  calc _ ≤ 3 ^ L * (2/3 * t) ^ (4 * L) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by linarith) h) (by positivity)
    _ = (3 * (2/3 * t) ^ 4) ^ L := by rw [mul_pow 3, pow_mul]
    _ ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have : (2/3 * t) ^ 4 ≤ (2/3 * (8/7 - 1/200)) ^ 4 := pow_le_pow_left₀ (by positivity) u1 4
        norm_num at this ⊢; linarith

/-- the extraction bound with explicit parameter conditions and constants -/
theorem Model.extraction_prob' {Ω S C Root Pos Sym : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
    (m : Model Ω S C Root Pos Sym) (K N : ℕ) (M : ℕ → ℕ)
    (hN : 4 * (K * (m.posns 0).card) ≤ N)
    (hM : ∀ i ∈ Ico 1 m.r, 8 * (m.r - 1) * (K * (m.posns i).card) ≤ M i + 1) :
    m.ext K N (· ≠ .wit) ≤
      4 * (K * ∑ s, m.eps (m.rd s) * Pr m.w (m.vis s))
      + (∑ s, Pr m.w (m.use s)) * Real.exp (-(N:ℝ) / 8)
      + m.ext K N (· = .coll) + 8 * m.late_pair_mass K M := by
  have hmu : ∑ i ∈ Ico 1 m.r, m.mu K M i ≤ 1/8 := by
    rcases Nat.eq_zero_or_pos (m.r - 1) with h | h
    · rw [Ico_eq_empty (by omega)]; simp
    have hr : (0:ℝ) < (m.r - 1 : ℕ) := by exact_mod_cast h
    calc _ ≤ ∑ _i ∈ Ico 1 m.r, 1 / (8 * ((m.r - 1 : ℕ):ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          unfold Model.mu
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
          exact_mod_cast hM i hi
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; field_simp
  refine (m.extraction_prob K N M hmu).trans ?_
  have := mul_le_mul_of_nonneg_left (tail_num _ _ hN)
    (sum_nonneg fun s (_ : s ∈ univ) => Pr_nonneg m.hw (m.use s))
  linarith

/-- The freshness hypothesis holds for independent coins: if "visited" does not depend on
coin j then any event of coin j is independent of it. -/
theorem fresh_of_coins {S : Type*} [Fintype S] [DecidableEq S] {T : S → Type*} [∀ s, Fintype (T s)]
    (κ : ∀ s, T s → ℝ) (j : S) (h1 : ∑ y, κ j y = 1) (vis : (∀ s, T s) → Prop)
    (hv : ∀ t t', (∀ s, s ≠ j → t s = t' s) → vis t → vis t') (B : T j → Prop) :
    Pr (fun t : ∀ s, T s => ∏ s, κ s (t s)) (fun t => vis t ∧ B (t j)) =
      Pr (κ j) B * Pr (fun t : ∀ s, T s => ∏ s, κ s (t s)) vis := by
  let e := (Equiv.piSplitAt j T).symm
  have ej : ∀ p, e p j = p.1 := fun p => by simp [e]
  have en : ∀ y y' z s, s ≠ j → e (y, z) s = e (y', z) s := fun y y' z s h => by simp [e, h]
  rcases isEmpty_or_nonempty (T j) with h | ⟨⟨y0⟩⟩
  · simp at h1
  let g := fun z => if vis (e (y0, z)) then ∏ s ∈ univ.erase j, κ s (e (y0, z) s) else 0
  have key : ∀ (B : T j → Prop), Pr (fun t : ∀ s, T s => ∏ s, κ s (t s)) (fun t => vis t ∧ B (t j)) =
      Pr (κ j) B * ∑ z, g z := by
    intro B
    unfold Pr
    rw [← e.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    have hv' : vis (e (y, z)) ↔ vis (e (y0, z)) := ⟨hv _ _ (en _ _ _), hv _ _ (en _ _ _)⟩
    have hp : ∏ s, κ s (e (y, z) s) = κ j y * ∏ s ∈ univ.erase j, κ s (e (y0, z) s) := by
      rw [← mul_prod_erase univ _ (mem_univ j), ej]
      congr 1
      exact prod_congr rfl fun s hs => by rw [en y y0 z s (ne_of_mem_erase hs)]
    simp only [g, hv', hp, ej]
    by_cases a : vis (e (y0, z)) <;> by_cases b : B y <;> simp [a, b]
  have := key fun _ => True
  simp only [and_true] at this
  rw [key B, show Pr _ vis = _ from this]
  simp [Pr, h1]

/-! Merkle paths. A position is the list of direction bits from the leaf up;
the tweak of a node is the list of bits above it. -/
section Merkle
variable {D : Type*} (H : List Bool → D × D → D)
def inp (b : Bool) (v s : D) : D × D := if b then (s, v) else (v, s)
def climb : List Bool → D → List D → D
  | b :: p, v, s :: ss => climb p (H p (inp b v s)) ss
  | _, v, _ => v
/-- the hash calls (tweak, input) made along a path -/
def calls : List Bool → D → List D → List (List Bool × (D × D))
  | b :: p, v, s :: ss => (p, inp b v s) :: calls p (H p (inp b v s)) ss
  | _, _, _ => []

theorem path_collision : ∀ (p : List Bool) (v v' : D) (ss ss' : List D),
    ss.length = p.length → ss'.length = p.length → v ≠ v' → climb H p v ss = climb H p v' ss' →
    ∃ t x x', (t, x) ∈ calls H p v ss ∧ (t, x') ∈ calls H p v' ss' ∧ x ≠ x' ∧ H t x = H t x'
  | [], v, v', ss, ss', _, _, hne, h => by simp [climb] at h; exact absurd h hne
  | b :: p, v, v', s :: ss, s' :: ss', h1, h2, hne, h => by
    by_cases e : H p (inp b v s) = H p (inp b v' s')
    · refine ⟨p, _, _, by simp [calls], by simp [calls], ?_, e⟩
      cases b <;> simp [inp, hne]
    · obtain ⟨t, x, x', a, a', r⟩ := path_collision p _ _ ss ss' (by simpa using h1) (by simpa using h2) e
        (by simpa [climb] using h)
      exact ⟨t, x, x', by simp [calls, a], by simp [calls, a'], r⟩
  | _ :: _, _, _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _, _, _ :: _, [], _, h2, _, _ => by simp at h2

end Merkle

/-- Coll names a collision. Suppose that every useful run at s opens one digest d to its tuple of roots, and opens each
of its positions by a salted leaf and a path to its last root. Then a table with Coll holds more than K inputs of the
digest hash with the value d, or two of its runs hold a collision, at a leaf or among the hash calls of their paths. -/
theorem Model.coll_collision {Ω S C D Pos Sym Salt Dg : Type} [Fintype Ω] [Fintype C] [Fintype S] [Inhabited Sym]
    (m : Model Ω S C D Pos Sym) (K : ℕ) (s : S) (A : Finset Ω) (dig : List D → Dg) (d : Dg)
    (H : List Bool → D × D → D) (leaf : Pos → Sym × Salt → D) (bits : Pos → List Bool)
    (salt : Ω → Pos → Salt) (sib : Ω → Pos → List D)
    (hd : ∀ ω, m.U s ω → dig (m.tup s ω) = d)
    (hp : ∀ ω, m.U s ω → ∀ p ∈ m.op s ω, (sib ω p).length = (bits p).length ∧
      climb H (bits p) (leaf p (m.sy s ω p, salt ω p)) (sib ω p) = m.rt (m.anc s 0) ω (m.rd s))
    (h : m.Coll K s A) :
    (∃ T ⊆ A.image (m.tup s), K < T.card ∧ ∀ τ ∈ T, dig τ = d) ∨
    ∃ a ∈ A, ∃ b ∈ A, ∃ p ∈ m.op s a,
      ((m.sy s a p, salt a p) ≠ (m.sy s b p, salt b p) ∧
        leaf p (m.sy s a p, salt a p) = leaf p (m.sy s b p, salt b p)) ∨
      ∃ t x x', (t, x) ∈ calls H (bits p) (leaf p (m.sy s a p, salt a p)) (sib a p) ∧
        (t, x') ∈ calls H (bits p) (leaf p (m.sy s b p, salt b p)) (sib b p) ∧ x ≠ x' ∧ H t x = H t x' := by
  rcases h with h | ⟨a, ha, b, hb, ua, ub, e, p, pa, pb, ne⟩
  · refine Or.inl ⟨_, image_subset_image (filter_subset _ _), h, fun τ hτ => ?_⟩
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hτ
    exact hd ω (mem_filter.1 hω).2
  · refine Or.inr ⟨a, ha, b, hb, p, pa, ?_⟩
    by_cases q : leaf p (m.sy s a p, salt a p) = leaf p (m.sy s b p, salt b p)
    · exact Or.inl ⟨fun h => ne (congrArg Prod.fst h), q⟩
    · refine Or.inr (path_collision H _ _ _ _ _ (hp a ua p pa).1 (hp b ub p pb).1 q ?_)
      rw [(hp a ua p pa).2, (hp b ub p pb).2]
      simp only [Model.tup, List.range_succ, List.map_append, List.map_cons, List.map_nil] at e
      simpa using (List.append_inj' e rfl).2

#print axioms Model.extraction_prob'
#print axioms fresh_of_coins
#print axioms path_collision
#print axioms Model.coll_collision
end ChallengeRewinding
