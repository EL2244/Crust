-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgJoin`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSem
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSolvePlace
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V v : Dealt} {r : Broadcast G}

theorem roots_le : roots t ≤ start t 11 := Solve.start_four (t := t) ▸ Solve.start_mono (by decide)
theorem top_plain : top t false = rest t false + start t 11 := by rw [top, if_neg (by decide), Solve.count_false]; omega
variable (hz : Sized t)
include hz
theorem free_lt (h3 : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) {b : Bool} {n : ℕ} (h : Free t r b n) : n < 2 ^ 22 := by
  have hk := Solve.k_pos hz
  cases b
  · have c1 := hz.counts.1
    have : n / t.slots < (count t false).1 := by
      rcases h with ⟨p, hp, e⟩ | ⟨-, h, -⟩
      · have := Solve.mixAt_lt hz hp; rw [e, Solve.count_false]; omega
      · rw [top_plain] at h; rw [Solve.count_false]; omega
    have := (Nat.div_lt_iff_lt_mul hk).1 this
    rw [mul_comm] at this; omega
  · have c2 := hz.counts.2.1
    have c3 := Solve.count_true (t := t)
    rcases h with ⟨p, hp, s, hs, rfl⟩ | ⟨j, hj, s, hs, rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · have := Solve.tieAt_lt hz (x := tiedOf t r 6 p) (by have := Solve.cx_lt hz h3 hp; omega) hs; omega
    · have := Solve.tieAt_lt hz (x := 11 * polysPerUnit t * t.candidates + j) (by omega) hs; omega
    · rw [top, if_pos rfl] at h; omega
    · omega
theorem free_a {e s : ℕ} (he : e < roots t) (hs : s < t.slots) : Free t r false (t.slots * (rest t false + e) + s) ↔ ¬ Spare t e s := by
  have := roots_le (t := t)
  simp only [Free, Bool.false_eq_true, if_false, Solve.radix_div hs, Solve.radix_mod hs, top_plain, Nat.add_sub_cancel_left]
  refine ⟨fun h sp => ?_, fun h => .inr ⟨by omega, by omega, fun x => h x.2⟩⟩
  rcases h with ⟨p, hp, e'⟩ | ⟨-, -, h⟩
  · have := Solve.mixAt_lt hz hp; omega
  · exact h ⟨by omega, sp⟩
theorem not_free_given {n : ℕ} (hn : t.slots * (count t false).1 ≤ n) : ¬ Free t r false n := by
  have : (count t false).1 ≤ n / t.slots := (Nat.le_div_iff_mul_le (Solve.k_pos hz)).2 (by rwa [mul_comm])
  rw [Solve.count_false] at this
  rintro (⟨p, hp, e⟩ | ⟨-, h, -⟩)
  · have := Solve.mixAt_lt hz hp; omega
  · rw [top_plain] at h; omega
omit hz in
theorem free_m {j : ℕ} (hj : j < 2816) : Free t r true (rest t true + j) :=
  .inr (.inr (.inl ⟨by omega, by rw [top, if_pos rfl]; omega⟩))
omit hz in
theorem free_guard {j : ℕ} (hj : j < t.macCount.1) : Free t r true (mid t + j) :=
  .inr (.inr (.inr ⟨by omega, by have := (Solve.mid_facts (t := t)).2; omega⟩))
omit hz in
theorem given_ge (g s : ℕ) : t.slots * (count t false).1 ≤ t.slots * (place t false 3 + g) + s :=
  (Nat.mul_le_mul_left _ ((Solve.count_le_place le_rfl).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)

structure Keeps (t : Task G) (V v : Dealt) : Prop where
  given : ∀ n, t.slots * (count t false).1 ≤ n → v false n = V false n
  spare : ∀ e < roots t, ∀ s < t.slots, Spare t e s → aAt t v e s = aAt t V e s
variable {hz} (hv : Keeps t V v)
include hv
omit hz in
theorem Keeps.beta (e s : ℕ) : betaAt t v e s = betaAt t V e s := hv.given _ (given_ge _ _)
omit hz in
theorem Keeps.delta (e s : ℕ) : deltaAt t v e s = deltaAt t V e s := hv.given _ (given_ge _ _)
theorem Keeps.rooted (h : Ok t) (hR : Rooted t V) : Rooted t v ↔ ∀ n < 62716 * t.attempts,
    (aAt t v (aOf t n) (sOf t n) - betaAt t V (aOf t n) (sOf t n)) * (aAt t v (aOf t n) (sOf t n) + betaAt t V (aOf t n) (sOf t n)) = 0 := by
  obtain ⟨p1, -, p3⟩ := placed G t h hz
  refine ⟨fun x n hn => ?_, fun x e he s hs => ⟨?_, ?_⟩⟩
  · rw [← hv.beta]; exact (x _ (p1 n hn).1 _ (p1 n hn).2.1).1
  · rw [hv.beta]
    by_cases sp : Spare t e s
    · rw [hv.spare e he s hs sp]; exact (hR e he s hs).1
    · obtain ⟨n, hn, rfl, rfl⟩ := p3 e he s hs sp
      exact x n hn
  · rw [hv.beta, hv.delta]; exact (hR e he s hs).2
theorem Keeps.goods (hG : Goods t γ V) : Goods t γ v ↔
    ∀ j < 2 * t.attempts, goodOf (ysOf t γ) j = if gateVal t.attempts (signsOf t v) j < Moulin.P then 1 else 0 := by
  have hk := Solve.k_pos hz
  refine ⟨fun x j hj => ?_, fun x s hs j hj => ?_⟩
  · obtain ⟨l1, l2⟩ := group_lt hz (show j / 2 < t.attempts by omega)
    have := gate_signs (t := t) (V := v) (j / 2) (j := 2 * (j / 2 / t.slots) + j % 2) (by omega)
    rw [show 2 * (j / 2) + (2 * (j / 2 / t.slots) + j % 2) % 2 = j by omega] at this
    rw [goodOf_ys hj, x _ l1 _ (by omega), this]
  · have d1 := Solve.radix_div (X := j / 2) hs
    have d2 := Solve.radix_mod (X := j / 2) hs
    by_cases live : t.slots * (j / 2) + s < t.attempts
    · have := x (2 * (t.slots * (j / 2) + s) + j % 2) (by omega)
      rw [goodOf_ys (by omega), gate_signs _ d1.symm, show (2 * (t.slots * (j / 2) + s) + j % 2) / 2 = t.slots * (j / 2) + s by omega, d1, d2,
        show 2 * (j / 2) + (2 * (t.slots * (j / 2) + s) + j % 2) % 2 = j by omega] at this
      exact this
    · have same : Prog.gateB (bitsAt t v s) j = Prog.gateB (bitsAt t V s) j := by
        unfold Prog.gateB Prog.numB
        refine sum_congr rfl fun l hl => ?_
        have hl' := mem_range.1 hl
        rw [bitsAt, bitsAt, signAt, signAt, hv.delta, hv.spare _ (by rw [roots]; omega) s hs]
        rw [Spare, if_neg (by omega), show (22 * polysPerVector t + 764 * (j / 2) + (676 + 44 * (j % 2) + l) - 22 * polysPerVector t) / 764 = j / 2 by omega]
        omega
      rw [same]; exact hG s hs j hj
end MoulinHelped.Adaptive.Packed.Prog
