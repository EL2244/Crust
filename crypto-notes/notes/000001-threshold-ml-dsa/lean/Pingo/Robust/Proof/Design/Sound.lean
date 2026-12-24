import Pingo.Robust.Statement.Shells
import Pingo.Relation.Proof.Joins

/-! # The equations with both ends of a shell: what they say over the integers -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open Finset Coin Scores
open Pingo.Relation hiding left Holds allowed Sound

theorem firstRank_eq {s : Shared ℤ} {l : Fin 16} (h : Names s l) : firstRank s = start (l + 1) := by simp [firstRank, h _]
theorem firstRadius_eq {s : Shared ℤ} {l : Fin 16} (h : Names s l) : firstRadius s = lows l := by simp [firstRadius, h _]
theorem starts : ∀ l : Fin 16, start (l + 1) < start l ∧ start l ≤ 2 ^ 32 ∧ start l - start (l + 1) ≤ 2 ^ 30 := by decide +kernel
theorem lows_mem : ∀ l : Fin 16, 37657 ≤ lows l ∧ lows l < ends l ∧ ends l ≤ 98377 := by decide +kernel

theorem both_ends {a x b : ℤ} (h : a ≤ b) (p : 0 ≤ (x - a) * (b - x)) : a ≤ x ∧ x ≤ b := by
  have := between (x := x - a) (y := b - a) (by omega) (by rwa [sub_sub_sub_cancel_right])
  omega

/-- The same values with other roots for (R3) and (R4). -/
def reroot (s : Shared ℤ) (g : Fin 4 → ℤ) (g' : Fin 3 → ℤ) : Shared ℤ :=
  { s with later := fun | .root3 j => g j | .root4 j => g' j | e => s.later e }

variable {r : Row} {P : Relation.Public} {s : Shared ℤ}

/-- The equations name one shell, and put rank and radius between its ends. -/
theorem named (H : Holds r P s) : ∃ l : Fin 16, Names s l ∧ (start (l + 1) ≤ s.rank P ∧ s.rank P ≤ start l - 1) ∧
    lows l ≤ s.later .radius ∧ s.later .radius ≤ ends l := by
  obtain ⟨l, hl⟩ := one_hot (fun l => bit_of_sq (H (.r2 l))) (sum_e s)
  have hl : Names s l := hl
  have h3 := nonneg_of_squares (H .r3)
  have h4 := nonneg_of_squares (H .r4)
  rw [hl.lastRank, firstRank_eq hl] at h3
  rw [hl.lastRadius, firstRadius_eq hl] at h4
  have := starts l; have := lows_mem l
  exact ⟨l, hl, both_ends (by omega) h3, both_ends (by omega) h4⟩

/-- With other roots, values that meet the new equations meet those of proofs/pingo.md. -/
theorem rerooted (H : Holds r P s) : ∃ g g', Relation.Holds r P (reroot s g g') := by
  obtain ⟨l, hl, ⟨a, b⟩, c, d⟩ := named H
  have := lows_mem l
  obtain ⟨g, e⟩ := four (x := 4 * (s.rank P * (start l - 1 - s.rank P)) + 1)
    (by have := mul_nonneg (show 0 ≤ s.rank P by omega) (sub_nonneg.2 b); omega)
  obtain ⟨g', e'⟩ := three (x := s.later .radius * (ends l - s.later .radius)) (mul_nonneg (by omega) (by omega))
    (by have : (ends l : ℤ) ≤ 98377 := by omega
        nlinarith [sq_nonneg (ends l - 2 * s.later .radius)])
  refine ⟨g, g', fun ρ => ?_⟩
  have h := H ρ
  cases ρ
  case r3 => exact (congrArg (fun x => 4 * (s.rank P * (x - s.rank P)) + 1) hl.lastRank).trans e
  case r4 => exact (congrArg (fun x => 4 * (s.later .radius * (x - s.later .radius)) + 1) hl.lastRadius).trans e'
  all_goals exact h

/-- A score that the new equations allow is allowed by those of proofs/pingo.md. -/
theorem allowed_subset' (r : Row) (c M σ x) : allowed r c M σ x ⊆ Relation.allowed r c M σ x := by
  rintro n ⟨s, o, e, H, hz, rfl⟩
  obtain ⟨g, g', H'⟩ := rerooted H
  exact ⟨reroot s g g', o, e, H', hz, rfl⟩
theorem allowed_subset {c M σ x} (_ : Tuned r) : allowed r c M σ x ⊆ Relation.allowed r c M σ x := allowed_subset' r c M σ x

theorem shell_eq {x : ℤ} {l : Fin 16} (a : start (l + 1) ≤ x) (b : x ≤ start l - 1) : l.val = shell x := by
  have := starts l
  have h := Scores.Proof.le_shell (r := x) (by omega) (by simp only [ranks]; omega)
  have := (h l).2 (by omega)
  have := mt (h (l + 1)).1 (by omega)
  omega

theorem sides_small' (h : Tuned r) (hP : P.Ranged) (w : s.Within (2 ^ 63) (2 ^ 16)) (ρ : Rule) :
    |left r P s ρ| + |right r P s ρ| ≤ 2 ^ 254 := by
  have base := sides_small h hP w ρ
  have t (e : Later) (he : e.centre = 0) : |s.later e| ≤ 2 ^ 63 * 2 ^ e.size := by simpa only [he, sub_zero] using w.later e
  have e (l) : |s.e l| ≤ 2 ^ 67 := by
    have sh (l) : |s.later (.shell l)| ≤ 2 ^ 63 * 2 ^ 0 := t _ rfl
    refine Fin.cases ?_ (fun l => (sh l).trans (by norm_num)) l
    exact (b_sub (b_num 1) (b_sum sh)).trans (by norm_num)
  cases ρ
  case r3 =>
    have u : |s.leaf .u| ≤ 2 * (2 ^ 63 * 2 ^ 31) := b_centre (c := 2 ^ 31) (w.leaf .u)
    have σ : |P.shift| ≤ 2 ^ 32 := abs_le.2 ⟨by have := hP.shift; omega, hP.shift.2.le⟩
    have rank : |s.rank P| ≤ 2 ^ 97 := (b_sub (b_add u σ) (b_mul (b_num (2 ^ 32)) (t .wrap rfl))).trans (by norm_num [Later.size])
    have st : ∀ l : Fin 16, |(start l : ℤ) - 1| ≤ 2 ^ 32 ∧ |(start (l + 1) : ℤ)| ≤ 2 ^ 32 := by decide +kernel
    have last : |s.lastRank| ≤ 2 ^ 104 := (b_sum fun l => b_mul (e l) (st l).1).trans (by norm_num)
    have first : |firstRank s| ≤ 2 ^ 104 := (b_sum fun l => b_mul (e l) (st l).2).trans (by norm_num)
    have root (j) : |s.later (.root3 j)| ≤ 2 ^ 63 * 2 ^ 31 := (t _ rfl).trans (by
      simp only [Later.size]; split_ifs <;> norm_num)
    exact (add_le_add (b_add (b_mul (b_num 4) (b_mul (b_sub rank first) (b_sub last rank))) (b_num 1))
      (b_sum fun j => b_sq (root j))).trans (by norm_num)
  case r4 =>
    have radius : |s.later .radius| ≤ 2 * (2 ^ 63 * 2 ^ 15) := b_centre (c := 2 ^ 16) (w.later .radius)
    have en : ∀ l : Fin 16, |(ends l : ℤ)| ≤ 2 ^ 17 ∧ |(lows l : ℤ)| ≤ 2 ^ 17 := by decide +kernel
    have last : |s.lastRadius| ≤ 2 ^ 88 := (b_sum fun l => b_mul (e l) (en l).1).trans (by norm_num)
    have first : |firstRadius s| ≤ 2 ^ 88 := (b_sum fun l => b_mul (e l) (en l).2).trans (by norm_num)
    exact (add_le_add (b_add (b_mul (b_num 4) (b_mul (b_sub radius first) (b_sub last radius))) (b_num 1))
      (b_sum fun j => b_sq (x := 2 ^ 63 * 2 ^ 15) (t (.root4 j) rfl))).trans (by norm_num)
  all_goals exact base

theorem map_left' {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (r : Row) (P : Relation.Public) (s : Shared R) (ρ : Rule) :
    left r P (s.map φ) ρ = φ (left r P s ρ) := by
  have base := map_left φ r P s ρ
  cases ρ
  case r3 => simp only [left, firstRank, map_rank, map_lastRank, map_e, map_add, map_mul, map_sub, map_sum, map_ofNat, map_one, map_natCast]
  case r4 => simp only [left, firstRadius, map_later, map_lastRadius, map_e, map_add, map_mul, map_sub, map_sum, map_ofNat, map_one,
    map_natCast]
  all_goals exact base

/-- An equation holds modulo the prime exactly if the prime divides its residue. -/
theorem mod_iff (r : Row) (P : Relation.Public) (s : Shared ℤ) : Holds r P (s.map (Int.cast : ℤ → ZMod prime)) ↔
    ∀ ρ, ((prime : ℕ) : ℤ) ∣ left r P s ρ - right r P s ρ := by
  refine forall_congr' fun ρ => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have a := map_left' (Int.castRingHom (ZMod prime)) r P s ρ
  have b := map_right (Int.castRingHom (ZMod prime)) r P s ρ
  rw [Int.coe_castRingHom] at a b
  rw [a, b]

theorem no_wrap (h : Tuned r) (hP : P.Ranged) (w : s.Within (2 ^ 63) (2 ^ 16))
    (H : Holds r P (s.map (Int.cast : ℤ → ZMod prime))) : Holds r P s := fun ρ =>
  have small : |left r P s ρ| + |right r P s ρ| < prime := (sides_small' h hP w ρ).trans_lt (by decide +kernel)
  sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((mod_iff r P s).1 H ρ) ((abs_sub _ _).trans_lt small))

theorem sound : Sound := by
  refine ⟨fun r P i b p v h hP hp hv hm => ?_, fun r c M σ x h => allowed_subset h⟩
  obtain ⟨w, hs⟩ := bounded_holds r i b p v (by have := h.extra.1; omega) hp hv
  obtain ⟨sp, sets, -⟩ := figures_holds.1 r h
  set s := values i p v
  have w' : s.Within (2 ^ 63) (2 ^ 16) :=
    ⟨fun t => (w.kappa t).trans (by gcongr), fun e => (w.leaf e).trans (by gcongr),
      fun e => (w.later e).trans (by gcongr), fun l => ⟨(w.sums l).1, (w.sums l).2.trans (by exact_mod_cast sets)⟩⟩
  have H := no_wrap h hP w' hm
  have hz : |s.later .z| ≤ rest := by simpa [Later.centre, Later.size, rest] using (w'.later .z).trans (by norm_num [Later.size])
  obtain ⟨g, g', H'⟩ := rerooted H
  obtain ⟨_, F⟩ := integers_holds r P _ H'
  obtain ⟨l, hl, ⟨a, b⟩, c⟩ := named H
  have rk : s.rank P = rank (s.leaf .u) P.shift := F.rank.1
  refine ⟨H, ?_, ⟨s, P.sent, rfl, H, hz, rfl⟩, l, hl, rk ▸ shell_eq a b, c⟩
  refine Eq.trans F.score ?_
  rw [mask]
  simp only [reroot, hs, maskBit]
  norm_cast

end Pingo.Robust.Proof.Design
