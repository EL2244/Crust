import Pingo.Robust.Proof.Design.Filled
import Pingo.Robust.Witness.Design.Shells
import Pingo.Squares.Witness.Entries

/-! # Honest entries for the new equations, and the score zero -/
noncomputable section
namespace Pingo.Robust.Witness.Entries
open Finset Coin Scores Robust.Proof.Design
open Pingo.Relation hiding left Holds allowed Sound
open Pingo.Relation.Witness (c dir matrix pub mirror dir_sq)
open Squares (Secrets)
open Shells (kappa row_sizes)

/-- A score that lies within the slack at a radius between both ends of the shell of the rank is allowed. -/
theorem mem_allowed' {r : Row} {c M σ} {x : Early} (h : Tuned r) (p : x.Proper r c) {n ϱ : ℤ} (lo : lows (x.top σ) ≤ ϱ) (hi : ϱ ≤ ends (x.top σ))
    (hη : |2 ^ 63 * n + r.half + ϱ * x.product r c M| ≤ slack r) : n ∈ allowed r c M σ (some x) := by
  obtain ⟨s, o, e, H, -, rfl⟩ := (mem_allowed h n).2 ⟨p, ϱ, (Int.natCast_nonneg _).trans lo, hi, hη⟩
  obtain rfl := Option.some.inj e
  obtain ⟨_, F⟩ := integers_holds r _ s H
  have r0 : 0 ≤ rank (s.leaf .u) σ := Int.emod_nonneg _ (by norm_num)
  have r1 : rank (s.leaf .u) σ < ranks := Int.emod_lt_of_pos _ (by norm_num)
  let L : Fin 16 := ⟨s.early.top σ, Scores.Proof.shell_lt _⟩
  have g3 := (served.1 _ r0 r1).2.2.1
  have g4 := ((served.2 L L.2).2 ϱ lo hi).1
  generalize Squares.four _ = a at g3
  generalize Squares.scan _ _ _ = b at g4
  obtain ⟨y, y', z, e9, hz⟩ := two_and_rest (Int.natCast_nonneg _) h.sizes.2.2 ((abs_le_sqrt (by rw [rest]; positivity)).1 hη)
  let s' : Shared ℤ := { s with later := fun
    | .shell l => if l.succ = L then 1 else 0
    | .radius => ϱ
    | .gap => 2 ^ 63 * s.score ⟨c, M, σ, o⟩ + r.half + ϱ * s.early.product r c M
    | .root3 j => a j
    | .root4 j => b j
    | .y1 => y
    | .y2 => y'
    | .z => z
    | u => s.later u }
  have names : Names s' L := fun l => by
    have first : ∀ L : Fin 16, (1 - ∑ l : Fin 15, if l.succ = L then 1 else 0 : ℤ) = if 0 = L then 1 else 0 := by decide +kernel
    exact Fin.cases (first L) (fun _ => rfl) l
  have h7 : s.later .product = s.early.product r c M := (H .r7).trans (by simp only [right, F.key.1, Int.cast_id]; rfl)
  refine ⟨s', o, rfl, fun ρ => ?_, hz, rfl⟩
  have base := H ρ
  cases ρ
  case r3 =>
    rw [left, names.lastRank, firstRank_eq names, show s'.rank ⟨c, M, σ, o⟩ = _ from F.rank.1]; exact g3.symm
  case r4 => rw [left, names.lastRadius, firstRadius_eq names]; exact g4.symm
  case r8 => exact congrArg (fun ψ => 2 ^ 63 * s.score ⟨c, M, σ, o⟩ + r.half + ϱ * ψ) h7.symm
  case r9 => exact e9
  case r2 l => simp only [left, Relation.left, right, names l]; split_ifs <;> rfl
  all_goals exact base

/-- Early values with `κ = 0` and the direction zero. -/
def idle (u : ℤ) : Early := ⟨0, fun | .dir _ => 0 | .u => u⟩

/-- **The score zero is allowed.** On each of the three rows, 17 of 25 among them, early values with `κ = 0` and the direction zero prove the score 0 by the new
equations, at each challenge, matrix and shift. -/
theorem zero_allowed : ∀ r ∈ rows, ∀ c M σ u, 0 ∈ allowed r c M σ (some (idle u)) := fun r hr c M σ u => by
  have z : ∀ k, spin c (Relation.whole (0 : Fin 128 → ℤ)) k = 0 := fun k => by simp [spin, Relation.whole]
  refine mem_allowed' (allTuned r (row_sizes r hr).1) ⟨by simp [idle, Early.a], by simp [idle, z]⟩ le_rfl
    (by exact_mod_cast (lows_mem ⟨_, Scores.Proof.shell_lt _⟩).2.1.le) ?_
  simpa [Early.product, idle, Early.a] using (show ∀ r ∈ rows, |(r.half : ℤ)| ≤ slack r by decide +kernel) r hr

/-- Secrets with the integer `u`, the radius `ϱ` at twelve bits and the score `n`. -/
def secrets (u ϱ n : ℤ) : Secrets := ⟨kappa, dir, u, ϱ * 2 ^ 100, n, 1⟩

theorem scene {r : Row} (hr : r ∈ rows) {u ϱ : ℤ} (hu : 0 ≤ u ∧ u < 2 ^ 32) {l : ℕ} (hl : shell (rank u 3100000000) = l)
    (h : Squares.least l ≤ ϱ ∧ ϱ ≤ ends l) : ∃ o n, (secrets u ϱ n).Honest r (pub o) ∧ (secrets u ϱ n).Passes r (pub o) ∧
      (secrets u ϱ n).shell (pub o) = l ∧ (secrets u ϱ n).radius = ϱ := by
  have rad (n) : (secrets u ϱ n).radius = ϱ := by simp only [Secrets.radius, secrets]; omega
  have sl (n) : (secrets u ϱ n).slack = 94400 := by rw [Secrets.slack, show ∑ t, (secrets u ϱ n).a t ^ 2 = _ from dir_sq]; norm_num
  have θ := (allTuned r (row_sizes r hr).1).le_theta
  obtain ⟨ψ, e⟩ : ∃ ψ, ∀ o n, (secrets u ϱ n).product r (pub o) = ψ := ⟨(secrets u ϱ 0).product r (pub 0), fun _ _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |2 ^ 63 * n + r.half + ϱ * ψ| ≤ (r.theta : ℤ) := ⟨-((r.half + ϱ * ψ) / 2 ^ 63), by rw [abs_le]; omega⟩
  have sh (o) : (secrets u ϱ n).shell (pub o) = l := hl
  have room (o) : ∑ k, (secrets u ϱ n).kc (pub o) k ^ 2 = 64338653560 := Shells.kc_sums.1
  refine ⟨shown n (secrets u ϱ n).mask, n,
    ⟨(room _).trans_le ((show ∀ r ∈ rows, 64338653560 ≤ (r.Bt : ℤ) ^ 2 by decide +kernel) r hr), hu, by norm_num [pub], ?_, rfl⟩,
    ⟨by rw [sl]; norm_num, by rw [sl]; norm_num, ?_⟩, sh _, rad _⟩
  · rw [rad, sh]; exact h
  · rw [Secrets.gap, e, rad]; exact hn

/-- **The premises of `Filled` hold together** on each of the three rows, at a challenge of 49 signs and in shell 0. -/
theorem filled_met : ∀ r ∈ rows, ∃ (P : Relation.Public) (x : Secrets) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257), x.Honest r P ∧ x.Passes r P ∧
    lows (x.shell P) ≤ x.radius ∧ Tuned r ∧ Near Squares.close P.matrix O ∧ (∀ t, |x.a t| ≤ 2 ^ 13) ∧ Squares.Known x.sums x.sums ∧
    ∑ k, P.c k ^ 2 = 49 ∧ x.shell P = 0 := fun r hr => by
  obtain ⟨o, n, a, b, d, e⟩ := scene hr (u := 200000000) (ϱ := 60000) (l := 0) (by norm_num) (by decide +kernel) (by decide +kernel)
  exact ⟨_, _, mirror, a, b, by rw [d, e]; decide, allTuned r (row_sizes r hr).1, Squares.Witness.close_mirror,
    (by decide +kernel : ∀ t, |dir t| ≤ 2 ^ 13), fun _ => .inl rfl, Relation.Witness.challenge.2.1, d⟩

/-- **Control: the lower end of shell 0 is needed.** On each row, secrets that are honest for the relation of proofs/pingo.md and pass the test of step 8 there, with the radius one under
37,657, meet the equations of that file and miss the new ones. -/
theorem floor_needed : ∀ r ∈ rows, ∃ (P : Relation.Public) (x : Secrets), x.Honest r P ∧ x.Passes r P ∧ x.shell P = 0 ∧ x.radius = 37656 ∧
    Relation.Holds r P (x.filled r P) ∧ ¬ Holds r P (filled x r P) := fun r hr => by
  obtain ⟨o, n, a, b, d, e⟩ := scene hr (u := 200000000) (ϱ := 37656) (l := 0) (by norm_num) (by decide +kernel) (by decide +kernel)
  refine ⟨_, _, a, b, d, e, (Squares.meets r _ _ (allTuned r (row_sizes r hr).1).deviation a b).1, fun H => ?_⟩
  rw [filled_eq] at H
  obtain ⟨l, -, -, lo, -⟩ := named H
  replace lo : (lows l : ℤ) ≤ (secrets 200000000 37656 n).radius := lo
  have := lows_mem l
  omega

end Pingo.Robust.Witness.Entries
