import NistP.Inversion.Count
import NistP.Inversion.SweepSound

/-!
# The backward search for the standard inputs
-/
namespace NistP.Inversion
open Sweep

theorem Input.abs_bound {b : Nat} {f g : Int} (hi : Input b f g) : |f| ≤ 2 ^ (b + 1) ∧ |g| ≤ 2 ^ (b + 1) := by
  have := hi.f_nonneg; have := hi.f_le; have := hi.g_nonneg; have := hi.g_le
  rw [abs_le, abs_le, pow_succ]; omega

namespace Cert
variable {C : Cert} (hC : C.Valid) {r : Rule} (hr : C.Describes r)
  (hs : C.checkStart 0 65537 65536 65536 = true) {b : Nat} {f g : Int} (hi : Input b f g)

include hs hi in
/-- A standard input lies in `2^b` times the first set. -/
theorem input_mem : (C.polyAt (C.phase 0) (start f g).y).Mem
    (((1 : ℕ) : ℝ) / (2 ^ b : ℕ) * (start f g).f) (((1 : ℕ) : ℝ) / (2 ^ b : ℕ) * (start f g).g) := by
  have hf : (f : ℝ) ≤ 2 ^ b := by exact_mod_cast hi.f_le
  refine start_mem hs (by decide) (by positivity) hi.f_nonneg ?_ (by have := hi.g_nonneg; omega) hi.g_le
  refine mul_le_of_le_one_right (by positivity) ?_
  push_cast
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hf

include hC hr hs hi

/-- The search through `d` levels keeps the states of a run from a standard input. -/
theorem input_keeps (hA : 0 < C.A) {base : Int → Code} {n d : Nat} (h : d ≤ n)
    (hb : Keeps (b + 1) base (run r (start f g) (n - d))) :
    Keeps (b + 1) (codes (b + 1) base (C.levels (2 ^ b) 1 n d)) (run r (start f g) n) :=
  keeps_levels hC hr hi.odd hA (by positivity) Nat.one_pos (input_mem hs hi) hi.abs_bound.1 hi.abs_bound.2 h hb

/-- `ends_sound` for the standard inputs. -/
theorem input_ends {n k q : Nat} (hx : C.endsSmall (2 ^ b) 1 n k = true) {c : Int → Code}
    (hc : Keeps (b + 1) c (run r (start f g) n)) (hy : allDie (b + 1) c (C.ends k q) = true) :
    |(run r (start f g) n).f| < q ∨ (run r (start f g) n).g = 0 :=
  ends_sound hC hr hi.odd (by positivity) Nat.one_pos (input_mem hs hi) hi.abs_bound.1 hi.abs_bound.2 hx hc hy

/-- STATUS: for a valid certificate of the rule whose first set holds the standard starts: if the backward search of
depth `d ≤ n` succeeds, then for inputs of `b` bits `|f| < q` or `g = 0` after `n` steps. -/
theorem input_sweeps {n k q d : Nat} (h : d ≤ n) (hx : C.sweeps b n k q d = true) :
    |(run r (start f g) n).f| < q ∨ (run r (start f g) n).g = 0 := by
  simp only [sweeps, Bool.and_eq_true] at hx
  have hA : 0 < C.A := by have := hx.1; simp only [endsSmall, Bool.and_eq_true, decide_eq_true_eq] at this; tauto
  exact input_ends hC hr hs hi hx.1 (input_keeps hC hr hs hi hA h (keeps_never _ _)) hx.2

/-- STATUS: the same for a search of depth `e + d ≤ n` that is split at depth `e` by `|g| mod N` into `N` parts, each
checked by itself, with `endsSmall` checked once. -/
theorem input_sweepsParts {n k q e d N : Nat} (h : e + d ≤ n) (hN : 0 < N) (hx : C.endsSmall (2 ^ b) 1 n k = true)
    (hy : ∀ i < N, C.sweepsPart b n k q e d N i = true) :
    |(run r (start f g) n).f| < q ∨ (run r (start f g) n).g = 0 := by
  have hA : 0 < C.A := by have := hx; simp only [endsSmall, Bool.and_eq_true, decide_eq_true_eq] at this; tauto
  exact input_ends hC hr hs hi hx (input_keeps hC hr hs hi hA (by omega)
    (keeps_part (input_keeps hC hr hs hi hA (by omega) (keeps_never _ _)))) (hy _ (Nat.mod_lt _ hN))

end Cert

theorem g_zero_of_or {r : Rule} {s : State} (hf : s.f % 2 = 1) {n : Nat}
    (h : |(run r s n).f| < (1 : ℕ) ∨ (run r s n).g = 0) : (run r s n).g = 0 :=
  g_zero_of_lt_one hf (h.imp_right fun h => by simp [h])

end NistP.Inversion
