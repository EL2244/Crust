import Refine.NunatakCores.Statement.Layout
import Refine.NunatakCores.Proof.Profile.Facts
/-! # The exponent of 2 in a width

The lowest set bit of a width is sought among 64 places. Pieces of masks are made only in the exact form, on the widths W and W'. -/
namespace Refine.NunatakCores.Counters
open Rust nunatak_cores

/-- **Exponents.** On each row of the exact form, the search finds the exponent of 2 in W and in W'. -/
theorem twos_exact {p : profile.Profile} (h : Row p) (e : p.form = .Exact) :
    ∀ w ∈ [width p 0, width p 2], 2 ^ twos w ∣ w ∧ ¬ 2 ^ (twos w + 1) ∣ w := by
  have all : ∀ w ∈ [288, 180, 126, 72, 144] ++ [18, 27, 9], 2 ^ twos w ∣ w ∧ ¬ 2 ^ (twos w + 1) ∣ w := by decide +kernel
  obtain ⟨-, a, -, b, -⟩ := h.exact e
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  exacts [all _ (List.mem_append_left _ a), all _ (List.mem_append_right _ b)]
end Refine.NunatakCores.Counters
