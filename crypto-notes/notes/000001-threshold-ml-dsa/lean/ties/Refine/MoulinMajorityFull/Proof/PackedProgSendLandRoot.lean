import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardOut
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem square_place_zero {named : List (Usize × Reveal × packed.program.Ends)} {roots : ℕ}
    (hsq : (named.head?.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.length)) = some (0, .Square, roots) ∧
      ∀ e ∈ named.tail, e.2.1.kind ≠ .Square) {x : Usize × Reveal × packed.program.Ends}
    (hx : x ∈ named) (hk : x.2.1.kind = .Square) : x.1.val = 0 := by
  cases named with
  | nil => simp at hx
  | cons e l =>
    rcases List.mem_cons.1 hx with rfl | h1
    · simp at hsq; exact hsq.1
    · exact absurd hk (hsq.2 _ h1)

theorem flat_len_take (l : List Reveal) (i : ℕ) :
    (flat (l.take i)).length = ((l.take i).map (·.covers.val.length)).sum := by
  simp [flat, List.length_flatMap]

theorem placed_len (p0 : ℕ) (l : List Reveal) : (placed p0 l).length = l.length := by
  simpa using congrArg List.length (placed_snd_w p0 l)
theorem placed_at (p0 : ℕ) (l : List Reveal) {i : ℕ} (hi : i < l.length) :
    ((placed p0 l)[i]'(by rw [placed_len]; exact hi)).1 = p0 + (flat (l.take i)).length := by
  have := congrArg (·[i]?) (placed_fst p0 l)
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at this
  rw [List.getElem?_eq_getElem (by rw [placed_len]; exact hi)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this, flat_len_take]
end Refine.MoulinMajorityFull.Packed
