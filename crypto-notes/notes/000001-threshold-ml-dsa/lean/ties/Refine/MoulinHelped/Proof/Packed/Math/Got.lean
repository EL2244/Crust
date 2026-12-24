import Refine.MoulinHelped.Proof.Packed.Math.Turns
import MoulinHelped.Model.Bytes.Encoding
import MoulinHelped.Proof.Packed.AlgSeats
open MoulinHelped.Packed
/-! # The values that a reply hands a party -/
namespace Refine.Helped.Pk
open Rust
open MoulinHelped MoulinHelped.Packed
variable {G : Setup} (t : MoulinHelped.Task G)

theorem mem_gotAt {b : Bool} {p : ℕ} (hp : p < (dealtTo t b).length) {n : ℕ} (hn : n ≠ 2) (x : Bool × Bool × ℕ)
    (hx : x.1 = b) (g : ℕ) :
    g ∈ gotAt t ((dealtTo t b)[p]) n x ↔ g < x.2.2 ∧ t.f ≤ turnPlace (dealtTo t b).length p g := by
  subst hx
  unfold gotAt
  simp only [if_neg hn, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [mem_rotate_drop (Packed.seats_nodup x.1) hp g t.f, not_lt]

theorem gotAt_length {b : Bool} {p : ℕ} (hp : p < (dealtTo t b).length) {n : ℕ} (hn : n ≠ 2) (x : Bool × Bool × ℕ)
    (hx : x.1 = b) :
    (gotAt t ((dealtTo t b)[p]) n x).length = x.2.2 / (dealtTo t b).length * ((dealtTo t b).length - t.f) +
      (List.range (x.2.2 % (dealtTo t b).length)).countP (fun g => decide (t.f ≤ turnPlace (dealtTo t b).length p g)) := by
  rw [← count_turns hp, List.countP_eq_length_filter]
  congr 1
  subst hx
  unfold gotAt
  simp only [if_neg hn]
  apply List.filter_congr
  intro g _
  rw [decide_eq_decide, mem_rotate_drop (Packed.seats_nodup x.1) hp g t.f, not_lt]

theorem gotAt_off {j : Party G} {n : ℕ} (hn : n ≠ 2) (x : Bool × Bool × ℕ) (hj : j ∉ dealtTo t x.1) : gotAt t j n x = [] := by
  unfold gotAt
  simp only [if_neg hn]
  rw [List.filter_eq_nil_iff]
  intro g _ h
  exact hj (List.mem_rotate.1 (List.mem_of_mem_drop (of_decide_eq_true h)))
end Refine.Helped.Pk
