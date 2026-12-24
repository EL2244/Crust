import NistP.Small.Init.Joined
/-! # Words behind those of a call -/
namespace NistP.Small
variable [Routines]
open Isa Isa.Core Isa.X86 NistP.Small.Prep
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- The n words of a call, then the words e: the return address and the saved registers. -/
def trailed (n : ℕ) (e x : List W) : List W := words x (List.range n) ++ e

theorem behind_getD {n e x j} (h : j < n) : (trailed n e x).getD j 0 = x.getD j 0 := by
  rw [trailed, List.getD_append _ _ _ _ (by simpa [words] using h)]; simp [words, h]

theorem behind_slot {e x k} (h : k < 25) : words (trailed (1 + memoryWords) e x).tail (number9 (slot k)) = words x.tail (number9 (slot k)) :=
  List.map_congr_left fun j hj => by
    have := List.mem_range'_1.1 hj
    rw [tail_getD, tail_getD, behind_getD (by simp only [slot, memoryWords] at *; omega)]

theorem Prep.Builds.behind {i h} (b : Builds C X D i h) (e : ℕ → List W → List W) : Builds C X D i fun k x => h k (trailed (1 + memoryWords) (e k x) x) := fun x y z h1 h2 h3 h4 h5 => by
  obtain ⟨p, q⟩ := b x y (fun k => Small.trailed (1 + memoryWords) (e k (z k)) (z k)) h1 h2 (by rwa [behind_slot (by decide)]) (by rwa [behind_slot (by decide)]) (by rwa [behind_slot (by decide)])
  refine ⟨p, fun l P hP => ?_⟩
  have := q (fun k hk c hc => by
    rw [behind_getD (by simp only [cells, List.mem_append, List.mem_range'_1, slot, fieldAt, memoryWords] at hc ⊢; omega)]; exact l k hk c hc) P hP
  simpa only [behind_slot (show 19 < 25 by decide)] using this

theorem Computes.behind {R i n e x y} (c : (D.givenOf i).all (·.below n)) (h : Computes C D R X i (trailed n e x) y) : Computes C D R X i x y := fun ι G => h ι fun g hg => by
  have a := List.all_eq_true.1 c g hg
  have b := G g hg
  have w {l : List ℕ} (hl : l.all (· < n)) : words (Small.trailed n e x) l = words x l := List.map_congr_left fun j hj => behind_getD (by simpa using List.all_eq_true.1 hl j hj)
  cases g <;> simp only [Given.Holds, Given.below, decide_eq_true_eq] at a b ⊢
  exacts [by rwa [w a], by rwa [w a], by rwa [behind_getD a], by rwa [w a]]

end NistP.Small
