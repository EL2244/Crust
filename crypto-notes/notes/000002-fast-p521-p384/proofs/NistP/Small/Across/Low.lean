import NistP.Small.Across.Left
/-! # The status as an int, and words behind the given ones -/
namespace NistP.Small.Across
variable [Routines]
open Isa SmallBase.Trace
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {i : ℕ} {x y : List W}

/-- The first word modulo 2^32 -/
def low : List W → List W
  | [] => []
  | w :: l => .ofNat 64 (w.toNat % 2 ^ 32) :: l

theorem low_length (y) : (low y).length = y.length := by cases y <;> rfl
theorem low_tail (y) : (low y).tail = y.tail := by cases y <;> rfl
theorem low_head (y) : ((low y).headD 0).toNat = (y.headD 0).toNat % 2 ^ 32 := by
  cases y
  · rfl
  · simp only [low, List.headD_cons, BitVec.toNat_ofNat]; omega

theorem tree_status (K ι i) : ∃ n k t, treeOf K i (real C.p (ideal C R) ι) = .ret n ([if k = 0 then 1 else 0] :: t) := by
  unfold treeOf
  split
  · unfold Expect.program; split <;> repeat' first | exact ⟨_, _, _, rfl⟩ | split
  · exact ⟨_, _, _, rfl⟩

theorem Shows.low {want k t} (s : statusOnly want) (h : Shows X y want ([k] :: t)) (lt : k < 2 ^ 32) : Shows X (low y) want ([k] :: t) := by
  obtain ⟨vs, h, e⟩ := h
  unfold statusOnly at s
  split at s; swap; · cases s
  obtain _ | ⟨a, -⟩ := id h
  simp only [List.map_cons, List.cons.injEq] at e
  cases y with
  | nil => exact ⟨_, h, by simp [e]⟩
  | cons w l =>
    have : w.toNat = k := by simpa [Arg.Holds, Format.has, words, number, e.1] using a.symm
    rw [show Across.low (w :: l) = w :: l by simp only [Across.low, this, Nat.mod_eq_of_lt lt]; rw [← this]; simp]
    exact ⟨_, h, by simp [e]⟩

theorem _root_.NistP.Small.Computes.low (a : statusOnly (D.wantOf i)) (b : (100 ≤ i || statusOnly (D.refusing i)) = true) (h : Computes C D R X i x y) : Computes C D R X i x (low y) := fun ι G => by
  refine ⟨fun r k => ?_, fun j hj bad => Shows.low ?_ ((h ι G).2 j hj bad) (by decide)⟩
  · obtain ⟨n, s, t, e⟩ := tree_status (C := C) (R := R) D.consts ι i
    have := k ι fun _ _ => rfl
    rw [e] at this
    obtain ⟨-, rfl⟩ := this
    exact Shows.low a ((h ι G).1 _ k) (by split <;> decide)
  · have : i < 100 := by unfold refusable inRows at hj; split_ifs at hj <;> first | omega | cases hj
    simpa [Nat.not_le.2 this] using b

theorem _root_.NistP.Small.Computes.pad {n more} (lt : (D.givenOf i).all (·.below n)) (h : Computes C D R X i (words x (List.range n) ++ more) y) : Computes C D R X i x y := fun ι G => h ι fun g hg => by
  have get {j} (hj : j < n) : (words x (List.range n) ++ more).getD j 0 = x.getD j 0 := by
    rw [List.getD_append _ _ _ _ (by simpa [words] using hj)]; simp [words, hj]
  have w {l : List ℕ} (hl : l.all (· < n)) : words (words x (List.range n) ++ more) l = words x l :=
    List.map_congr_left fun j hj => get (by simpa using List.all_eq_true.1 hl j hj)
  have a := List.all_eq_true.1 lt g hg
  have b := G g hg
  cases g <;> simp only [Given.Holds, Given.below, decide_eq_true_eq] at a b ⊢
  all_goals first | rwa [w a] | rwa [get a]

end NistP.Small.Across
