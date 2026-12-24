import SeedEngine.Proof.Game.Sums
import SeedEngine.Proof.Sharing
/-! What a dealer computes from its own world, and small facts on slots and places. -/
noncomputable section
namespace SeedEngine.Proof.Game.Errors
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track}
  {t : G.Table} {v : G.View} {sums : G.Replies} {u : G.Seen} {D : G.H → G.World} {S : Set G.H} {j : G.H}

theorem sum_only {R : Type} [AddCommMonoid R] (s₀ : G.σ) (a : R) : ∑ s, only s₀ a s = a := by
  simp [only]

/-- The values share themselves, as constants. -/
theorem spread_self (h : P.Values W.toHand) : Spread P W (fun _ => W) Set.univ :=
  ⟨h, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => Points.Shares.const _ _ _ _ _⟩

theorem honest_of_not_plus (ok : G.Ok) (hj : j ∉ G.plus.1) : j ∉ G.corrupt := fun c => hj (ok.within c)

theorem side_without (h : Spread P W D S) (hj : j ∈ S) {R : Type} [Zero R] (g : G.Side → R) :
    without j (fun U => g ((D j).side U)) = without j fun U => g (W.side U) :=
  without_congr fun U hU => by rw [(h.t j hj U hU).2]

theorem nu_eq (h : Spread P W D S) (hj : j ∈ S) (k : G.Sums) : Program.nu j k none (D j) = Program.nu j k none W := by
  unfold Program.nu
  rw [side_without h hj fun a => a.nu j k]

theorem num_mine (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) {l : G.Num} (hl : l ∈ P.numbers j)
    (e : G.Replies) : P.num (P.mine j (D j).toHand) e j l = P.num W.toHand e j l := by
  unfold Program.num
  congr 1
  funext i
  have := ((hP.dealers j hd).2.2.2.1 l hl).2 i
  rw [wire_known h hj this.1 this.2]

theorem total_eq (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) (k : G.Sums) :
    P.total j (D j) u k = ∑ l ∈ P.numbers j, P.hatted u j k l * P.num W.toHand (P.replies u) j l :=
  sum_congr rfl fun l hl => by rw [num_mine hP h hj hd hl]

theorem uses_num {l : G.Num} {i : G.Digit} (h : P.Uses j (.num l i)) : l ∈ P.numbers j := h.1

theorem uses_of {l : G.Num} {i : G.Digit} (h : l ∈ P.numbers j) (hw : P.weight j l i ≠ 0) : P.Uses j (.num l i) := ⟨h, hw⟩

theorem leafBit_inside (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) {l : G.Leaf} (hl : P.Uses j l) :
    P.leafBit j none (P.inside j (D j)) u l = P.leafBit j none W u l := by
  cases l with
  | num l i =>
    have := ((hP.dealers j hd).2.2.2.1 l (uses_num hl)).2 i
    exact wire_known h hj this.1 this.2 _
  | nu k i =>
    simp only [Program.leafBit, Program.bitMask, Program.inside]
    rw [side_without h hj fun a => G.bits.up (a.nbit j k i)]
  | quot k i =>
    simp only [Program.leafBit, Program.bitMask, Program.inside]
    rw [side_without h hj fun a => G.bits.up (a.kbit j k i)]

theorem leaves_inside (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (hd : j ∈ P.dealers) :
    P.leaves j none (P.inside j (D j)) u = P.leaves j none W u := by
  funext y
  unfold Program.leaves
  cases e : P.leafAt j y with
  | none => rfl
  | some l => simp only [Option.map_some, leafBit_inside hP h hj hd ((hP.dealers j hd).2.2.2.2.1 y l e)]

theorem partWire_inside (h : Spread P W D S) (hj : j ∈ S) : P.partWire j none (P.inside j (D j)) u = P.partWire j none W u := by
  funext i
  unfold Program.partWire
  split_ifs with hi
  · simp only [Program.partMask, Program.inside]
    rw [side_without h hj fun a => (a.part j ⟨i, hi⟩).1, side_without h hj fun a => (a.part j ⟨i, hi⟩).2]
  · rfl

end SeedEngine.Proof.Game.Errors
