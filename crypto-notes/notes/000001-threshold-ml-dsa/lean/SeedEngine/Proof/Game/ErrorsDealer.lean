import SeedEngine.Proof.Game.ErrorsBase
import SeedEngine.Proof.TreeList
import SeedEngine.Proof.Moduli
/-! An honest dealer has no slack and sends the true parts. -/
noncomputable section
namespace SeedEngine.Proof.Game.Errors
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track}
  {t : G.Table} {v : G.View} {sums : G.Replies} {u : G.Seen} {D : G.H → G.World} {S : Set G.H} {j : G.H}

/-- A mask and a reply that is true give the bit. -/
theorem bit_unmask (m : G.Sets → ZMod 2) (b : ZMod 2) :
    Program.bitMask j m none + G.bits.up (b - G.prE (Program.bitMask j m none)) = G.bits.up b := by
  have e : Program.bitMask j m none = ZMod.castHom (dvd_refl 2) G.E (∑ U, without j m U) := by
    rw [map_sum]
    refine sum_congr rfl fun U _ => ?_
    unfold without
    split_ifs
    · exact (map_zero _).symm
    · rfl
  have p : G.prE (ZMod.castHom (dvd_refl 2) G.E (∑ U, without j m U)) = ∑ U, without j m U := G.bits.pr_up _
  rw [e, p]
  change _ + ZMod.castHom (dvd_refl 2) G.E _ = ZMod.castHom (dvd_refl 2) G.E _
  rw [← map_add, add_sub_cancel]

theorem decide_up {a : G.E} {β : Bool} (h : a = G.bits.up (β.toNat : ZMod 2)) : decide (a ≠ 0) = β := by
  subst h
  cases β
  · simp
  · refine decide_eq_true fun c => ?_
    have := G.bits.pr_up ((true.toNat : ℕ) : ZMod 2)
    rw [c, map_zero] at this
    exact absurd this (show (0 : ZMod 2) ≠ ((true.toNat : ℕ) : ZMod 2) by decide)

theorem honest_numN (h : Whole P N W x T t v sums) {k : G.Sums} (hd : j ∈ P.dealing k.1) (hj : j ∉ G.corrupt) :
    numN P W v.seen j k = number (G.modulus k.1).weight ((G.modulus k.1).preimage (Program.nu j k none W)) := by
  unfold numN
  congr 1
  funext i
  have := h.stands (.nbit j k i) j (by simp [Program.when, hd]) rfl hj (fun _ _ e => by cases e)
  refine decide_up ?_
  simp only [Program.leafBit]
  rw [this]
  exact bit_unmask _ _

theorem honest_numK (h : Whole P N W x T t v sums) {k : G.Sums} (hd : j ∈ P.dealing k.1) (hj : j ∉ G.corrupt) :
    numK P W v.seen j k = P.quotient j W v.seen k % 2 ^ (G.modulus k.1).kbits := by
  unfold numK number
  rw [← sum_testBit]
  refine sum_congr rfl fun i _ => ?_
  have := h.stands (.kbit j k i) j (by simp [Program.when, hd]) rfl hj (fun _ _ e => by cases e)
  refine congrArg (fun b : Bool => 2 ^ i.val * b.toNat) (decide_up ?_)
  simp only [Program.leafBit]
  rw [this]
  exact bit_unmask _ _

theorem total_le (hP : P.Shape X) (hd : j ∈ P.dealers) (k : G.Sums) (h : G.Hand) :
    ∑ l ∈ P.numbers j, P.hatted u j k l * P.num h (P.replies u) j l ≤ (G.modulus k.1).most :=
  shape_le_most hP hd u k _

theorem honest_eps (ok : G.Ok) (hP : P.Shape X) (h : Whole P N W x T t v sums) (hd : j ∈ P.dealers) (hj : j ∉ G.corrupt) :
    eps P W v.seen j = 0 := by
  funext k
  by_cases hu : P.under j k.1
  swap
  · exact if_neg hu
  have hk := Program.mem_dealing.2 ⟨hd, hu⟩
  have hn : P.reply v.seen (.note j k) = (P.total j W v.seen k : G.Res k.1) - Program.nu j k none W :=
    h.stands (.note j k) j (by simp [Program.when, hk]) rfl hj (fun _ _ e => by cases e)
  have ht := total_eq (u := v.seen) hP (spread_self h.spread.values) (Set.mem_univ j) hd k
  obtain ⟨h1, h2⟩ := honest_quotient (ok.sizes k.1) (ht ▸ total_le hP hd k W.toHand) (Program.nu j k none W)
  unfold eps
  rw [if_pos hu, honest_numN h hk hj, honest_numK h hk hj, hn, ← ht,
    Nat.mod_eq_of_lt (show P.quotient j W v.seen k < 2 ^ (G.modulus k.1).kbits from h1)]
  exact h2

theorem honest_parts (hP : P.Shape X) (h : Whole P N W x T t v sums) (hd : j ∈ P.dealers) (hj : j ∉ G.corrupt) {i : ℕ}
    (hi : i < parts (P.layers j)) :
    P.partWire j none W v.seen i =
      (P.stage j none W v.seen i).partAt (P.order j) (P.leaves j none W v.seen) (P.layers j) := by
  have hi' : i < parts G.deep := hi.trans_le (LinkTree.parts_mono (hP.dealers j hd).2.2.1)
  have := h.stands (.part j ⟨i, hi'⟩) j (by simp [Program.when, hd, hi]) rfl hj (fun _ _ e => by cases e)
  unfold Program.partWire Program.stage
  rw [dif_pos hi', this, TreeAt.part_after]
  simp only [actual, Program.owner, Program.listed, coinsOf]
  rw [leaves_inside hP (spread_self h.spread.values) (Set.mem_univ j) hd, add_sub_cancel]
  rfl

theorem stage_inside (h : Spread P W D S) (hj : j ∈ S) : P.stage j none (P.inside j (D j)) u = P.stage j none W u := by
  funext i
  unfold Program.stage
  rw [partWire_inside h hj]

/-- A dealer reads the rows of its own tree. -/
theorem layer_inside (h : Spread P W D S) (hj : j ∈ S) (c : G.Rg) (i : Fin (parts G.deep)) :
    P.row c none (P.inside j (D j)) u (.layer j i) = P.row c none W u (.layer j i) := by
  cases c with
  | two => simp only [Program.row, Program.linkRow, stage_inside h hj, partWire_inside h hj]
  | odd => rfl
  | more r => rfl

theorem leaves_row_inside (hP : P.Shape X) (h : Spread P W D S) (hj : j ∈ S) (c : G.Rg) :
    P.row c none (P.inside j (D j)) u (.leaves j) = P.row c none W u (.leaves j) := by
  cases c with
  | two =>
    simp only [Program.row, Program.linkRow, stage_inside h hj]
    split_ifs with hd
    · congr 1
      funext s
      congr 2
      funext y
      cases e : P.leafAt j y with
      | none => rfl
      | some l => simp only [Option.map_some, leafBit_inside hP h hj hd ((hP.dealers j hd).2.2.2.2.1 y l e)]
    · rfl
  | odd => rfl
  | more r => rfl

/-- A holder that does not deal has empty rows, and so has a ring other than that of bits. -/
theorem link_rows_empty {c : G.Rg} (h : j ∉ P.dealers ∨ c ≠ .two) :
    (∀ i, (P.row c none W u (.layer j i)).value = 0) ∧ (P.row c none W u (.leaves j)).value = 0 := by
  cases c with
  | two =>
    have hd : j ∉ P.dealers := h.resolve_right fun e => e rfl
    simp [Program.row, Program.linkRow, hd, Row.value]
  | odd => simp [Program.row, Row.value]
  | more r => simp [Program.row, Row.value]

end SeedEngine.Proof.Game.Errors
