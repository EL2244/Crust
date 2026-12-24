import SeedEngine.Proof.Game.ErrorsBase
import SeedEngine.Proof.LinkJoin
/-! The leaves and the own claims of a dealer, on values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Errors
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track}
  {t : G.Table} {v : G.View} {sums : G.Replies} {u : G.Seen} {D : G.H → G.World} {S : Set G.H} {j : G.H}

theorem bitMask_mem (m : G.Sets → ZMod 2) : Program.bitMask j m none ∈ G.bits.W := by
  refine Subring.sum_mem _ fun U _ => ?_
  unfold without
  split_ifs
  · exact Subring.zero_mem _
  · exact G.bits.up_mem _

theorem leafBit_mem (hP : P.Shape X) (hW : P.Values W.toHand) (hd : j ∈ P.dealers) {l : G.Leaf} (hl : P.Uses j l) :
    P.leafBit j none W u l ∈ G.bits.W := by
  cases l with
  | num l i => exact (wire_shares (spread_self hW) (((hP.dealers j hd).2.2.2.1 l (uses_num hl)).2 i).1 _).2
  | nu k i => exact Subring.add_mem _ (bitMask_mem _) (G.bits.up_mem _)
  | quot k i => exact Subring.add_mem _ (bitMask_mem _) (G.bits.up_mem _)

theorem emb_bit {a : G.E} (h : a ∈ G.bits.W) : G.embE a = ((decide (a ≠ 0)).toNat : G.K.Λ) := by
  have one : (1 : G.E) ≠ 0 := fun e => by
    have := G.prE_one
    rw [e, map_zero] at this
    exact absurd this (by decide)
  obtain ⟨b, rfl⟩ := h
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) b with rfl | rfl
  · simp
  · simp [one]

/-- The three classes of leaves. -/
def leafEquiv : (G.Num × G.Digit) ⊕ ((k : G.Sums) × Fin (G.modulus k.1).nbits) ⊕ ((k : G.Sums) × Fin (G.modulus k.1).kbits) ≃
    G.Leaf where
  toFun
    | .inl a => .num a.1 a.2
    | .inr (.inl a) => .nu a.1 a.2
    | .inr (.inr a) => .quot a.1 a.2
  invFun
    | .num l i => .inl (l, i)
    | .nu k i => .inr (.inl ⟨k, i⟩)
    | .quot k i => .inr (.inr ⟨k, i⟩)
  left_inv a := by rcases a with a | a | a <;> rfl
  right_inv l := by cases l <;> rfl

/-- A sum over the positions of the tree is a sum over the leaves of the dealer. -/
theorem sum_positions (hP : P.Shape X) (hd : j ∈ P.dealers) {A : Type} [AddCommMonoid A] (g : G.Leaf → A)
    (hg : ∀ l i, P.weight j l i = 0 → g (.num l i) = 0) :
    ∑ y : List.Vector Bool (P.layers j), ((P.leafAt j y.toList).map g).getD 0 =
      ∑ l ∈ P.numbers j, ∑ i, g (.num l i) +
        (∑ k with P.under j k.1, ∑ i, g (.nu k i) + ∑ k with P.under j k.1, ∑ i, g (.quot k i)) := by
  obtain ⟨-, -, -, -, h1, h2⟩ := hP.dealers j hd
  have e1 (y : List.Vector Bool (P.layers j)) : ((P.leafAt j y.toList).map g).getD 0 =
      ∑ a, if P.leafAt j y.toList = some (leafEquiv a) then g (leafEquiv a) else 0 := by
    cases e : P.leafAt j y.toList with
    | none => simp
    | some l =>
      rw [sum_eq_single (leafEquiv.symm l)]
      · simp
      · intro a _ ha
        rw [if_neg]
        intro c
        exact ha (by rw [Option.some.inj c, Equiv.symm_apply_apply])
      · simp
  have e2 (l : G.Leaf) : (∑ y : List.Vector Bool (P.layers j), if P.leafAt j y.toList = some l then g l else 0) =
      if P.Uses j l then g l else 0 := by
    split_ifs with hl
    · obtain ⟨y, ⟨hy, hy'⟩, un⟩ := h2 l hl
      let y₀ : List.Vector Bool (P.layers j) := ⟨y, hy⟩
      refine (sum_eq_single y₀ (fun b _ hb => ?_) fun c => absurd (mem_univ _) c).trans (if_pos hy')
      exact if_neg fun c => hb (Subtype.ext (un b.1 ⟨b.2, c⟩))
    · exact sum_eq_zero fun y _ => if_neg fun c => hl (h1 _ _ c)
  simp only [e1]
  rw [sum_comm]
  simp only [e2]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma (α := fun k : G.Sums => Fin (G.modulus k.1).nbits),
    Fintype.sum_sigma (α := fun k : G.Sums => Fin (G.modulus k.1).kbits)]
  congr 1
  · rw [← sum_filter_add_sum_filter_not univ (· ∈ P.numbers j), filter_mem_eq_inter, univ_inter,
      sum_eq_zero (s := filter _ _), add_zero]
    · refine sum_congr rfl fun l hl => sum_congr rfl fun i _ => ?_
      by_cases hw : P.weight j l i = 0
      · exact (ite_eq_right_iff.2 fun _ => hg l i hw).trans (hg l i hw).symm
      · exact if_pos (uses_of hl hw)
    · exact fun l hl => sum_eq_zero fun i _ => if_neg fun c => (mem_filter.1 hl).2 (uses_num c)
  · congr 1 <;> rw [sum_filter] <;> refine sum_congr rfl fun k _ => ?_ <;> by_cases hk : P.under j k.1
    exacts [(sum_congr rfl fun i _ => if_pos hk).trans (if_pos hk).symm, (sum_eq_zero fun i _ => if_neg hk).trans (if_neg hk).symm,
      (sum_congr rfl fun i _ => if_pos hk).trans (if_pos hk).symm, (sum_eq_zero fun i _ => if_neg hk).trans (if_neg hk).symm]

/-- The leaves multiply to the first claim exactly if the exponents cancel the slacks. -/
theorem leaves_iff (ok : G.Ok) (hP : P.Shape X) (hW : P.Values W.toHand) (hd : j ∈ P.dealers) :
    ∏ y : List.Vector Bool (P.layers j), P.leaves j none W u y.toList = P.goal j u ↔
      ∑ k, P.chi u k * (eps P W u j k : ZMod G.star) = 0 := by
  have := ok.char
  let β : G.Leaf → ℕ := fun l => (decide (P.leafBit j none W u l ≠ 0)).toNat
  have e1 (y : List Bool) : P.leaves j none W u y =
      G.w ^ ((P.leafAt j y).map fun l => (P.eta j u l).val * β l).getD 0 := by
    unfold Program.leaves
    cases e : P.leafAt j y with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.getD_some]
      rw [emb_bit (leafBit_mem hP hW hd ((hP.dealers j hd).2.2.2.2.1 y l e)), leaf_bit]
  have hf : IsOfFinOrder G.w := orderOf_pos_iff.1 (ok.order ▸ Nat.pos_of_neZero G.star)
  simp only [e1]
  rw [prod_pow_eq_pow_sum, sum_positions hP hd _ fun l i hw => by simp [Program.eta, hw], Program.goal, hf.pow_eq_pow_iff_modEq, ok.order,
    ← ZMod.natCast_eq_natCast_iff, ← sub_eq_zero]
  refine Eq.congr_left ?_
  have e0 (f : G.Sums → ZMod G.star) (hf : ∀ k, ¬ P.under j k.1 → f k = 0) : ∑ k, f k = ∑ k with P.under j k.1, f k :=
    (sum_filter_of_ne fun k _ a => by_contra fun b => a (hf k b)).symm
  have e2 (k : G.Sums) (hk : P.under j k.1) : (eps P W u j k : ZMod G.star) =
      ∑ l ∈ P.numbers j, (P.hatted u j k l : ZMod G.star) * ∑ i, (P.weight j l i : ZMod G.star) * β (.num l i) -
        ∑ i, ((G.modulus k.1).weight i : ZMod G.star) * β (.nu k i) -
        (G.modulus k.1).p * ∑ i : Fin (G.modulus k.1).kbits, (2 : ZMod G.star) ^ i.val * β (.quot k i) -
        (((P.reply u (.note j k) : G.Res k.1).val : ZMod G.star) - (G.modulus k.1).p) := by
    simp only [eps, if_pos hk, slack, numN, numK, Program.num, number]
    push_cast
    simp only [β, Program.leafBit]
    ring
  have e3 : ∑ l ∈ P.numbers j, ∑ i, P.eta j u (.num l i) * (β (.num l i) : ZMod G.star) =
      ∑ k, P.chi u k * ∑ l ∈ P.numbers j, (P.hatted u j k l : ZMod G.star) *
        ∑ i, (P.weight j l i : ZMod G.star) * β (.num l i) := by
    simp only [Program.eta, mul_sum, sum_mul]
    rw [sum_comm (s := univ) (t := P.numbers j)]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have e4 : ∑ k with P.under j k.1, ∑ i, P.eta j u (.nu k i) * (β (.nu k i) : ZMod G.star) =
      -∑ k with P.under j k.1, P.chi u k * ∑ i, ((G.modulus k.1).weight i : ZMod G.star) * β (.nu k i) := by
    simp only [Program.eta, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have e5 : ∑ k with P.under j k.1, ∑ i, P.eta j u (.quot k i) * (β (.quot k i) : ZMod G.star) =
      -∑ k with P.under j k.1, P.chi u k *
        ((G.modulus k.1).p * ∑ i : Fin (G.modulus k.1).kbits, (2 : ZMod G.star) ^ i.val * β (.quot k i)) := by
    simp only [Program.eta, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e3, e4, e5, e0 _ fun k hk => by
      rw [sum_eq_zero fun l hl => by rw [hP.hatted_zero hd hk u hl, Nat.cast_zero, zero_mul], mul_zero],
    e0 (fun k => P.chi u k * (eps P W u j k : ZMod G.star)) fun k hk => by simp [eps, hk],
    sum_congr (f := fun k => P.chi u k * (eps P W u j k : ZMod G.star)) rfl fun k hk => by rw [e2 k (mem_filter.1 hk).2]]
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem extend_sum {K ι : Type} [CommRing K] (s : Finset ι) (a : List K) (f : ι → List Bool → K) :
    ∑ i ∈ s, extend a (f i) = extend a fun y => ∑ i ∈ s, f i y := by
  induction a generalizing f with
  | nil => rfl
  | cons b a ih => simp only [extend, sum_add_distrib, ← mul_sum, ih]

theorem layer_value (hd : j ∈ P.dealers) (i : Fin (parts G.deep)) : (P.row .two none W u (.layer j i)).value =
    if i.val < parts (P.layers j) ∧ (P.stage j none W u i).Ends then
      (P.partWire j none W u i).1 * (P.partWire j none W u i).2 - (P.stage j none W u i).c else 0 := by
  change (P.linkRow none W u (.layer j i)).value = _
  simp only [Program.linkRow, hd, true_and]
  split_ifs
  · simp [Row.value, sum_only, sub_eq_add_neg]
  · simp [Row.value]

theorem leaves_value (ok : G.Ok) (hd : j ∈ P.dealers) : (P.row .two none W u (.leaves j)).value =
    (P.stage j none W u (parts (P.layers j))).c - extend (P.stage j none W u (parts (P.layers j))).u (P.leaves j none W u) := by
  have := ok.char
  change (P.linkRow none W u (.leaves j)).value = _
  have e : P.leaves j none W u = fun y => 1 + ∑ s, ((P.leafAt j y).map fun l =>
      only (P.leafSlot j l) ((G.w ^ (P.eta j u l).val + 1) * G.embE (P.leafBit j none W u l)) s).getD 0 := by
    funext y
    unfold Program.leaves
    cases P.leafAt j y with
    | none => simp
    | some l => simp only [Option.map_some, Option.getD_some, sum_only, leaf, mul_comm]
  simp only [Program.linkRow, hd, if_true, Row.value, List.map_nil, List.sum_nil, zero_add, sum_sub_distrib, sum_only]
  rw [e, LinkTree.extend_add, LinkTree.extend_const, extend_sum, sub_sub]

/-- The own claims of a dealer hold exactly if its rows are zero. -/
theorem accepts_iff (ok : G.Ok) (hP : P.Shape X) (hd : j ∈ P.dealers) :
    AcceptsAt (P.order j) (P.leaves j none W u) (P.layers j) (P.goal j u) (P.partWire j none W u) ((u.step (P.tied + 4)).z j) ↔
      (∀ i, (P.row .two none W u (.layer j i)).value = 0) ∧ (P.row .two none W u (.leaves j)).value = 0 := by
  rw [leaves_value ok hd, sub_eq_zero]
  refine and_congr ⟨fun h i => ?_, fun h i hi e => ?_⟩ Iff.rfl
  · rw [layer_value hd]
    split_ifs with c
    · exact sub_eq_zero.2 (h i c.1 c.2)
    · rfl
  · have := h ⟨i, hi.trans_le (LinkTree.parts_mono (hP.dealers j hd).2.2.1)⟩
    rw [layer_value hd, if_pos ⟨hi, e⟩] at this
    exact sub_eq_zero.1 this

end SeedEngine.Proof.Game.Errors
