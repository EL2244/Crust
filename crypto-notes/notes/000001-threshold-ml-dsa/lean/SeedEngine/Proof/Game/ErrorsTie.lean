import SeedEngine.Proof.Game.ErrorsBase
import SeedEngine.Proof.Link
/-! The tested residue of the link, and what the lucky events read of a view. -/
noncomputable section
namespace SeedEngine.Proof.Game.Errors
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track}
  {t : G.Table} {v : G.View} {sums : G.Replies} {u : G.Seen} {D : G.H → G.World} {S : Set G.H} {j : G.H}

theorem sum_delta (k : G.Sums) : ∑ s, P.delta none W u k s =
    ∑ j ∈ P.dealing k.1, (Program.nu j k none W + P.reply u (.note j k)) -
      ∑ ι, P.lam u k ι * P.wire (P.side ⟨k.1, ι⟩) none W.toHand (P.before (P.tied + 1) (P.replies u)) := by
  unfold Program.delta
  rw [sum_sub_distrib, sum_only, sum_comm]
  simp only [← mul_sum, sum_only]

theorem sum_gap (hP : P.Shape X) (k : G.Sums) : ∑ ι, P.lam u k ι * P.gap W.toHand (P.replies u) ⟨k.1, ι⟩ =
    ∑ j ∈ P.dealing k.1, ((∑ l ∈ P.numbers j, P.hatted u j k l * P.num W.toHand (P.replies u) j l : ℕ) : G.Res k.1) -
      ∑ ι, P.lam u k ι * P.wire (P.side ⟨k.1, ι⟩) none W.toHand (P.before (P.tied + 1) (P.replies u)) := by
  rw [sum_subset (s₂ := P.dealers) (fun _ a => (Program.mem_dealing.1 a).1) fun j hj a => by
    rw [sum_eq_zero fun l hl => by rw [hP.hatted_zero hj (fun b => a (Program.mem_dealing.2 ⟨hj, b⟩)) u hl, zero_mul], Nat.cast_zero]]
  unfold Program.gap Program.hatted
  simp only [mul_sub, sum_sub_distrib, Nat.cast_sum, Nat.cast_mul, cast_hat, mul_sum, sum_mul, mul_assoc]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

/-- The tested residue, from the gaps, the numbers and the slacks. -/
theorem delta_error (hP : P.Shape X) (k : G.Sums) : ∑ s, P.delta none W u k s =
    ∑ ι, P.lam u k ι * P.gap W.toHand (P.replies u) ⟨k.1, ι⟩ + ∑ j ∈ P.dealing k.1, (Program.nu j k none W - numN P W u j k) -
      ∑ j ∈ P.dealing k.1, (eps P W u j k : G.Res k.1) := by
  rw [sum_delta, sum_gap hP, sum_congr (f := fun j => (eps P W u j k : G.Res k.1)) rfl fun j hj =>
    congrArg _ (if_pos (Program.mem_dealing.1 hj).2)]
  simp only [cast_slack, ZMod.natCast_zmod_val, sum_sub_distrib, sum_add_distrib]
  ring

theorem delta_eq (ok : G.Ok) (hP : P.Shape X) (h : Whole P N W x T t v sums) (hl : P.Linked) (k : G.Sums) :
    T.delta N P t v sums k = ∑ s, P.delta none W v.seen k s := by
  have e : ∑ j ∈ P.dealing k.1 ∩ G.plus.1, (Program.nu j k none (T.world t v.rid 0 j) + P.reply v.seen (.note j k) -
      P.total j (T.world t v.rid 0 j) v.seen k) = ∑ j ∈ P.dealing k.1, (Program.nu j k none W + P.reply v.seen (.note j k) -
        ((∑ l ∈ P.numbers j, P.hatted v.seen j k l * P.num W.toHand (P.replies v.seen) j l : ℕ) : G.Res k.1)) := by
    rw [← sum_subset (inter_subset_left (s₁ := P.dealing k.1) (s₂ := G.plus.1))]
    · exact sum_congr rfl fun j hj => by
        rw [nu_eq h.spread (mem_inter.1 hj).2, 
          total_eq hP h.spread (mem_inter.1 hj).2 (Program.mem_dealing.1 (mem_inter.1 hj).1).1]
    · intro j hd hj
      have hj' : j ∉ G.plus.1 := fun c => hj (mem_inter.2 ⟨hd, c⟩)
      have := h.stands (.note j k) j (by simp [Program.when, hd]) rfl (honest_of_not_plus ok hj') (fun _ _ e => by cases e)
      rw [this, ← total_eq hP (spread_self h.spread.values) (Set.mem_univ j) (Program.mem_dealing.1 hd).1]
      simp [actual, Program.owner, Program.listed]
  rw [Track.delta, h.gaps hl, e, sum_delta, sum_gap hP, sum_sub_distrib]
  ring

/-- A modulus that no dealer runs has nothing to test. -/
theorem delta_unused (hP : P.Shape X) (hl : P.Linked) {k : G.Sums} (hk : P.dealing k.1 = ∅) : ∑ s, P.delta none W u k s = 0 := by
  simp [sum_delta, hk, fun ι => hP.unused hl ⟨k.1, ι⟩ hk]

theorem generator_tie (ok : G.Ok) (hP : P.Shape X) (h : Whole P N W x T t v sums) (c : G.Rg) :
    T.generators N P t v sums c none = ∑ s, P.tested c none W v.seen none s := by
  cases c with
  | two => simp [Track.generators, Program.tested]
  | more r => simp [Track.generators, Program.tested]
  | odd =>
    simp only [Track.generators, Program.tested]
    split_ifs with hl
    · rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [delta_eq ok hP h hl, map_sum, mul_sum]
    · simp

theorem step_take {n r : ℕ} (h : r ≤ n) : Seen.step (u.take n) r = u.step r := by
  unfold Seen.step
  split_ifs with h0
  · rfl
  · rw [List.getElem?_take_of_lt (by omega)]

theorem reply_take {n : ℕ} {y : G.Spot} (h : P.when y ≤ n) : P.reply (u.take n) y = P.reply u y := by
  unfold Program.reply
  rw [step_take h]

theorem before_take {n r : ℕ} (h : r ≤ n + 1) : P.before r (P.replies (u.take n)) = P.before r (P.replies u) := by
  funext p
  unfold Program.before
  split_ifs with hp
  · refine reply_take ?_
    simp only [Program.when]
    split <;> omega
  · rfl

theorem num_take {n : ℕ} (h : P.tied ≤ n) (k : G.Hand) : P.num k (P.replies (u.take n)) = P.num k (P.replies u) := by
  funext j l
  unfold Program.num
  rw [before_take (by omega)]

theorem gap_take {n : ℕ} (h : P.tied ≤ n) (k : G.Hand) : P.gap k (P.replies (u.take n)) = P.gap k (P.replies u) := by
  funext ι
  unfold Program.gap
  rw [before_take (by omega), num_take h]

theorem numN_take {n : ℕ} (h : 1 ≤ n) (k : G.Sums) : numN P W (u.take n) j k = numN P W u j k := by
  have e (i : Fin (G.modulus k.1).nbits) : P.leafBit j none W (u.take n) (.nu k i) = P.leafBit j none W u (.nu k i) := by
    simp only [Program.leafBit]
    rw [reply_take]
    simp only [Program.when]
    split_ifs <;> omega
  simp only [numN, e]

theorem eps_take {n : ℕ} (h : P.tied + 2 ≤ n) : eps P W (u.take n) j = eps P W u j := by
  funext k
  have e1 : numK P W (u.take n) j k = numK P W u j k := by
    have e (i : Fin (G.modulus k.1).kbits) : P.leafBit j none W (u.take n) (.quot k i) = P.leafBit j none W u (.quot k i) := by
      simp only [Program.leafBit]
      rw [reply_take]
      simp only [Program.when]
      split_ifs <;> omega
    simp only [numK, e]
  have e2 : P.reply (u.take n) (.note j k) = P.reply u (.note j k) := by
    rw [reply_take]
    simp only [Program.when]
    split_ifs <;> omega
  have e3 : P.hatted (u.take n) j k = P.hatted u j k := by
    funext l
    unfold Program.hatted Program.lam
    rw [step_take (by omega), before_take (by omega)]
  unfold eps
  rw [e1, e2, e3, numN_take (by omega), num_take (by omega)]

end SeedEngine.Proof.Game.Errors
