import Pingo.Game.Inner.Replies.Moves

/-! # Pingo: a reply is uniform, and a guess at a value that is not yet open is rarely right -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {T pick}
  {s : St Γ} {t : Fips} {U : Sds Γ} {V : Covers Γ} {ct : Dig} {j : Place Γ} {u : Sd} {pid : Dig} {b : Serial} {L : Layout Γ}

theorem hides_iff (hy : l.place ct = some (pid, b, L)) {p} : Hides C l ct p j ↔ j ∈ Γ.keepers b ∧ ¬ Γ.Active b p ∧ L.S p ∉ C := by
  simp [Hides, hy]
theorem coverOf_reply (g : Good C l) (r : l.replied ct j = none) (a : Sd) (W : Place Γ → Sd) :
    coverOf C (⟨.reply ct j u, a⟩ :: l) (update V (ct, j) W) = fun c p j' =>
      if (c, j') = (ct, j) ∧ Hides C l ct p j then some ((coverOf C l V c p j').getD (W p)) else coverOf C l V c p j' := by
  funext c p j'
  have hh : Hides C (⟨.reply ct j u, a⟩ :: l) c p j' = Hides C l c p j' := by simp only [Hides, place_skip (x := .reply ct j u) _ nofun nofun]
  rw [coverOf, got_skip (by simp), replied_hit]; simp only [hh]
  by_cases e : (c, j') = (ct, j)
  · cases e
    rcases e : l.got (.gate ct p j) with _ | z
    · simp [coverOf, e, r]
    · simp [coverOf, e, g.gate ct p j ⟨z, got_mem e⟩]
  · simp only [e, Ne.symm e, if_false, false_and, update_of_ne e, coverOf]
theorem sdOf_reply (g : Good C l) (h : l.Allows C T pick (.reply ct j u)) (hy : l.place ct = some (pid, b, L)) (a : Sd) {v v'}
    (hv : ∀ c j', (c, j') ≠ (ct, j) → ∀ p, v' c p j' = v c p j') : sdOf (⟨.reply ct j u, a⟩ :: l) U v' =
      fun p b' j' => if (p, b', j') = (pid, b, j) then a - u - ∑ q, (v' ct q j).getD 0 else sdOf l U v p b' j' := by
  have r : l.replied ct j = none := replied_eq_none.2 h.1
  have pl : ∀ c, place (⟨.reply ct j u, a⟩ :: l) c = l.place c := fun c => place_skip c nofun nofun
  funext p b' j'
  split_ifs with e
  · cases e
    rw [(g.cons h).sent (ct := ct) ⟨⟨L, by rw [pl, hy]⟩, by simp⟩]; simp
  · have ne : ∀ c, Sent l p b' j' c → (c, j') ≠ (ct, j) := fun c m e => by cases e; exact m.2 r
    have : Sent (⟨.reply ct j u, a⟩ :: l) p b' j' = Sent l p b' j' := by
      funext c
      rw [Sent, Sent, pl, replied_hit]
      split_ifs with e'
      · cases e'
        have : ¬ ∃ M, l.place ct = some (p, b', M) := fun ⟨M, m⟩ => by rw [hy] at m; cases m; exact e rfl
        simp only [this, false_and]
      · rfl
    rw [sdOf, sdOf, this]
    simp only [has_cons, reduceCtorEq, false_or]
    split_ifs with m
    · have := ne _ (epsilon_spec m)
      simp only [replied_hit, if_neg this.symm, hv _ _ this]
    all_goals rfl
theorem sdOf_cell {v} (hs : ¬ ∃ c, Sent l pid b j c) (hc : l.Has (.commit pid b j)) (z : Sd) :
    sdOf l (update U (pid, b, j) z) v = fun p b' j' => if (p, b', j') = (pid, b, j) then z else sdOf l U v p b' j' := by
  funext p b' j'
  split_ifs with e
  · cases e; rw [sdOf, if_neg hs, if_pos hc, update_self]
  · exact sdOf_congr (update_of_ne e _ _) fun _ _ _ => rfl

theorem moves_reply (g : Good C l) (h : l.Allows C T pick (.reply ct j u)) : Moves C key part l s t (.reply ct j u) 0 := fun G _ => by
  obtain ⟨h₁, hb, ⟨pid, b, L⟩, hy, -, -, hc⟩ := id h
  have hy := Option.mem_def.1 hy
  have r : l.replied ct j = none := replied_eq_none.2 h₁
  have hs : ¬ ∃ c, Sent l pid b j c := fun ⟨c, m⟩ => by cases g.one m hy hb; exact m.2 r
  let cv (V : Covers Γ) (W : Place Γ → Sd) : Dig → Place Γ → Place Γ → Option Sd := fun c p j' =>
    if (c, j') = (ct, j) ∧ Hides C l ct p j then some ((coverOf C l V c p j').getD (W p)) else coverOf C l V c p j'
  let sd (U : Sds Γ) (V : Covers Γ) (z : Sd) : Dig → Serial → Place Γ → Sd := fun p b' j' =>
    if (p, b', j') = (pid, b, j) then z else sdOf l U (coverOf C l V) p b' j'
  have sum : ∀ V W, (∑ p, if Hides C l ct p j then (coverOf C l V ct p j).getD (W p) else 0) = ∑ p, (cv V W ct p j).getD 0 := fun V W =>
    sum_congr rfl fun p _ => by
      by_cases e : Hides C l ct p j
      · simp only [cv, e, and_self, if_true, Option.getD_some]
      · have : l.got (.gate ct p j) = none := got_eq_none.2 fun m => e (g.gate _ _ _ m)
        simp only [cv, e, and_false, if_false, coverOf, this, Option.elim_none, Option.getD_none]
  have lifted : ∀ a U V W, lift C key (⟨.reply ct j u, a⟩ :: l) s U (update V (ct, j) W) =
      fill s (sd U V (a - u - ∑ p, (cv V W ct p j).getD 0)) (padOf key l s) (cv V W) := fun a U V W => by
    rw [lift, coverOf_reply g r, sdOf_reply g h hy (v := coverOf C l V) a fun c j' e p => if_neg fun m => e m.1,
      padOf_skip g (by simp) h (holds_refl (by simp) _)]
  simp only [stage, Nat.reduceLT, if_true, if_false, base, truth, hy, Option.elim_some, mean_lawWith_map, mean_lawWith_sample, add_zero,
    mean_covers _ _ _ _ _ (List.nodup_finRange _), List.mem_finRange, true_and, ← hides_iff hy]
  rw [← both_comm]; simp only [both]
  rw [mean_cell (pid, b, j)]
  refine le_of_eq (congrArg _ (funext fun U => ?_))
  rw [mean_comm]; symm; rw [mean_cell (ct, j)]
  refine congrArg _ (funext fun V => ?_)
  symm; rw [mean_comm]
  refine congrArg _ (funext fun W => ?_)
  refine Eq.trans ?_ (mean_unif_equiv (Equiv.addRight (u + ∑ p, (cv V W ct p j).getD 0)) _)
  refine congrArg _ (funext fun z => ?_)
  rw [lifted]
  simp only [lift, fill, drawn, sdOf_cell hs hc, if_true, Equiv.coe_addRight, sum, add_assoc, sub_sub, add_sub_cancel_right]
  simp only [sd, cv]

theorem both_le {g g' : Sds Γ → Covers Γ → ℝ≥0∞} (h : ∀ U V, g U V ≤ g' U V) : both g ≤ both g' :=
  mean_mono _ fun U _ => mean_mono _ fun V _ => h U V
/-- The value of a place whose state cannot be opened meets a guess rarely. -/
theorem guess_rare (g : Good C l) (hc : l.Has (.commit pid b j)) (ho : ¬ l.Openable C pid b j) (z : Sd) :
    both (fun U V => ind (sdOf l U (coverOf C l V) pid b j = z)) ≤ 1 / 2 ^ 384 := by
  by_cases hs : ∃ c, Sent l pid b j c
  · obtain ⟨ct, m⟩ := hs
    obtain ⟨⟨L, hy⟩, r⟩ := id m
    obtain ⟨p, hh, hg⟩ : ∃ p, Hides C l ct p j ∧ ¬ l.Has (.gate ct p j) := by
      by_contra n; push Not at n
      exact ho ⟨ct, L, hy, has_reply.1 r, fun k p c a => n p ((hides_iff hy).2 ⟨k, a, c⟩)⟩
    refine mean_le _ fun U _ => ?_
    rw [mean_cell₂ (ct, j) p]
    refine mean_le _ fun V _ => le_trans (le_of_eq ?_)
      (mean_hit ((l.replied ct j).getD 0 - ∑ q ∈ univ.erase p, (coverOf C l V ct q j).getD 0) z)
    refine congrArg _ (funext fun w => ?_)
    have : ∑ q ∈ univ.erase p, (if (ct, q, j) = (ct, p, j) then some w else coverOf C l V ct q j).getD 0 =
        ∑ q ∈ univ.erase p, (coverOf C l V ct q j).getD 0 :=
      sum_congr rfl fun q hq => by rw [if_neg fun e => ne_of_mem_erase hq (by cases e; rfl)]
    beta_reduce
    rw [g.sent m, coverOf_update hg r hh, ← add_sum_erase _ _ (mem_univ p), add_comm, sub_sub, this]
    simp only [if_true, Option.getD_some]
  · rw [both, mean_cell (pid, b, j)]
    refine mean_le _ fun U _ => ?_
    simp only [sdOf_cell hs hc, if_true, mean_const, mean_ind_eq, unif_apply, one_div]
    exact (congrArg _ card_Seed).le
theorem moves_try (g : Good C l) {i z} (h : l.Allows C T pick (.trySd pid b i z)) :
    Moves C key part l s t (.trySd pid b i z) (1 / 2 ^ 384) := fun G one => by
  simp only [stage, Nat.reduceLT, if_true, if_false, base, truth, map_pure, mean_lawWith_pure,
    lift_skip g h nofun nofun nofun nofun (holds_refl (by simp) s.toTruth)]
  let P (U : Sds Γ) (V : Covers Γ) : Prop := ∃ L ∈ l.layout pid, ∃ j, L.S j = i ∧ l.Has (.commit pid b j) ∧
    sdOf l U (coverOf C l V) pid b j = z ∧ ¬ l.Openable C pid b j
  have rare : both (fun U V => ind (P U V)) ≤ 1 / 2 ^ 384 := by
    by_cases e : ∃ U V, P U V
    · obtain ⟨_, _, L, hL, j, hj, hc, -, ho⟩ := e
      refine (both_le fun U V => ind_mono ?_).trans (guess_rare g hc ho z)
      rintro ⟨L', hL', j', hj', -, e, -⟩
      cases Option.mem_unique hL hL'; cases L.S.injective (hj.trans hj'.symm); exact e
    · push Not at e
      simp only [e, ind_false, both, mean_const, zero_le]
  refine le_trans ?_ (add_le_add_right rare _)
  simp only [both, ← mean_add]
  refine both_le fun U V => ?_
  by_cases e : P U V
  · exact (one _ _ _).trans (ind_pos e ▸ le_add_self)
  · refine le_trans (le_of_eq ?_) le_self_add
    simp only [P] at e
    simp only [lift, fill, Truth.flag, e, or_false]
end Pingo.Game.Replies
