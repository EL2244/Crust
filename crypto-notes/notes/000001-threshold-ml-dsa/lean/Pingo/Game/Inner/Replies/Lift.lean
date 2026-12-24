import Pingo.Game.Inner.Replies.Good
import Pingo.Game.Inner.Replies.Frame

/-! # Pingo: values, covers and pads under a new entry of the ledger -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {l : Ledger Γ} {T pick} {x : Inner Γ} {a : x.Ans}
  {U : Sds Γ} {V : Covers Γ} {v v' : Dig → Place Γ → Place Γ → Option Sd} {s s' : St Γ}

theorem Good.placed (g : Good C l) {ct j} (r : l.replied ct j ≠ none) : ∃ y, l.place ct = some y := by
  obtain ⟨u, r⟩ := has_reply.1 r
  obtain ⟨-, y, hy, -⟩ := g.reply ct j u r
  exact ⟨y, hy⟩
theorem sent_skip (g : Good C l) (h : l.Allows C T pick x) (hr : ∀ {c j v}, x ≠ .reply c j v) : Sent (⟨x, a⟩ :: l) = Sent l := by
  funext pid b j ct
  rw [Sent, Sent, replied_skip _ _ hr]
  refine propext (and_congr_left fun r => ?_)
  obtain ⟨y, hy⟩ := g.placed r
  rw [place_keep h hy, hy]
theorem coverOf_other (g : Good C l) (h : l.Allows C T pick x) (hr : ∀ {c j v}, x ≠ .reply c j v) {ct p j} (hg : .gate ct p j ≠ x) :
    coverOf C (⟨x, a⟩ :: l) V ct p j = coverOf C l V ct p j := by
  rw [coverOf, coverOf, got_skip hg, replied_skip _ _ hr]
  congr 2
  refine propext (and_congr_right fun r => ?_)
  obtain ⟨y, hy⟩ := g.placed r
  simp only [Hides, Option.mem_def, place_keep h hy, hy]
theorem sdOf_skip (g : Good C l) (h : l.Allows C T pick x) (hr : ∀ {c j v}, x ≠ .reply c j v) (hc : ∀ {p b j}, .commit p b j ≠ x) :
    sdOf (⟨x, a⟩ :: l) U v = sdOf l U v := by
  funext pid b j
  simp only [sdOf, sent_skip g h hr, replied_skip _ _ hr, has_cons, hc, false_or]
/-- The value reads only covers toward places that have replied, and the table only at its own cell. -/
theorem sdOf_congr {U U' : Sds Γ} {pid b j} (hU : U (pid, b, j) = U' (pid, b, j))
    (hv : ∀ c, l.replied c j ≠ none → ∀ p, v c p j = v' c p j) : sdOf l U v pid b j = sdOf l U' v' pid b j := by
  rw [sdOf, sdOf, hU]
  split_ifs with e
  · simp only [hv _ (epsilon_spec e).2]
  all_goals rfl
theorem padOf_skip (g : Good C l) (hc : ∀ {p b k j w}, x ≠ .cells p b k j w) (h : l.Allows C T pick x)
    (hn : Holds x s.toTruth s'.toTruth) : padOf key (⟨x, a⟩ :: l) s' = padOf key l s := by
  funext pid b j k
  rw [padOf, padOf, twist_skip _ _ _ _ hc]
  rcases e : l.twist pid b k j with _ | w
  · simp only [Option.elim]
  have := hn pid b k j
  rw [if_neg (by rintro rfl; exact h.1 (g.cells _ _ _ _ _ (twist_mem e)).1)] at this
  simp only [Option.elim, got_skip hc.symm]
  congr 2
  revert this; simp only [nonceOf]
  cases s'.att pid b k j <;> cases s.att pid b k j <;> simp
theorem lift_skip (g : Good C l) (h : l.Allows C T pick x) (hr : ∀ {c j v}, x ≠ .reply c j v) (hg : ∀ {c p j}, .gate c p j ≠ x)
    (hm : ∀ {p b j}, .commit p b j ≠ x) (hc : ∀ {p b k j w}, x ≠ .cells p b k j w) (hn : Holds x s.toTruth s'.toTruth) :
    lift C key (⟨x, a⟩ :: l) s' U V = fill s' (sdOf l U (coverOf C l V)) (padOf key l s) (coverOf C l V) := by
  have : coverOf C (⟨x, a⟩ :: l) V = coverOf C l V := by funext ct p j; exact coverOf_other g h hr hg
  rw [lift, this, sdOf_skip g h hr hm, padOf_skip g hc h hn]
theorem holds_refl (hx : ∀ {p b k j}, x ≠ .leaf p b k j) (s : Truth Γ) : Holds x s s := fun _ _ _ _ => by rw [if_neg hx]

/-- A new commitment. -/
theorem sdOf_commit (g : Good C l) {pid b j} (h : l.Allows C T pick (.commit pid b j)) (u : Sd) (a) :
    sdOf (⟨.commit pid b j, a⟩ :: l) (update U (pid, b, j) u) v =
      fun p b' j' => if (p, b', j') = (pid, b, j) then u else sdOf l U v p b' j' := by
  funext p b' j'
  simp only [sdOf, sent_skip g h nofun, replied_skip _ _ (x := .commit pid b j) nofun, has_cons]
  by_cases e : (p, b', j') = (pid, b, j)
  · cases e
    rw [if_neg fun ⟨_, m⟩ => h.1 (g.committed m)]; simp
  · have : Inner.commit p b' j' ≠ .commit pid b j := fun c => e (by cases c; rfl)
    simp only [this, false_or, if_neg e, update_of_ne e]
/-- A new gate. -/
theorem coverOf_gate (g : Good C l) {ct p j} (h : l.Allows C T pick (.gate ct p j)) (a) :
    coverOf C (⟨.gate ct p j, a⟩ :: l) V = fun c p' j' => if (c, p', j') = (ct, p, j) then some a.2 else coverOf C l V c p' j' := by
  funext c p' j'
  split_ifs with e
  · cases e; rw [coverOf, got_hit]; rfl
  · exact coverOf_other g h nofun fun c => e (by cases c; rfl)
theorem coverOf_update {ct p j} (hg : ¬ l.Has (.gate ct p j)) (r : l.replied ct j ≠ none) (hh : Hides C l ct p j) (u : Sd) :
    coverOf C l (update V (ct, j) (update (V (ct, j)) p u)) =
      fun c p' j' => if (c, p', j') = (ct, p, j) then some u else coverOf C l V c p' j' := by
  funext c p' j'
  split_ifs with e
  · cases e; simp [coverOf, got_eq_none.2 hg, r, hh]
  · have : update V (ct, j) (update (V (ct, j)) p u) (c, j') p' = V (c, j') p' := by
      by_cases e' : (c, j') = (ct, j)
      · cases e'; rw [update_self, update_of_ne fun c => e (by rw [c])]
      · rw [update_of_ne e']
    rw [coverOf, coverOf, this]
end Pingo.Game.Replies
