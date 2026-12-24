import Refine.MoulinHelpedSealed.Proof.WrapperEnds
/-! # The wrapper: the outer tests on a reply -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.HelpedLayer (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}

namespace Fixed
variable {F : Fixed G V} {key : KeyInfo} {v : Vals} {a : Proc G} {H : Here G} {pl : Place G} {s : sealed.party.Prepare prepare.Either} {y : Bytes}
/-- The parties that tag, in a row, and the reading for a reply with the inner part inner. -/
abbrev row (a : Proc G) : List (Party G) := (taggers a.t a.depth).sort (· ≤ ·)
abbrev readingFor (F : Fixed G V) (a : Proc G) (inner : Bytes) : HelpedLayer.Reading G := F.reading [] (fun _ => []) (fun _ _ => (unframe inner).2) (row a)
theorem due_length : ((F.dueAt a).elim [] List.ofFn).length = if a.depth ≤ 1 then 0 else 48 := by unfold dueAt; split <;> simp
theorem fails_short (h : F.Beside key v a H pl) (armed) (c : y.length < 64 * (row a).length + if a.depth ≤ 1 then 0 else 48) :
    F.takes armed a (.reply y) = some (.nothing, { a with live := false }) := by
  simp only [takes, Proc.reads, h.stands.2.1, Bool.false_eq_true, if_false, if_pos c, runs_pure, h.drop]
theorem begin_bad {u} {list : Listing G} (b : list F.i ≠ F.point (.hash (.part []))) :
    F.runs (a.begin F.i F.D F.store.1 u list) = some (.nothing, { a with live := false }) := by
  unfold Proc.begin; rw [runs_bind]; exact (congrArg F.runs (if_pos (.inl b))).trans rfl
theorem reply_bad {r h t sum} {list : Listing G} {own} (b : list F.i ≠ F.point (.hash (.part own)) ∨ 2 ≤ a.depth ∧ sum ≠ F.dueAt a) :
    F.runs (a.reply F.i F.D F.store.1 r h t sum list own) = some (.nothing, { a with live := false }) := by
  unfold Proc.reply; dsimp only; rw [runs_bind]
  by_cases c : list F.i ≠ F.point (.hash (.part own))
  · exact (congrArg F.runs (if_pos c)).trans rfl
  obtain ⟨d, e⟩ := b.resolve_left c
  refine (congrArg F.runs (if_neg c)).trans ?_
  rw [if_neg (show ¬ a.depth = 1 by omega), runs_bind]
  refine (congrArg F.runs (if_pos (.inl ?_))).trans rfl
  cases sum with
  | none => exact Bool.false_ne_true
  | some x =>
    rw [dueAt, if_neg (by omega)] at e
    show ¬ F.asks (.due ..) = true
    rw [asks_due]; simpa using e
theorem fails_long (h : F.Beside key v a H pl) (armed) {m n : ℕ} (hm : m = if a.depth ≤ 1 then 0 else 48) (c : ¬ y.length < 64 * (row a).length + m)
    (hn : n = y.length - 64 * (row a).length - m)
    (bad : ((List.range (row a).length).map (block 64 (y.drop (n + m)))).getD ((row a).idxOf F.i) 0 ≠
        F.point (.hash (.part ((unframe (y.take n)).2 ++ (y.drop n).take m))) ∨
      (if m = 0 then none else some (block 48 ((y.drop n).take m) 0)) ≠ F.dueAt a) :
    F.takes armed a (.reply y) = some (.nothing, { a with live := false }) := by
  have sd := h.stands
  simp only [takes, Proc.reads, sd.2.1, Bool.false_eq_true, if_false, ← hm, if_neg c, ← hn]
  by_cases z : a.depth = 0
  · have m0 : m = 0 := by rw [hm, if_pos (by omega)]
    rw [if_pos z, runs_pure]
    split
    · next u _ e =>
      have bad' := bad.resolve_right (by rw [if_pos m0, due_none.2 (by omega)]; simp)
      rw [e, show (y.drop n).take m = [] by rw [m0]; rfl] at bad'
      simp only [Proc.take, h.live, not_true_eq_false, if_false, if_pos z]
      exact begin_bad bad'
    · exact h.drop armed
  · rw [if_neg z, runs_ite]
    simp only [runs_bind, runs_pure]
    split <;> split
    rotate_left
    · exact h.drop armed
    rotate_left
    · exact h.drop armed
    all_goals
      simp only [Proc.take, h.live, not_true_eq_false, if_false, (sd.2.2.2.2.1 z).1, if_true]
      refine reply_bad (bad.imp id fun b => ⟨?_, b⟩)
      by_contra u
      exact b (by rw [if_pos (by rw [hm, if_pos (by omega)]), due_none.2 (by omega)])
/-- A reply passes the outer tests on both sides, or fails them on both. -/
theorem outer {keys : Party G → Dig} (h : F.Beside key v a H pl) (armed) (hy : y.length < 2 ^ 60) (me : F.i ∈ row a) :
    (∃ inner r, F.Passes a y inner r ∧ r ≠ [] ∧ Tested (F.readingFor a inner) F.i keys F.store.2.2 (F.dueAt a) y (.inr (inner, r.flatMap List.ofFn))) ∨
    F.takes armed a (.reply y) = some (.nothing, { a with live := false }) ∧
      ∃ inner u, Tested (F.readingFor a inner) F.i keys F.store.2.2 (F.dueAt a) y (.inl u) ∧ heard F.N u = .nothing := by
  obtain ⟨m, hm⟩ : ∃ m, m = if a.depth ≤ 1 then 0 else 48 := ⟨_, rfl⟩
  by_cases c : y.length < 64 * (row a).length + m
  · exact .inr ⟨fails_short h armed (hm ▸ c), [], _, .short (by rw [due_length, ← hm]; exact c), rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = y.length - 64 * (row a).length - m := ⟨_, rfl⟩
  let r : List Dig := (List.range (row a).length).map (block 64 (y.drop (n + m)))
  let sum : Option Mark := if m = 0 then none else some (block 48 ((y.drop n).take m) 0)
  have ls : ((y.drop n).take m).length = m := by rw [List.length_take, List.length_drop]; omega
  have es : sum.elim [] List.ofFn = (y.drop n).take m := by
    by_cases z : m = 0
    · simp only [sum, if_pos z]; rw [z]; rfl
    · have : m = 48 := by rw [hm] at z ⊢; split_ifs at z ⊢ <;> omega
      simp only [sum, if_neg z]; exact ofFn_block (ls.trans this)
  have er : r.flatMap List.ofFn = y.drop (n + m) := by
    rw [List.flatMap_map]; exact blocks_flat _ _ (by rw [List.length_drop]; omega)
  have wh : y = y.take n ++ (y.drop n).take m ++ r.flatMap List.ofFn := by
    rw [er, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have el : ((row a).flatMap fun j => List.ofFn (r.getD ((row a).idxOf j) 0)) = r.flatMap List.ofFn := by
    rw [flat_places (Finset.sort_nodup ..) fun p => List.ofFn (r.getD p 0), List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    rw [List.getD_eq_getElem _ _ (by simpa [r] using hp)]; simp [r]
  have W : Wrapped (F.readingFor a (y.take n)) y (y.take n) 0 0 sum fun j => r.getD ((row a).idxOf j) 0 := ⟨by rw [es]; exact el ▸ wh, rfl⟩
  have T := Tested.long (i := F.i) (keys := keys) (hedge := F.store.2.2) (due := F.dueAt a) W (by
    by_cases z : a.depth ≤ 1
    · rw [due_none.2 z]; simp only [sum, hm, if_pos z, if_true]
    · simp only [sum, hm, dueAt, if_neg z]; rfl)
  rw [read_part (by
    have : (unframe (y.take n)).2.length ≤ y.length := by simp only [unframe, List.length_drop, List.length_take]; omega
    omega), es] at T
  split_ifs at T with b1 b2
  · exact .inr ⟨fails_long h armed hm c hn (.inl b1), _, _, T, rfl⟩
  · exact .inr ⟨fails_long h armed hm c hn (.inr b2), _, _, T, rfl⟩
  · have e := not_not.1 b2
    refine .inl ⟨y.take n, r, ⟨by rw [← e, es]; exact wh, by simp [r], by rw [← e, es]; exact not_not.1 b1⟩, fun u => ?_, el ▸ T⟩
    have : (row a).length = 0 := by simpa [r] using congrArg List.length u
    rw [List.length_eq_zero_iff.1 this] at me; cases me
end Fixed
end Refine.MoulinHelpedSealed
