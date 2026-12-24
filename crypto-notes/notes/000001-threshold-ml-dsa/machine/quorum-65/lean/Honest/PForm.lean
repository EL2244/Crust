import Honest.PBase
/-! Form and Own. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
attribute [local irreducible] Par.task Par.lay Par.opening Par.gives Par.pDeal
theorem own {r : Nat} (hr : r < 17) {i : Id} {L : Lst} (e : R.lst r = some L) (hi : i ∈ L.snd) :
    ((cs R A ω key sd).getD r .nil).ents i = (R.sendP (vw ω i) i ((tr R A ω key sd i).take r)).ent := by
  have lt := last_take R A ω key sd hr
  rw [com_at R A ω key sd hr]
  simp only [com, lt.1, lt.2, e, if_pos hi]
  rw [msg_at H hr, if_pos (lst_snd H.pk e hi)]
omit H in
theorem tab_len {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
omit H in
theorem c8 (e : EP) : (coords XP e).length = 12 := (tab_len _ _).trans spec_fields.1.1
omit H in
theorem c16 (e : EQ) : (coords XQ e).length = 32 := (tab_len _ _).trans spec_fields.2.1.1
omit H in
theorem chalIx_len (i : Id) (c : List Common) (a b : Nat → FP) (u : Nat → Fq) :
    (R.gateP i c a b u).Len (if i ∈ R.S then (84, 32) else (36, 0)) := by
  unfold Par.gateP Vec.Len
  by_cases h : i ∈ R.S <;> simp only [h, if_true, if_false, List.length_append, c8, c16, List.length_nil, and_self]
omit H in
theorem ent_len {r : Nat} {L : Lst} (e : R.lstP r = some L) {i : Id} (hi : i ∈ L.snd) (c : List Common) (a b : Nat → FP) (u : Nat → Fq) :
    (entOf R c r i a b u).Len (L.len i) := by
  have z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
  unfold Par.lstP at e
  unfold entOf
  repeat' split at e
  all_goals first | cases e | skip
  · subst r; simp only [Nat.reduceEqDiff, if_false, ite_self]; exact z
  · subst r; simp only [Nat.reduceEqDiff, if_false, ite_self]; exact z
  · subst r; simp only [Nat.reduceEqDiff, if_false, if_true, show ¬ i ∉ R.D from fun x => x hi]
    exact ⟨by simp only [List.length_append, tab_len], tab_len _ _⟩
  · rename_i x
    rcases x with rfl | rfl <;> simp only [Nat.reduceEqDiff, if_false, if_true, show ¬ i ∉ R.D from fun x => x hi] <;>
      exact ⟨tab_len _ _, rfl⟩
  · subst r; simp only [if_true]; exact chalIx_len ..
  · subst r; simp only [Nat.reduceEqDiff, if_false, ite_self]; exact z
omit H in
theorem wpubs_len (c : List Common) (h : List Msgs) : (wpubs R A c h).length = 1536 * R.K := by
  unfold wpubs
  generalize R.K = K
  induction K with
  | zero => rfl
  | succ K ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, tab_len]; omega
theorem form {r : Nat} (hr : r < 17) {j : Id} (hj : j ∈ R.places) : R.FormP j r ((tr R A ω key sd j).getD r .nil) := by
  have lt := last_take R A ω key sd hr
  have k := H.pk
  rw [rep_at R A ω key sd hr]
  refine ⟨?_, ?_, fun L e i hi => ?_, ?_, ?_⟩
  · rw [com_at R A ω key sd hr]; simp only [com, lt.1]; exact ⟨tab_len _ _, tab_len _ _⟩
  · rw [com_at R A ω key sd hr]; simp only [com, lt.1, k, _root_.not_true, if_false]
    by_cases c0 : r = 0
    · subst c0; exact H.w0
    by_cases c1 : r = 1
    · subst c1; exact H.w1
    rw [if_neg (show ¬ r ≤ 1 by omega)]
    split
    · exact ⟨‹_›, (wpubs_len _ _).trans (by rw [(K_eq H.ok k).1])⟩
    split
    · exact ⟨‹_›, tab_len _ _⟩
    · rename_i c5 c9
      show r ∉ [0, 1, 5, 9]
      simp [c0, c1, c5, c9]
  · show (((cs R A ω key sd).getD r .nil).ents i).Len _
    rw [own H hr e hi, send_ent, List.length_take, ((lens R A ω key sd).2.2 i).1, show min r 17 = r by omega]
    exact ent_len (lst_eq k r ▸ e) hi _ _ _ _
  · simp only [prv, lt.1, k, _root_.not_true, if_false, Par.gLen]
    by_cases c : r = 0
    · subst c; simp only [if_true, sums, List.length_map]
    · rw [if_neg c, if_neg (show ¬ r + 2 = 2 by omega)]; simp only [back, List.length_map]
  · simp only [prv, lt.1, k, _root_.not_true, if_false, Par.gLen]
    by_cases c : r = 0
    · subst c; simp only [if_true, sums, List.length_map, Vec.Len, and_self]
    · rw [if_neg c, if_neg (show ¬ r + 2 = 2 by omega)]
      by_cases s : j ∈ R.S
      · simp only [s, if_true, back, List.length_map, Vec.Len, List.length_nil, and_self]
      · simp only [s, if_false]; exact ⟨rfl, rfl⟩
end E2E.Hon.P
