import Adaptive.GuessPick
import Adaptive.Controls
/-! The three picks are allowed, and the length of the third list. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Dist Skel.Q Classical
open E2E (Y upd)

theorem picks_len (l : List Nat) (k : Nat) : (picks l k).length = sets l.length k := by
  induction l generalizing k with
  | nil => simp [picks, sets]
  | cons a l ih => cases k with
    | zero => simp [picks, sets]
    | succ k => simp only [picks, List.length_append, List.length_map, ih, List.length_cons, sets]
theorem mem_picks {l b : List Nat} {k : Nat} : b ∈ picks l k ↔ b.Sublist l ∧ b.length ≤ k := by
  induction l generalizing k b with
  | nil => simp only [picks, List.mem_singleton, List.sublist_nil]; exact ⟨fun e => ⟨e, e ▸ Nat.zero_le _⟩, (·.1)⟩
  | cons a l ih => cases k with
    | zero =>
      simp only [picks, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      exact ⟨fun e => ⟨e ▸ List.nil_sublist _, e⟩, (·.2)⟩
    | succ k =>
      simp only [picks, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      refine ⟨fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) fun ⟨c, h, e⟩ => ⟨.inr ⟨c, e.symm, h.1⟩, e ▸ Nat.succ_le_succ h.2⟩, fun h => ?_⟩
      rcases h.1 with z | ⟨c, rfl, z⟩
      · exact .inl ⟨z, h.2⟩
      · exact .inr ⟨c, ⟨z, Nat.le_of_succ_le_succ h.2⟩, rfl⟩
theorem picks_nodup {l : List Nat} (h : l.Nodup) (k : Nat) : (picks l k).Nodup := by
  induction l generalizing k with
  | nil => simp [picks]
  | cons a l ih => cases k with
    | zero => simp [picks]
    | succ k =>
      have n := List.nodup_cons.1 h
      refine List.nodup_append.2 ⟨ih n.2 _, List.pairwise_map.2 ((ih n.2 k).imp fun ne e => ne (List.cons.inj e).2), fun x hx y hy e => ?_⟩
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      exact n.1 ((mem_picks.1 hx).1.subset (e ▸ List.mem_cons_self))
/-- **sets n f counts the subsets of at most f of n parties.** -/
theorem sets_count (n f : Nat) : ∃ L : List (List Nat), L.Nodup ∧ L.length = sets n f ∧ ∀ b, b ∈ L ↔ b.Sublist (List.range n) ∧ b.length ≤ f :=
  ⟨_, picks_nodup List.nodup_range f, by rw [picks_len, List.length_range], fun _ => mem_picks⟩
variable {W : Num → Com}
theorem families_len (D : List Num) : (families W D).length = (D.map fun d => sets (W d).N (W d).spare).foldr (· * ·) 1 := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    have k : ∀ (c : List Nat) (l : List (List Nat)), (l.flatMap fun b => (families W D).map fun β => upd β d (b ++ c)).length =
        l.length * (families W D).length := fun c l => by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]; omega
    rw [families, k, picks_len, List.length_range, ih]; rfl
theorem families_fit (h : ∀ d, (W d).Fit) (D : List Num) : ∀ β ∈ families W D, ∀ d, (β d).length ≤ (W d).f := by
  induction D with
  | nil => intro β m d; cases List.mem_singleton.1 m; exact (h d).2.2.2.2.1
  | cons e D ih =>
    intro β m d
    obtain ⟨b, m1, m⟩ := List.mem_flatMap.1 m
    obtain ⟨γ, m2, rfl⟩ := List.mem_map.1 m
    unfold upd; split
    · next z =>
      have a := (mem_picks.1 m1).2
      have := List.Nodup.length_le_of_subset ((List.nodup_range (n := (W e).N)).filter (· ∈ (W e).bad)) fun i z => of_decide_eq_true (List.mem_filter.1 z).2
      have := (h e).2.2.2.2.1
      rw [z, List.length_append]; unfold Com.spare at a; omega
    · exact ih γ m2 d
theorem covers {V : Num → Com} (h : ∀ d, (V d).bad.length ≤ (W d).f ∧ (W d).bad ⊆ (V d).bad) (D : List Num) : ∃ β ∈ families W D, ∀ d,
    if d ∈ D then ∀ i, i < (W d).N → (i ∈ β d ↔ i ∈ (V d).bad) else β d = (W d).bad := by
  induction D with
  | nil => exact ⟨_, List.mem_singleton.2 rfl, fun d => by simp⟩
  | cons e D ih =>
    obtain ⟨β, m, k⟩ := ih
    have n := List.Nodup.length_le_of_subset ((List.nodup_range (n := (W e).N)).filter (· ∈ (V e).bad)) fun i z => of_decide_eq_true (List.mem_filter.1 z).2
    have s := List.length_eq_countP_add_countP (fun i => decide (i ∈ (W e).bad)) (l := (List.range (W e).N).filter (· ∈ (V e).bad))
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter (p := fun i => decide (i ∈ (W e).bad)),
      List.filter_congr (p := fun i => decide (i ∈ (W e).bad) && decide (i ∈ (V e).bad)) (q := fun i => decide (i ∈ (W e).bad)) fun i _ =>
        by by_cases c : i ∈ (W e).bad <;> simp [c]; exact (h e).2 c] at s
    refine ⟨_, List.mem_flatMap.2 ⟨((List.range (W e).N).filter (· ∈ (V e).bad)).filter fun i => ¬ decide (i ∈ (W e).bad), mem_picks.2
      ⟨List.filter_sublist.trans List.filter_sublist, by have := (h e).1; unfold Com.spare; omega⟩, List.mem_map.2 ⟨β, m, rfl⟩⟩, fun d => ?_⟩
    by_cases z : d = e
    · subst z
      rw [if_pos List.mem_cons_self]
      intro i a
      by_cases c : i ∈ (W d).bad <;> simp [upd, a, c]
      exact (h d).2 c
    · have := k d
      simp only [upd, if_neg z, List.mem_cons, z, false_or]
      exact this
theorem within_ok {β : Sets} (h : ∀ d, (β d).length ≤ (W d).f) : (within β).Ok W :=
  ⟨fun _ m => List.mem_singleton.1 m ▸ h, fun α _ γ e => by
    simp only [within, Option.mem_def, Option.ite_none_right_eq_some] at e
    cases e.2; exact ⟨e.1, β, List.mem_singleton.2 rfl, fun _ => .rfl⟩⟩
theorem among_ok {L : List Sets} (h : ∀ β ∈ L, ∀ d, (β d).length ≤ (W d).f) : (among W L).Ok W :=
  ⟨h, fun α _ γ e => by
    obtain ⟨a, b⟩ := Option.ite_none_right_eq_some.1 e
    cases b; exact ⟨fun _ _ => id, a⟩⟩
/-- **If parties are corrupted in D only, each play is judged at its own sets.** -/
theorem free_ok (h : ∀ d, (W d).Fit) (D : List Num) : (free W D).Ok W := ⟨families_fit h D, fun α a γ e => by
  cases e
  obtain ⟨β, m, k⟩ := covers (V := fixed W α) (fun d => ⟨(a d).1, (a d).2.1⟩) D
  refine ⟨fun _ _ => id, β, m, fun p => ?_⟩
  have b := k p.1
  split at b
  · exact and_congr_right fun z => not_congr (b _ z).symm
  · next n => unfold Honest fixed; dsimp only; rw [b, (a p.1).2.2 n]⟩
/-- The first two picks ask nothing of the adversary. -/
theorem anywhere {C A α : Type} {R : Reg XQ Y} (T : Prog (Adaptive C) A α) (U : QP R (Adaptive C) A α) :
    T.Budget (outside fun _ => True) 0 ∧ U.Budget (outside fun _ => True) 0 0 := by
  rw [show outside (C := C) (fun _ => True) = fun _ => 0 from funext fun c => by cases c <;> simp [outside]]
  exact ⟨by induction T <;> simp_all [Prog.Budget], by induction U <;> simp_all [QP.Budget]⟩
end Threshold.Moulin.Guess
