import Common.Hops.Proof.LawVia
import Rime.Estimates.Proof.Box.BuiltLeaf
import Rime.Estimates.Proof.Box.End
open Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {α : Type} {c : Bytes → Bool}
theorem eight_small {s : Cover} {k : Kept} (h : Eight s k) : {y | k.set y ≠ none}.encard ≤ {y | s y ≠ none}.encard + 8 := by
  obtain ⟨y, h⟩ := h
  refine (Set.encard_le_encard (t := {y | s y ≠ none} ∪ Set.range y) fun x hx => h x hx).trans
    ((Set.encard_union_le ..).trans (add_le_add le_rfl ?_))
  rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
theorem adds_small {s : Cover} {ok : Prop} {k : Kept} (h : Adds s ok k) :
    {y | k.set y ≠ none}.encard ≤ {y | s y ≠ none}.encard + 1 := by
  refine (Set.encard_le_encard (t := {y | s y ≠ none} ∪ {k.pick.elim [] (·.point)}) fun x hx => (h x hx).imp_right ?_).trans
    ((Set.encard_union_le ..).trans (add_le_add le_rfl (Set.encard_singleton _).le))
  rintro ⟨-, p, e, rfl, -⟩
  rw [Option.mem_def.1 e]; rfl
theorem answer_small (F : Frame) (m : Mode) (b : ℕ) (h : ∀ A g star key a ok (s : Cover), Leaves (fun r => ∀ k ∈ r,
      {y | Kept.set k y ≠ none}.encard ≤ {y | s y ≠ none}.encard + b) (attempt F A g star key a m ok s))
    (x : Call F.t) (s : State) (hs : Small F b s) : Leaves (fun r => Small F b r.2) (answer F m x s) := by
  obtain ⟨rho, A, g, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y => exact leaves_map _ fun _ => hs
  | deal rest => cases dealt <;> exact hs
  | draw a =>
    cases dealt with
    | none => exact hs
    | some d =>
      simp only [answer]
      refine leaves_ite (fun e => leaves_any _ fun cs => leaves_bind (h A g d.1 d.2 a _ set) fun r u => ?_) fun _ => hs
      cases r with
      | none => exact hs
      | some k =>
        refine ⟨hs.1, (u k rfl).trans ?_, ?_⟩
        · refine (add_le_add hs.2.1 le_rfl).trans (le_of_eq ?_)
          simp only [List.length_append, List.length_singleton]; push_cast; ring
        · simp only [List.length_append, List.length_singleton]; exact e.2.1
  | peek n i =>
    simp only [answer]
    cases atts[n]? with
    | none => exact hs
    | some a =>
      by_cases e : a.pick.isSome ∧ i < a.coins.length
      · simp only [eq_true e, if_true]; simpa only [Small, Leaves, pure, List.length_set] using hs
      · simp only [eq_false e, if_false]; exact hs
theorem answer_calls (F : Frame) (how : Write) (x : Call F.t) (s : State) (hx : ¬ x.isOra) :
    Law.Calls c (answer F (.loop how) x s) (how.cost false + 8 + (9 + how.cost true) * F.tries) := by
  obtain ⟨rho, A, g, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y => exact (hx rfl).elim
  | deal rest => trivial
  | peek n i => trivial
  | draw a =>
    cases dealt with
    | none => trivial
    | some d =>
      simp only [answer]
      exact calls_if (fun _ _ => calls_map _ (calls_attempt F A g d.1 d.2 a how _ set)) trivial
section Hash
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
include h
theorem calls_recompute (k m y) : Law.Calls c (recompute H k m y) 3 :=
  calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (h _) fun _ => calls_add (m := 0) (h _) fun _ => trivial)
    fun _ => calls_add (m := 0) (h _) fun _ => trivial
theorem calls_pointOf (k m y) : Law.Calls c (pointOf H k m y) 7 := by
  unfold pointOf; cases Strong.sigDecode y
  · trivial
  · exact calls_add (n := 4) (m := 3) (calls_add (n := 3) (m := 1) (calls_recompute h ..) fun ⟨_, _, _⟩ =>
      calls_add (m := 0) (h _) fun _ => trivial) fun _ => calls_add (m := 0) (calls_recompute h ..) fun _ => trivial
end Hash
theorem calls_ending (w o) (s : State) : Law.Calls c (ending w o s) 7 := by
  unfold ending; cases s.dealt
  · trivial
  · exact calls_map _ (calls_pointOf (calls_read _ _) ..)
theorem calls_through {Q' : Type} {R' : Q' → Type} {p : P α} {n : ℕ} (r : Bytes → Prog Q' R' Out)
    (hr : ∀ y, Law.Calls (fun _ => true) (r y) 1) (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (p.via r) n :=
  Law.calls_mono (calls_via (k := 1) h hr) (by omega)
theorem plain_read (g s y) : Law.Plain (fun _ => true) (read g s y) 1 := by
  have one : Law.Plain (fun _ => true) (call y : P Out) 1 := ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  unfold read base; cases s y
  · cases g
    · exact one
    · dsimp only [Option.elim]; split_ifs
      · trivial
      · exact one
  · trivial
theorem weigh_upper {k : ℕ} (g s y) : Weigh (fun _ => true) k (upper (read g s y)) k := by
  have one : Weigh (fun _ => true) k (upper (call y : P Out)) k := ⟨rfl, le_rfl, fun _ => trivial⟩
  unfold read base; cases s y
  · cases g
    · exact one
    · dsimp only [Option.elim]; split_ifs
      · trivial
      · exact one
  · trivial
theorem small_start (F : Frame) (b rho A star) : Small F b ⟨rho, A, none, star, none, false, [], fun _ => none⟩ :=
  ⟨rfl, by simp, Nat.zero_le _⟩
theorem profiles : Profiles := by
  intro F w
  refine ⟨⟨fun s x h => ?_, fun t x k h => ?_⟩, ⟨fun i _ _ _ _ => small_start .., fun x s h hs => ?_, fun a s _ => ?_⟩,
    ⟨fun s x h => ?_, fun t x k h => ?_⟩, ⟨fun i _ _ _ _ => small_start .., fun x s h hs => ?_, fun a s _ => ?_⟩⟩
  · cases x <;> first | exact Hop.via_map .. | cases h
  · cases x <;> first | exact weigh_plain (plain_read ..) | cases h
  · refine spends_of (calls_through _ (fun _ => calls_one _) (Law.calls_mono (answer_calls F .kept x s h) ?_))
      (leaves_via _ (answer_small F _ 8 (fun A g star key a ok s => leaves_mono (attempt_kept F A g star key a ok s)
        fun _ u k hk => eight_small (u k hk)) x s hs))
    simp only [Write.cost]; omega
  · exact calls_through _ (fun _ => calls_one _) (Law.calls_mono (calls_ending ..) (by omega))
  · cases x <;> first | exact Hop.via_map .. | cases h
  · cases x <;> first | exact weigh_upper .. | cases h
  · refine spends_of (calls_through _ (fun _ => calls_one _) (Law.calls_mono (answer_calls F .called x s h) ?_))
      (leaves_via _ (answer_small F _ 1 (fun A g star key a ok s => leaves_mono (attempt_called F A g star key a ok s)
        fun _ u k hk => adds_small (u k hk)) x s hs))
    simp only [Write.cost]; omega
  · refine calls_through _ (fun _ => calls_one _) ?_
    split
    · exact calls_map _ (Law.calls_mono (calls_recompute (calls_read _ _) ..) (by omega))
    · trivial
end Rime.Estimates.Rest.Core
