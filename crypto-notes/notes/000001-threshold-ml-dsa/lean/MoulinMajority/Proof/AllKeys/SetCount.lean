import MoulinMajority.Proof.AllKeys.SetLayer
import MoulinMajority.Proof.Reduction.SetAll
open Common.Hop Shared.Gauss Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys.SetMany
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover read eCell Good)
open Moulin.Proof.Chain.SetAt (blank)
open Shared.Gauss.Core.Anew (asks)
variable (C : Caps)

def leftAll (l : List Kept) : ℕ := (C.opens - total l) * 34 + 7
theorem calls_apart {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
    (pk mus m σ) : Law.Calls c (apart H pk mus m σ) 7 :=
  calls_add (n := 4) (m := 3) (calls_add (n := 3) (m := 1) (Core.calls_recompute h ..) fun ⟨_, _, _⟩ =>
    calls_add (m := 0) (h _) fun _ => calls_pure _) fun _ => calls_add (n := 2) (m := 1) (Chain.calls_digest h ..) fun _ =>
      calls_add (m := 0) (Core.calls_map _ (h _)) fun _ => calls_pure _
theorem calls_ending (o : Box.Output) (σ : Store) : Law.Calls (fun _ => true) (ending o σ) 7 := by
  unfold ending
  rcases o with ⟨_ | ⟨i, m, s⟩, gs⟩ <;> dsimp only
  · exact calls_add (n := 7) (m := 0) (calls_pure _) fun _ => calls_pure _
  · split
    · exact calls_add (n := 7) (m := 0) (calls_apart (Chain.calls_read _) ..) fun _ => calls_pure _
    · exact calls_add (n := 7) (m := 0) (calls_pure _) fun _ => calls_pure _
theorem host_counts (x : Ask) (l : List Kept) (hx : ¬ x.isOra) : ∃ c, Law.Calls asks (hostAll C x l) c ∧
    c ≤ leftAll C l ∧ Leaves (fun y => leftAll C y.2 + c ≤ leftAll C l) (hostAll C x l) := by
  cases x with
  | f y => exact (hx rfl).elim
  | join cls rho A s =>
    refine ⟨0, trivial, Nat.zero_le _, ?_⟩
    simp only [hostAll]
    split_ifs
    · show leftAll C (l ++ [_]) + 0 ≤ leftAll C l
      simp only [leftAll, total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_nil]
      omega
    · exact le_rfl
  | use i u =>
    cases h : l[i]? with
    | none =>
      simp only [hostAll, h]
      exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    | some k =>
      obtain ⟨c, a, b, d⟩ := Reduction.SetAt.tries_counts (share C l i) k.s k.cls.row k.pk k.T u k.tries
      have e := total_at h
      simp only [hostAll, h]
      refine ⟨c, Law.calls_map.2 a, ?_, leaves_bind d fun y hy => ?_⟩
      · simp only [leftAll, share, others] at b e ⊢; omega
      · rcases y with _ | y
        · show leftAll C l + c ≤ leftAll C l
          simp only [leftAll, share, others, Option.elim] at hy e ⊢; omega
        · show leftAll C (l.set i { k with tries := y.2 }) + c ≤ leftAll C l
          have e' := total_set { k with tries := y.2 } h
          simp only [leftAll, share, others, Option.elim] at hy e e' ⊢; omega
theorem close_counts (o : Box.Output) (l : List Kept) : Law.Calls asks (closeAll o l) (leftAll C l) :=
  Law.calls_mono (calls_via (k := 1) (calls_ending o (l, blank)) Chain.SetAt.asks_one) (Nat.le_add_left ..)
end MoulinMajority.AllKeys.SetMany
