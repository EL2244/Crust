import Moulin.Proof.Majority.Roster.OpenCover
import Moulin.Proof.Majority.Sure.Plan
open MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Common (onBelow Nothing)
open Common.Hop (calls_add)
open MoulinUnaided.Whole.KeyStore (none_run none_bind)
variable {G : Setup} {ι Y α : Type} {c : (Ask G × Option ι) ⊕ Empty → Bool} {w : ℕ}

theorem pass_calls {x : Ask G} {n : Option ι} (h : (c (.inl (x, n))).toNat ≤ w) : Law.Calls c (pass x n) w := ⟨h, fun _ => trivial⟩
theorem five_calls (hl : (c (.inl (look, none))).toNat ≤ w) (ht : ∀ d y, (c (.inl (turn d y, none))).toNat ≤ w) (d y z) :
    Law.Calls c (five (ι := ι) d y z) (w + (w + w)) := by
  refine calls_add (pass_calls hl) fun v => ?_
  dsimp only
  split
  · split_ifs
    · exact fun _ _ => trivial
    · exact calls_add (pass_calls (ht ..)) fun m => Law.calls_map.2 (pass_calls (ht ..))
    · exact calls_add (pass_calls (ht ..)) fun m => trivial
  · exact Law.calls_map.2 (Law.calls_mono (pass_calls (ht ..)) (Nat.le_add_right ..))
theorem host_calls (hl : (c (.inl (look, none))).toNat ≤ w) (ht : ∀ d y, (c (.inl (turn d y, none))).toNat ≤ w)
    (x : Ask G × Option ι) (hx : (c (.inl x)).toNat ≤ w) (z) : Law.Calls c (host x z) (w + (w + w)) := by
  have one {β} {f : Reply x.1 → β} : Law.Calls c (f <$> pass x.1 x.2) (w + (w + w)) :=
    Law.calls_map.2 (Law.calls_mono (pass_calls hx) (Nat.le_add_right ..))
  obtain ⟨⟨y, h⟩ | _ | _, n⟩ := x
  · cases y
    case turn d y =>
      have two {p} (h : Law.Calls c p (w + (w + w))) : Law.Calls c (if (z.2 d).isSome then
          (pure (((none, none), []), z) : Below G ι (Reply (turn d y) × _)) else p) (w + (w + w)) := by
        split_ifs
        exacts [trivial, h]
      cases y
      case four y => exact two (five_calls hl ht ..)
      all_goals exact two one
    all_goals exact one
  all_goals exact one
theorem passing : Passing := fun G ι Y α => by
  refine ⟨⟨fun _ x => pass x.1 x.2, fun s x hx => ?_, fun _ x n hx => ?_⟩, ⟨fun _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun Hides B h y => ?_⟩
  · obtain ⟨⟨y, _⟩ | _ | _, _⟩ := x <;> try cases hx
    cases y <;> first | rfl | cases hx
  · exact ⟨hx, le_rfl, fun _ => trivial⟩
  · exact Law.spends_of_calls (host_calls (c := Sum.elim (Ask.isOra ·.1) fun _ => true) (w := 0) le_rfl (fun _ _ => le_rfl) x
      (congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le s) le_rfl fun _ _ _ => trivial
  · exact Law.spends_of_calls (host_calls (c := onBelow (!Ask.isOra ·.1)) (w := 1) (Bool.toNat_le _) (fun _ _ => Bool.toNat_le _) x
      (Bool.toNat_le _) s) le_rfl fun _ _ _ => trivial
  · refine none_run (defer G ι Y α) (fun _ => trivial) (fun y s => ?_) (fun _ _ => trivial) y
    have := h y
    generalize B y = p at this
    induction p generalizing s with
    | ret b => trivial
    | draw q k ih => exact fun b m => ih b s (this b m)
    | ask x k ih =>
      exact none_bind (host_calls (c := onBelow (Moulin.Proof.Half.bare Hides)) (w := 0) le_rfl (fun _ _ => le_rfl) x this.1 s) fun r =>
        ih r.1 r.2 (Law.calls_mono (this.2 r.1) (Nat.sub_le ..))
end MoulinUnaided.Whole.StrongWin
