import Rime.BoundSessions.Proof.KeyGeneration.EndRel
import Rime.Proof.KeyGeneration.EndPlain
open Common
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Late Twin Twin.of_calls Twin.«over» Twin.«then» TwinO TwinO.«over» TwinO.«then» calls twinO_discard twinO_fail twinO_ite twinO_pure twin_each twin_ite twin_pure twin_sample)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Ending
export Rime.Keygen.Ending (Kept kept merge sent_more)
end Rime.BoundSessions.Keygen.Ending
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (b : Box' T) (d : Dealt.State T)
theorem fail_bind {α β : Type} (f : α → Act T β) : (failure >>= f : Act T β) = failure := rfl
theorem own_twin (i x) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.own i x)) (act C' ld 13 b (.own i x)) := by
  cases x <;> simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left] <;>
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem make_twin (m i pid mine) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.make m i pid mine)) (act C' ld 13 b (.make m i pid mine)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem watch_twin (k) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.watch k)) (act C' ld 13 b (.watch k)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem draw_twin (m V x) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.draw m V x)) (act C' ld 13 b (.draw m V x)) := by
  cases x <;> simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left] <;>
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem deal_twin (m x) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.deal m x)) (act C' ld 13 b (.deal m x)) := by
  rcases propComplete (Late C' x) with e | e <;> rcases propComplete (x = .seed C' ∧ m ∉ b.shown.map (·.1)) with e' | e' <;>
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left, e] <;>
  simp only [e', if_true, if_false, pure_bind, Common.bind_assoc, bind_map_left] <;>
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem dealt_twin (m j rest) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.dealt m j rest)) (act C' ld 13 b (.dealt m j rest)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem ek_twin (m V) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.ek m V)) (act C' ld 13 b (.ek m V)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem dec_twin (m ct) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.dec m ct)) (act C' ld 13 b (.dec m ct)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem coinDig_twin  : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.coinDig)) (act C' ld 13 b (.coinDig)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem star_twin (ms) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.star ms)) (act C' ld 13 b (.star ms)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem toss_twin (V cs ds) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.toss V cs ds)) (act C' ld 13 b (.toss V cs ds)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem send_twin (a j V rest) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.send a j V rest)) (act C' ld 13 b (.send a j V rest)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem take_twin (j i V ct) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.take j i V ct)) (act C' ld 13 b (.take j i V ct)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩ | apply TwinO.over | split
theorem kid_twin (a) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.kid a)) (act C' ld 13 b (.kid a)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem ids_twin (a j) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.ids a j)) (act C' ld 13 b (.ids a j)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem lock_twin (a j V) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.lock a j V)) (act C' ld 13 b (.lock a j V)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
theorem close_twin (i gid k seed) : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) (.close i gid k seed)) (act C' ld 13 b (.close i gid k seed)) := by
  simp only [act, merge, drawOf, dealOf, starOf, kemOf, pairOf, kidOf, ownF, bothF, Nat.reduceLeDiff, if_true, if_false, pure_bind, Common.bind_assoc, fail_bind,
    lt_irrefl, false_and, decide_false, Bool.or_false, Common.map_bind, map_pure, bind_map_left]
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩) | exact kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩ | exact twinO_pure (kept _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sent_more b _ _ _⟩)
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
end Rime.BoundSessions.Keygen.Ending
