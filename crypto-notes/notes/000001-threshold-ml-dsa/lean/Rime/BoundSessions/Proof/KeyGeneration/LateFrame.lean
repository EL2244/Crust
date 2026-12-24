import Rime.BoundSessions.Proof.KeyGeneration.LateTame
import Rime.Proof.KeyGeneration.LateFrame
open Common
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shown
export Rime.Keygen.Shown (Kept kept_refl)
end Rime.BoundSessions.Keygen.Shown
noncomputable section
namespace Rime.BoundSessions.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {ok : Ora T ⊕ Cell G → Prop}
def Plain : Op T → Bool
  | .pub _ | .deal .. | .dealt .. | .tries | .image .. | .guessSi _ | .showSi _ | .opened _ => false
  | _ => true
variable (hk : ∀ z, seedy z = false → imagy z = false → ok z) (C' : PieceSet G) (ld : Party G) (s : Box' T)
include hk
theorem calm_own (i x) : Calm ok (fun r => Kept s r.2) (act C' ld 8 s (.own i x)) := by
  have h : ∀ s' : Box' T, Kept s s' → Calm ok (fun r : (Op.own (T := T) i x).Value × Box' T => Kept s r.2) ((·, s') <$> up (cell (.seed i x))) :=
    fun s' h => calm_map (calm_up (tame_cell (hk _ rfl rfl))) fun _ => h
  cases x <;> simp only [act, Common.bind_assoc, pure_bind] <;>
    first | exact h _ (kept_refl s) | exact calm_seq (calm_true (calm_must _)) fun _ => h _ (kept_refl s)
theorem calm_make (m i pid mine) : Calm ok (fun r => Kept s r.2) (act C' ld 8 s (.make m i pid mine)) := by
  refine calm_bind (calm_must _) fun _ h => calm_seq (calm_up (tame_sample _)) fun r => calm_seq (calm_drawOf hk _ _ _ _) fun k =>
    calm_pure ⟨rfl, rfl, rfl, fun u m' hm => ?_⟩
  by_cases e : m' = m
  · exact e ▸ h.2.1
  · exact u m' (by simpa [update_of_ne e] using hm)
theorem calm_draw (m V x) : Calm ok (fun r => Kept s r.2) (act C' ld 8 s (.draw m V x)) := by
  have h : ∀ s' : Box' T, Kept s s' → Calm ok (fun r : (Op.draw (T := T) m V x).Value × Box' T => Kept s r.2) ((·, s') <$> drawOf 8 s' m V x) :=
    fun s' h => calm_map (calm_drawOf hk _ _ _ _) fun _ => h
  cases x <;> simp only [act, Common.bind_assoc, pure_bind] <;>
    first | exact h _ (kept_refl s) | exact calm_seq (calm_true (calm_must _)) fun _ => h _ (kept_refl s) | exact calm_seq calm_fail fun _ => calm_fail | exact calm_bind (P := fun _ => False) calm_fail fun _ h => h.elim
theorem calm_plain (x : Op T) (hx : Plain x) : Calm ok (fun r => Kept s r.2) (act C' ld 8 s x) := by
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := ok) s a)
  have a2 := calm_kemOf hk; have a3 := calm_keyOf hk; have a4 := calm_pairOf hk; have a5 := calm_bothF hk; have a6 := calm_kidOf hk
  have a7 : Kept s s := kept_refl s
  have a8 := fun s i k {γ : Type} (p : Prog _ _ γ) => tame_via (tame_serves hk s i k) p
  cases x with
  | own i x => exact calm_own hk C' ld s i x
  | make m i pid mine => exact calm_make hk C' ld s m i pid mine
  | draw m V x => exact calm_draw hk C' ld s m V x
  | pub | deal | dealt | tries | image | guessSi | showSi | opened => cases hx
  | watch k =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | ek m V =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | dec m ct =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | coinDig =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | star ms =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | toss V cs ds =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | seen c =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | send a j V rest =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | take j i V ct =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | lock a j V =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | kid a =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | ids a j =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | vs a =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | guessKid a d =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | load i E k =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | close i gid k seed =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | name gid vs =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | request i l free x =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | quit =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
end Rime.BoundSessions.Keygen.Shown
