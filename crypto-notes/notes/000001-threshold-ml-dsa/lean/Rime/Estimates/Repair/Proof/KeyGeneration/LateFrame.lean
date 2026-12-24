import Rime.Estimates.Repair.Proof.KeyGeneration.LateTame
open Common
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {ok : Ora T ⊕ Cell G → Prop}
def Made (s : Box' T) : Prop := ∀ m, (s.made m).isSome → m < G.W.qRun
def Kept (s s' : Box' T) : Prop := s'.shown = s.shown ∧ s'.si = s.si ∧ s'.image = s.image ∧ (Made s → Made s')
def Plain : Op T → Bool
  | .pub _ | .deal .. | .image .. | .guessSi _ | .showSi _ | .opened _ | .dealt .. | .ident _ | .tries | .name .. | .request .. => false
  | _ => true
def HidOp : Op T → Bool | .dealt .. | .ident _ | .tries | .name .. | .request .. => true | _ => false
def EyeOp : Op T → Bool | .image .. | .guessSi _ | .showSi _ | .opened _ => true | _ => false
variable (hk : ∀ z, seedy z = false → imagy z = false → ok z) (C' : PieceSet G) (ld : Party G) (s : Box' T)
theorem kept_refl : Kept s s := ⟨rfl, rfl, rfl, id⟩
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
  have a2 := calm_kemOf hk; have a4 := calm_pairOf hk
  have a7 : Kept s s := kept_refl s
  cases x with
  | own i x => exact calm_own hk C' ld s i x
  | make m i pid mine => exact calm_make hk C' ld s m i pid mine
  | draw m V x => exact calm_draw hk C' ld s m V x
  | pub | deal | image | guessSi | showSi | opened | dealt | ident | tries | name | request => cases hx
  | _ =>
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_hid (hs : ∀ st m rest, Calm ok (fun _ => True) (hidAt C' 8 s st m rest)) (x : Op T)
    (hx : HidOp x) : Calm ok (fun r => Kept s r.2) (act C' ld 8 s x) := by
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := ok) s a)
  have a3 := calm_triesOf hk C'; have a5 := calm_keyOf C' s hs; have a6 := calm_ownF C' s hs; have a9 := calm_bothF C' s hs
  have a7 : Kept s s := kept_refl s
  have a8 := fun i k {γ : Type} (p : Prog _ _ γ) => tame_via (tame_serves hk C' s hs i k) p
  have b1 := fun pid i j => hs (.dealt pid i j); have b2 := fun sid C => hs (.piece sid C)
  cases x <;> first | cases hx | skip
  all_goals
    simp only [act, hash, read, ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
omit hk in
theorem calm_eye (hk0 : ∀ z, seedy z = false → ok z) (x : Op T) (hx : EyeOp x) :
    Calm ok (fun r => r.2.made = s.made ∧ r.2.shown = s.shown) (act C' ld 8 s x) := by
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := ok) s a)
  have a7 : s.made = s.made ∧ s.shown = s.shown := ⟨rfl, rfl⟩
  cases x <;> first | cases hx | skip
  all_goals
    simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk0 _ rfl) | exact tame_cell (hk0 _ rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
end Rime.Estimates.Repair.Still.Keygen.Shown
