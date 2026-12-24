import Rime.BoundSessions.Proof.KeyGeneration.CountBox
import Rime.BoundSessions.Proof.KeyGeneration.LateSeedTop
import Rime.Proof.KeyGeneration.LateSi
open Common
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' images unmask)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shown
export Rime.Keygen.Shown (Face Fair Own Side Spot Still Tame any lawAt side_not_own tame_bind tame_mono)
end Rime.BoundSessions.Keygen.Shown
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read xor)
end Rime.BoundSessions.Wide
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G)
def locSi : (z : Ora T ⊕ Cell G) → Spot (Below T) Seed Unit (Face (G := G)) z
  | .inl (.h (.image V j x)) => if j = ld then ⟨.inr (.base x (V, j)), id⟩ else ⟨.inl (.inl (.h (.image V j x))), id⟩
  | .inr .si => ⟨.inr (.name ()), id⟩
  | .inr (.image V j) => if j = ld then ⟨.inr (.own () (V, j)), id⟩ else ⟨.inl (.inr (.image V j)), id⟩
  | z => ⟨.inl z, id⟩
def backSi : (Ora T ⊕ Cell G) ⊕ Hop.Keyed.Cell Seed Unit (Dig × Party G) → Ora T ⊕ Cell G
  | .inl z => z
  | .inr (.base x (V, j)) => .inl (.h (.image V j x))
  | .inr (.name _) => .inr .si
  | .inr (.own _ (V, j)) => .inr (.image V j)
theorem imagy_cases {P : Ora T ⊕ Cell G → Prop} (a : ∀ z, imagy z = false → P z) (b : ∀ V j x, P (.inl (.h (.image V j x))))
    (c : P (.inr .si)) (d : ∀ V j, P (.inr (.image V j))) (z) : P z := by
  rcases z with (x | _ | _ | _) | y
  · cases x <;> first | exact b .. | exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · cases y <;> first | exact c | exact d .. | exact a _ rfl
theorem loc_plain {z : Ora T ⊕ Cell G} (h : imagy z = false) : locSi ld z = ⟨.inl z, id⟩ := by
  rcases z with (x | _ | _ | _) | c
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  · cases c <;> first | rfl | cases h
theorem side_plain {z : Ora T ⊕ Cell G} (h : imagy z = false) : Side (locSi ld) z := by unfold Side; rw [loc_plain ld h]
theorem fair_si : Fair (locSi (T := T) ld) (laws Ora.law Cell.law) (fun _ => unif _) where
  inj := LeftInverse.injective (g := backSi) fun z => by
    induction z using imagy_cases with
    | a z h => simp only [loc_plain ld h]; rfl
    | c => rfl
    | _ => simp only [locSi]; split_ifs <;> rfl
  law z := by
    show lawAt _ _ (locSi ld z) = _
    induction z using imagy_cases with
    | a z h => rw [loc_plain ld h]; exact PMF.map_id _
    | c => exact PMF.map_id _
    | _ => simp only [locSi]; split_ifs <;> exact PMF.map_id _
def faced : Ora T ⊕ Cell G → Bool | .inr (.image ..) => true | _ => false
theorem not_own {z : Ora T ⊕ Cell G} (h : faced z = false) : ¬ Own (locSi ld) z := by
  induction z using imagy_cases with
  | a z ha => exact side_not_own _ (side_plain ld ha)
  | b V j x => unfold Own; simp only [locSi]; split_ifs <;> simp
  | c => simp [Own, locSi]
  | d => cases h
theorem faced_plain {z : Ora T ⊕ Cell G} (h : imagy z = false) : faced z = false := by
  induction z using imagy_cases with
  | d => cases h
  | b | c => rfl
  | a z h =>
    rcases z with _ | y
    · rfl
    · cases y <;> first | rfl | cases h
variable (s : Box' T)
def imageCell (V : Dig) (ims : List (Vec 6 Fq)) : Act T ((Dig × List Wide) × Box' T) := do
  must (s.image = none ∧ ims.length = (dealtBy ld).length); let E ← got (← got s.piece); let A := (← got s.seen).2.2.2
  discard (starOf s ld); let o ← up (cell (.image V ld))
  let r := (o.1, List.zipWith Wide.xor (images C' ld ims (Common.image A E.2)) (List.ofFn o.2))
  pure (r, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') (Common.image A E.2), r) })
def readCell (V : Dig) (j : Party G) (x : Seed) : Low T (Point.image V j x).Ans :=
  if j = ld ∧ s.si = some x then cell (.image V j) else base (.h (.image V j x))
def openedBy (rd : (V : Dig) → (j : Party G) → (x : Seed) → Low T (Point.image V j x).Ans) (x : Party G → Seed) :
    Act T ((PieceSet G → Vec 6 Fq) × Box' T) := do
  let V := (← got s.image).1; let l ← got s.listed; must (s.si = some (x ld))
  let o ← up (each G.n fun j => (fun r => (r.1, List.ofFn r.2)) <$> if dealtBy j = [] then pure 0 else rd V j (x j))
  must (∀ j, dealtBy j ≠ [] → (l j).map (·.1) = some (o j).1)
  let img ← got (unmask l fun j => (o j).2); must (∀ y ∈ s.img, y = img); pure (img, { s with img := img })
theorem act_opened (lv x) : act C' ld lv s (.opened x) = openedBy ld s (fun V j x => read C' ld lv s (.image V j x)) x := rfl
theorem read_eight (V j x) : read C' ld 8 s (.image V j x) = base (.h (.image V j x)) := by
  simp only [read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]; split <;> rfl
def midSi : (x : Op T) → Box' T → Low T (x.Reply × Box' T)
  | .image V ims, s => refused (fun s => imageCell C' ld s V ims) s
  | x, s => answer C' ld 8 x s
def cellSi : (x : Op T) → Box' T → Low T (x.Reply × Box' T)
  | .image V ims, s => refused (fun s => imageCell C' ld s V ims) s
  | .opened x, s => refused (fun s => openedBy ld s (readCell ld s) x) s
  | .pub (.h (.image V j x)), s => (·, s) <$> readCell ld s V j x
  | x, s => answer C' ld 8 x s
theorem calm_off {ok : Ora T ⊕ Cell G → Prop} (hk' : ∀ z, imagy z = false → ok z) (x : Op T)
    (hx : ¬ x matches .pub _ | .image .. | .guessSi _ | .showSi _ | .opened _) : Calm ok (fun r => Still s r.2) (act C' ld 8 s x) := by
  have hk : ∀ z, imagy z = false → imagy z = false → ok z := fun z h _ => hk' z h
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := ok) s a)
  have a2 := calm_triesOf (fun z _ h => hk' z h) C'
  have a7 : Still s s := ⟨rfl, rfl⟩
  by_cases p : Plain x
  · exact tame_mono (calm_plain (fun z _ h => hk' z h) C' ld s x p) (fun _ h => h) fun o h a e => ⟨(h a e).2.1, (h a e).2.2.1⟩
  cases x with
  | dealt m j rest =>
    simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | tries =>
    simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | deal m x =>
    have a : ∀ (s : Box' T) x, Calm ok (fun _ => True) (dealOf 8 s m x) :=
      fun s x => calm_seq (calm_discard (calm_true (calm_got _))) fun _ => calm_up ⟨hk' _ rfl, fun _ => trivial⟩
    simp only [act]
    refine calm_seq (calm_true (calm_must _)) fun _ => ?_
    split <;> split <;> first
      | exact calm_bind (P := fun r : Box' T => Still s r) (calm_map (a ..) fun _ => a7) fun _ h => calm_map (a ..) fun _ => h
      | exact calm_bind (P := fun r : Box' T => Still s r) (calm_pure a7) fun _ h => calm_map (a ..) fun _ => h
  | pub | image | guessSi | showSi | opened => exact absurd rfl hx
  | _ => exact absurd rfl p
theorem calm_opened {ok : Ora T ⊕ Cell G → Prop} {rd} (h : ∀ V j x, Tame ok (fun _ => True) (rd V j x)) (x) :
    Calm ok (fun r => Still s r.2) (openedBy ld s rd x) := by
  have a7 : Still s s := ⟨rfl, rfl⟩
  have hk : ∀ z, False → False → ok z := fun _ h => h.elim
  unfold openedBy
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem calm_shown {ok : Ora T ⊕ Cell G → Prop} (hs : ok (.inr .si)) (x : Op T) (hx : x matches .guessSi _ | .showSi _) :
    Calm ok (fun r => r.2.image = s.image ∧ s.image ≠ none) (act C' ld 8 s x) := by
  have a : ∀ V, Calm ok (fun _ => True) (siOf ld 8 s V) :=
    fun V => calm_seq (calm_true (calm_starOf ..)) fun _ => calm_up ⟨hs, fun _ => trivial⟩
  cases x with
  | guessSi x =>
    exact calm_bind (calm_got _) fun _ h => calm_seq (calm_true (calm_must _)) fun _ => calm_seq (a _) fun _ =>
      calm_seq (calm_true (calm_must _)) fun _ => calm_pure ⟨rfl, by simp [h]⟩
  | showSi l =>
    exact calm_bind (calm_got _) fun _ h => calm_seq (calm_true (calm_must _)) fun _ => calm_seq (a _) fun _ =>
      calm_pure ⟨rfl, by simp [h]⟩
  | _ => cases hx
theorem tame_ask {ok : Ora T ⊕ Cell G → Prop} (hk' : ∀ z, imagy z = false → ok z) (z : Ora T) (hz : ok (.inl z)) :
    Tame ok (fun _ => True) (ask C' ld 8 s z) ∧ Law.Plain (fun _ => true) (ask C' ld 8 s z) 1 := by
  have b : Tame ok (fun _ => True) (base z) ∧ Law.Plain (fun _ => true) (base z) 1 := ⟨tame_base hz, rfl, one_pos, fun _ => trivial⟩
  have c : ∀ x : Cell G, imagy (T := T) (.inr x) = false → Tame ok (fun _ => True) (cell x) ∧ Law.Plain (fun _ => true) (cell (T := T) x) 1 :=
    fun x h => ⟨tame_cell (hk' _ h), rfl, one_pos, fun _ => trivial⟩
  rcases z with x | _ | _ | _
  · cases x <;> simp only [ask, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and] <;>
      repeat' first | exact b | exact c _ rfl | split
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b
  · exact b
  · exact b
theorem frozen_refused (p : Box' T → Act T (α × Box' T)) (h : s.lost ∨ s.won) : refused p s = pure (none, s) := if_pos h
theorem tame_frozen (p : Box' T → Act T (α × Box' T)) (h : s.lost ∨ s.won) : Tame (fun _ => True) (fun r => r.2 = s) (refused p s) := by
  rw [frozen_refused s _ h]; rfl
theorem frozen_mid (x : Op T) (h : s.lost ∨ s.won) : Tame (fun _ => True) (fun r => r.2 = s) (midSi C' ld x s) := by
  cases x with
  | image V ims => exact tame_frozen s (fun s => imageCell C' ld s V ims) h
  | _ => exact frozen C' ld s 8 _ h
theorem frozen_cell (x : Op T) (h : s.lost ∨ s.won) : Tame (fun _ => True) (fun r => r.2 = s) (cellSi C' ld x s) := by
  cases x with
  | image V ims => exact tame_frozen s (fun s => imageCell C' ld s V ims) h
  | opened x => exact tame_frozen s (fun s => openedBy ld s (readCell ld s) x) h
  | pub z =>
    rcases z with x | _ | _ | _
    · cases x with
      | image V j x => exact tame_bind (P := fun _ => True) (by unfold readCell; split <;> exact ⟨trivial, fun _ => trivial⟩) fun _ _ => rfl
      | _ => exact frozen C' ld s 8 (.pub _) h
    all_goals exact frozen C' ld s 8 (.pub _) h
  | _ => exact frozen C' ld s 8 _ h
end Rime.BoundSessions.Keygen.Shown
