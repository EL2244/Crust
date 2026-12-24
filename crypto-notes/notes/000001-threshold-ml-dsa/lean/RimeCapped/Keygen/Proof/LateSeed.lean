import RimeCapped.Keygen.Proof.LateFrame
import RimeCapped.Keygen.Proof.LateHop
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
def locSeed : (z : Ora T ⊕ Cell G) → Spot (Below T) Key Unit (fun _ : Dig => Key) z
  | .inl (.h (.pieceKey k sid C)) => if C = C' then ⟨.inr (.base k sid), id⟩ else ⟨.inl (.inl (.h (.pieceKey k sid C))), id⟩
  | .inr .hidden => ⟨.inr (.name ()), id⟩
  | .inr (.pieceKey sid) => ⟨.inr (.own () sid), id⟩
  | z => ⟨.inl z, id⟩
def backSeed : (Ora T ⊕ Cell G) ⊕ Keyed.Cell Key Unit Dig → Ora T ⊕ Cell G
  | .inl z => z
  | .inr (.base k sid) => .inl (.h (.pieceKey k sid C'))
  | .inr (.name _) => .inr .hidden
  | .inr (.own _ sid) => .inr (.pieceKey sid)
theorem loc_calm {z : Ora T ⊕ Cell G} (h : seedy z = false) : locSeed C' z = ⟨.inl z, id⟩ := by
  rcases z with (x | _ | _ | _) | c
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  · cases c <;> first | rfl | cases h
theorem side_calm {z : Ora T ⊕ Cell G} (h : seedy z = false) : Side (locSeed C') z := by unfold Side; rw [loc_calm C' h]
theorem seedy_cases {P : Ora T ⊕ Cell G → Prop} (a : ∀ z, seedy z = false → P z)
    (c : ∀ k sid C, P (.inl (.h (.pieceKey k sid C)))) (d : P (.inr .hidden)) (f : ∀ sid, P (.inr (.pieceKey sid))) (z) : P z := by
  rcases z with (x | _ | _ | _) | y
  · cases x <;> first | exact c .. | exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · cases y <;> first | exact d | exact f .. | exact a _ rfl
def lawAt {Z N H X : Type} {V : Z → Type} {Y : X → Type} [Fintype N] [Nonempty N] (ν : (z : Z) → PMF (V z)) (νY : (x : X) → PMF (Y x))
    {z : Z} (y : Spot V N H Y z) : PMF (V z) := (laws ν (Keyed.Cell.law (N := N) (H := H) νY) y.1).map y.2
theorem fair_seed : Fair (locSeed (T := T) C') (laws Ora.law Cell.law) (fun _ => unif _) where
  inj := LeftInverse.injective (g := backSeed C') fun z => by
    induction z using seedy_cases with
    | a z h => simp only [loc_calm C' h]; rfl
    | c k sid C => simp only [locSeed]; split_ifs <;> simp_all [backSeed]
    | d => rfl
    | f sid => rfl
  law z := by
    show lawAt _ _ (locSeed C' z) = _
    induction z using seedy_cases with
    | a z h => rw [loc_calm C' h]; exact PMF.map_id _
    | c k sid C => simp only [locSeed]; split_ifs <;> exact PMF.map_id _
    | d => exact PMF.map_id _
    | f sid => exact PMF.map_id _
variable (s : Box' T)
theorem calm_rest {ok : Ora T ⊕ Cell G → Prop} (hk' : ∀ z, seedy z = false → ok z) (x : Op T)
    (hx : ¬ x matches .pub _ | .tries) : Calm ok (fun _ => True) (act C' ld 8 s x) := by
  have hk : ∀ z, seedy z = false → seedy z = false → ok z := fun z h _ => hk' z h
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := ok) s a)
  by_cases p : Plain x
  · exact calm_true (calm_plain (fun z h _ => hk' z h) C' ld s x p)
  cases x with
  | image V ims =>
    simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | guessSi x =>
    simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | showSi l =>
    simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
    repeat' first
      | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
      | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
      | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
      | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
      | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
  | opened x =>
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
    split <;> exact calm_map (a ..) fun _ => trivial
  | pub | tries => exact absurd rfl hx
  | _ => exact absurd rfl p
theorem calm_eval : Calm (fun z => Side (locSeed C') z ∨ Own (locSeed C') z) (fun _ => True) (act C' ld 8 s .tries) := by
  have hk : ∀ z, seedy z = false → imagy z = false → Side (locSeed (T := T) C') z ∨ Own (locSeed C') z :=
    fun z h _ => .inl (side_calm C' h)
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := fun z => Side (locSeed C') z ∨ Own (locSeed C') z) s a)
  have a2 := calm_triesOf hk C'
  have a4 : ∀ x, Tame (fun z => Side (locSeed C') z ∨ Own (locSeed C') z) (fun _ => True) (cell (T := T) (.pieceKey x)) :=
    fun x => tame_cell (.inr rfl)
  simp only [act, siOf, dealOf, hash, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and]
  repeat' first
    | exact trivial | exact calm_fail | exact calm_true (calm_must _) | exact calm_true (calm_got _) | exact tame_sample _
    | exact tame_pure _ | exact tame_base (hk _ rfl rfl) | exact tame_cell (hk _ rfl rfl)
    | apply_assumption -exfalso -symm only [*] | refine calm_seq ?_ fun _ => ?_ | refine calm_up ?_ | refine calm_discard ?_
    | refine calm_pure ?_ | refine calm_map ?_ fun _ => ?_ | refine calm_mapM (fun _ => ?_) _ | refine tame_each fun _ => ?_
    | refine tame_map (P := fun _ => True) ?_ | dsimp only | split
theorem plain_ask (z : Ora T) : Law.Plain (fun z => decide (Side (locSeed C') z) || isBase (locSeed C') z) (ask C' ld 8 s z) 1 := by
  have b : ∀ z : Ora T, Law.Plain (fun z => decide (Side (locSeed C') z) || isBase (locSeed C') z) (base z) 1 := fun z => by
    refine ⟨?_, one_pos, fun _ => trivial⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : seedy (.inl z : Ora T ⊕ Cell G) = false
    · exact .inl (side_calm C' h)
    · unfold Side isBase
      rcases z with x | _ | _ | _
      · cases x <;> first | exact absurd rfl h | (simp only [locSeed]; split_ifs <;> simp)
      all_goals exact absurd rfl h
  have c : ∀ x : Cell G, seedy (T := T) (.inr x) = false →
      Law.Plain (fun z => decide (Side (locSeed C') z) || isBase (locSeed C') z) (cell (T := T) x) 1 :=
    fun x h => ⟨by simp [side_calm C' h], one_pos, fun _ => trivial⟩
  rcases z with x | _ | _ | _
  · cases x <;> simp only [ask, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and] <;>
      repeat' first | exact b _ | exact c _ rfl | split
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b _
  · exact b _
  · exact b _
theorem ask_78 (z : Ora T) : ask C' ld 7 s z = ask C' ld 8 s z := by
  rcases z with x | _ | _ | _
  · cases x <;> simp only [ask, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and, true_and]
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]
  · rfl
  · rfl
end RimeCapped.Keygen.Hops.Shown
