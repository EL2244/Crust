import Rime.Mldsa87.Proof.KeyGeneration.LateFrame
import Rime.Mldsa87.Proof.KeyGeneration.LateHop
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
abbrev Rest (G : Setting) := (Dig × Party G × List Key) ⊕ Dig
abbrev Rest.Ans : Rest G → Type | .inl _ => Dig | .inr _ => Key
def Rest.law : (x : Rest G) → PMF x.Ans | .inl _ => unif _ | .inr _ => unif _
instance (x : Rest G) : Countable x.Ans := by cases x <;> infer_instance
def Holds (i j : Party G) (x : List Key) : Prop := i = ld ∧ C' ∈ sent ld j ∧ x.length = (sent ld j).length
def locSeed : (z : Ora T ⊕ Cell G) → Spot (Below T) Key (Fin G.W.qRun) (Rest.Ans (G := G)) z
  | .inl (.h (.dealDigest pid i j x)) => if Holds C' ld i j x then
      ⟨.inr (.base (x.getD (slot C' ld j) 0) (.inl (pid, j, x.set (slot C' ld j) 0))), id⟩ else ⟨.inl (.inl (.h (.dealDigest pid i j x))), id⟩
  | .inl (.h (.pieceKey k sid C)) => if C = C' then ⟨.inr (.base k (.inr sid)), id⟩ else ⟨.inl (.inl (.h (.pieceKey k sid C))), id⟩
  | .inr (.deal m (.seed C)) => if h : C = C' ∧ m < G.W.qRun then ⟨.inr (.name ⟨m, h.2⟩), id⟩ else ⟨.inl (.inr (.deal m (.seed C))), id⟩
  | .inr (.dealt m pid j x) => if h : m < G.W.qRun then ⟨.inr (.own ⟨m, h⟩ (.inl (pid, j, x))), id⟩ else ⟨.inl (.inr (.dealt m pid j x)), id⟩
  | .inr (.pieceKey m sid) => if h : m < G.W.qRun then ⟨.inr (.own ⟨m, h⟩ (.inr sid)), id⟩ else ⟨.inl (.inr (.pieceKey m sid)), id⟩
  | z => ⟨.inl z, id⟩
def backSeed : (Ora T ⊕ Cell G) ⊕ Keyed.Cell Key (Fin G.W.qRun) (Rest G) → Ora T ⊕ Cell G
  | .inl z => z
  | .inr (.base k (.inl (pid, j, x))) => .inl (.h (.dealDigest pid ld j (x.set (slot C' ld j) k)))
  | .inr (.base k (.inr sid)) => .inl (.h (.pieceKey k sid C'))
  | .inr (.name m) => .inr (.deal m (.seed C'))
  | .inr (.own m (.inl (pid, j, x))) => .inr (.dealt m pid j x)
  | .inr (.own m (.inr sid)) => .inr (.pieceKey m sid)
theorem slot_lt {i j : Party G} {x : List Key} (h : Holds C' ld i j x) : slot C' ld j < x.length :=
  h.2.2 ▸ List.idxOf_lt_length_of_mem h.2.1
theorem loc_calm {z : Ora T ⊕ Cell G} (h : seedy z = false) : locSeed C' ld z = ⟨.inl z, id⟩ := by
  rcases z with (x | _ | _ | _) | c
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  · cases c <;> first | rfl | cases h
theorem side_calm {z : Ora T ⊕ Cell G} (h : seedy z = false) : Side (locSeed C' ld) z := by unfold Side; rw [loc_calm C' ld h]
theorem seedy_cases {P : Ora T ⊕ Cell G → Prop} (a : ∀ z, seedy z = false → P z) (b : ∀ pid i j x, P (.inl (.h (.dealDigest pid i j x))))
    (c : ∀ k sid C, P (.inl (.h (.pieceKey k sid C)))) (d : ∀ m x, P (.inr (.deal m x))) (e : ∀ m pid j x, P (.inr (.dealt m pid j x)))
    (f : ∀ m sid, P (.inr (.pieceKey m sid))) (z) : P z := by
  rcases z with (x | _ | _ | _) | y
  · cases x <;> first | exact b .. | exact c .. | exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · cases y <;> first | exact d .. | exact e .. | exact f .. | exact a _ rfl
def lawAt {Z N H X : Type} {V : Z → Type} {Y : X → Type} [Fintype N] [Nonempty N] (ν : (z : Z) → PMF (V z)) (νY : (x : X) → PMF (Y x))
    {z : Z} (y : Spot V N H Y z) : PMF (V z) := (laws ν (Keyed.Cell.law (N := N) (H := H) νY) y.1).map y.2
theorem fair_seed : Fair (locSeed (T := T) C' ld) (laws Ora.law Cell.law) Rest.law where
  inj := LeftInverse.injective (g := backSeed C' ld) fun z => by
    induction z using seedy_cases with
    | a z h => simp only [loc_calm C' ld h]; rfl
    | b pid i j x =>
      simp only [locSeed]; split
      · rename_i h; have := slot_lt C' ld h; obtain rfl := h.1; simp [backSeed, this]
      · rfl
    | c k sid C => simp only [locSeed]; split_ifs <;> simp_all [backSeed]
    | d m x => cases x <;> first | rfl | (simp only [locSeed]; split_ifs <;> simp_all [backSeed])
    | e m pid j x => simp only [locSeed]; split_ifs <;> rfl
    | f m sid => simp only [locSeed]; split_ifs <;> rfl
  law z := by
    show lawAt _ _ (locSeed C' ld z) = _
    induction z using seedy_cases with
    | a z h => rw [loc_calm C' ld h]; exact PMF.map_id _
    | d m x => cases x <;> first | exact PMF.map_id _ | (simp only [locSeed]; split_ifs <;> exact PMF.map_id _)
    | _ => simp only [locSeed]; split_ifs <;> exact PMF.map_id _
variable (s : Box' T)
def Held (s s' : Box' T) : Prop := s'.shown = s.shown ∧ (Made s → Made s')
theorem calm_rest {ok : Ora T ⊕ Cell G → Prop} (hk' : ∀ z, seedy z = false → ok z) (x : Op T)
    (hx : ¬ x matches .pub _ | .deal .. | .dealt .. | .tries) : Calm ok (fun r => Held s r.2) (act C' ld 8 s x) := by
  have hk : ∀ z, seedy z = false → seedy z = false → ok z := fun z h _ => hk' z h
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := ok) s a)
  have a7 : Held s s := ⟨rfl, id⟩
  by_cases p : Plain x
  · exact tame_mono (calm_plain (fun z h _ => hk' z h) C' ld s x p) (fun _ h => h) fun o h a e => ⟨(h a e).1, (h a e).2.2.2⟩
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
  | pub | deal | dealt | tries => exact absurd rfl hx
  | _ => exact absurd rfl p
theorem calm_eval (x : Op T) (hx : x matches .dealt .. | .tries) :
    Calm (fun z => Side (locSeed C' ld) z ∨ Own (locSeed C' ld) z) (fun r => Held s r.2) (act C' ld 8 s x) := by
  have hk : ∀ z, seedy z = false → imagy z = false → Side (locSeed (T := T) C' ld) z ∨ Own (locSeed C' ld) z :=
    fun z h _ => .inl (side_calm C' ld h)
  have a1 := fun s a => calm_true (calm_starOf (T := T) (ok := fun z => Side (locSeed C' ld) z ∨ Own (locSeed C' ld) z) s a)
  have a2 := calm_triesOf hk C'
  have a3 : ∀ m pid j x, Tame (fun z => Side (locSeed C' ld) z ∨ Own (locSeed C' ld) z) (fun _ => True) (cell (T := T) (.dealt m pid j x)) :=
    fun m pid j x => tame_cell (by unfold Side Own; simp only [locSeed]; split_ifs <;> simp)
  have a4 : ∀ m x, Tame (fun z => Side (locSeed C' ld) z ∨ Own (locSeed C' ld) z) (fun _ => True) (cell (T := T) (.pieceKey m x)) :=
    fun m x => tame_cell (by unfold Side Own; simp only [locSeed]; split_ifs <;> simp)
  have a7 : Held s s := ⟨rfl, id⟩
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
  | _ => cases hx
theorem calm_deal (m x) : Calm (fun z => ¬ Own (locSeed C' ld) z ∧ isBase (locSeed C' ld) z = false) (fun r => Made s → Made r.2)
    (act C' ld 8 s (.deal m x)) := by
  have a : ∀ (s : Box' T) x, Calm (fun z => ¬ Own (locSeed C' ld) z ∧ isBase (locSeed C' ld) z = false) (fun _ => True) (dealOf 8 s m x) :=
    fun s x => by
      have : ¬ Own (locSeed (T := T) C' ld) (.inr (.deal m x)) ∧ isBase (locSeed (T := T) C' ld) (.inr (.deal m x)) = false := by
        unfold isBase Own; cases x <;> simp only [locSeed] <;> first | (split_ifs <;> simp) | simp
      exact calm_seq (calm_discard (calm_true (calm_got _))) fun _ => calm_up ⟨this, fun _ => trivial⟩
  simp only [act]
  refine calm_seq (calm_true (calm_must _)) fun _ => ?_
  split <;> split <;> first
    | exact calm_bind (P := fun r : Box' T => Made s → Made r) (calm_map (a ..) fun _ => id) fun _ h => calm_map (a ..) fun _ => h
    | exact calm_bind (P := fun r : Box' T => Made s → Made r) (calm_pure id) fun _ h => calm_map (a ..) fun _ => h
theorem plain_ask (z : Ora T) : Law.Plain (fun z => decide (Side (locSeed C' ld) z) || isBase (locSeed C' ld) z) (ask C' ld 7 s z) 1 := by
  have b : ∀ z : Ora T, Law.Plain (fun z => decide (Side (locSeed C' ld) z) || isBase (locSeed C' ld) z) (base z) 1 := fun z => by
    refine ⟨?_, one_pos, fun _ => trivial⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : seedy (.inl z : Ora T ⊕ Cell G) = false
    · exact .inl (side_calm C' ld h)
    · unfold Side isBase
      rcases z with x | _ | _ | _
      · cases x <;> first | exact absurd rfl h | (simp only [locSeed]; split_ifs <;> simp)
      all_goals exact absurd rfl h
  have c : ∀ x : Cell G, seedy (T := T) (.inr x) = false →
      Law.Plain (fun z => decide (Side (locSeed C' ld) z) || isBase (locSeed C' ld) z) (cell (T := T) x) 1 :=
    fun x h => ⟨by simp [side_calm C' ld h], one_pos, fun _ => trivial⟩
  rcases z with x | _ | _ | _
  · cases x <;> simp only [ask, read, readImage, Nat.reduceLeDiff, ↓reduceIte, false_and] <;>
      repeat' first | exact b _ | exact c _ rfl | split
  · simp only [ask, Nat.reduceLeDiff, ↓reduceIte, false_and]; exact b _
  · exact b _
  · exact b _
end Rime.Mldsa87.Keygen.Shown
