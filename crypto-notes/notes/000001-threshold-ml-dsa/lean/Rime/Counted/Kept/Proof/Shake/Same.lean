import Rime.Counted.Kept.Proof.Library.SoundValue
import Rime.Counted.Kept.Proof.Shake.Code
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Cost.Val Rime.Counted Rime.Counted.Answers Rime.Counted.Kept.Library.Sound
open Cost.Kept (Table value)
variable (E : Library) (w' w : Table)

def Maps (R S : Val → Val → Prop) (c c' : Code) : Prop := ∀ a b, R a b → Option.Rel S (value E w' c a) (value E w c' b)
def Both (R S : Val → Val → Prop) (a b : Val) : Prop := ∃ x y x' y', a = pair x y ∧ b = pair x' y' ∧ R x x' ∧ S y y'
variable {E w' w} {R R' S S' U : Val → Val → Prop} {b b' c c' d d' : Code} {o : Op}
theorem Maps.comp (h : Maps E w' w R S d d') (h' : Maps E w' w S U c c') : Maps E w' w R U (.comp c d) (.comp c' d') := fun a b r => by
  have := h a b r
  rw [value_comp, value_comp]
  generalize value E w' d a = p, value E w d' b = q at this
  cases this; exacts [h' _ _ ‹_›, .none]
theorem Maps.pair (h : Maps E w' w R S c c') (h' : Maps E w' w R S' d d') : Maps E w' w R (Both S S') (.pair c d) (.pair c' d') := fun a b r => by
  have h1 := h a b r; have h2 := h' a b r
  rw [value_pair, value_pair]
  generalize value E w' c a = p, value E w c' b = q, value E w' d a = p', value E w d' b = q' at h1 h2
  cases h1; swap; · exact .none
  cases h2; exacts [.some ⟨_, _, _, _, rfl, rfl, ‹_›, ‹_›⟩, .none]
theorem Maps.ite (B : Maps E w' w R Eq b b') (h : Maps E w' w R S c c') (h' : Maps E w' w R S d d') :
    Maps E w' w R S (.ite b c d) (.ite b' c' d') := fun a b₀ r => by
  have := B a b₀ r
  rw [value_ite, value_ite]
  generalize value E w' b a = p, value E w b' b₀ = q at this
  cases this; swap; · exact .none
  subst_vars; simp only [Option.bind_some]; split_ifs; exacts [h' _ _ r, h _ _ r]
theorem Maps.into (h : Maps E w' w R S c c') (e : ∀ a b, S a b → S' a b) : Maps E w' w R S' c c' := fun a b r => by
  have := h a b r
  generalize value E w' c a = p, value E w c' b = q at this
  cases this; exacts [.some (e _ _ ‹_›), .none]
theorem Maps.of (h : ∀ a b, R a b → value E w' c a = value E w c' b) : Maps E w' w R Eq c c' := fun a b r => by
  rw [h a b r]; cases value E w c' b; exacts [.none, .some rfl]
theorem Maps.eq (h : Maps E w' w R Eq c c') {a b} (r : R a b) : value E w' c a = value E w c' b := by
  have := h a b r
  generalize value E w' c a = p, value E w c' b = q at this
  cases this; exacts [congrArg some ‹_›, rfl]
theorem both_eq (a b) (h : Both Eq Eq a b) : a = b := by obtain ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩ := h; rfl
theorem maps_fst : Maps E w' w (Both R S) R .fst .fst := by rintro _ _ ⟨_, _, _, _, rfl, rfl, h, -⟩; exact .some h
theorem maps_snd : Maps E w' w (Both R S) S .snd .snd := by rintro _ _ ⟨_, _, _, _, rfl, rfl, -, h⟩; exact .some h
theorem maps_id : Maps E w' w R R .id .id := fun _ _ h => .some h
theorem maps_num {i} : Maps E w' w R Eq (.num i) (.num i) := fun _ _ _ => .some rfl
theorem Maps.ap (h : Maps E w' w R Eq c c') (h' : Maps E w' w R Eq d d') : Maps E w' w R Eq (_root_.Cost.ap o c d) (_root_.Cost.ap o c' d') :=
  ((h.pair h').into both_eq).comp (by rintro _ _ rfl; exact .some rfl)
theorem Maps.by {i} (h : Maps E w' w R Eq c c') : Maps E w' w R Eq (by' o c i) (by' o c' i) := h.ap maps_num
theorem maps_path : ∀ p, Maps E w' w Eq Eq (pathC p) (pathC p)
  | [] => maps_id
  | true :: p | false :: p => Maps.comp (S := Eq) (by rintro _ _ rfl; exact .some rfl) (maps_path p)

abbrev Tails (Y Z : Val → Val → Prop) := Both Eq (Both Y (Both Eq (Both Z Eq)))
def Stacks (T : Val → Val → Prop) : ℕ → Val → Val → Prop | 0 => T | D + 1 => Both Eq (Stacks T D)
variable {Y Z T : Val → Val → Prop} {D : ℕ} {up : Bool}
theorem maps_down : ∀ j D, Maps E w' w (Stacks T (D + j)) (Stacks T D) (Answers.down j) (Answers.down j)
  | 0, _ => maps_id | j + 1, D => Maps.comp maps_snd (maps_down j D)
theorem maps_tail : Maps E w' w (Stacks T D) T (Answers.down D) (Answers.down D) := by have := maps_down (E := E) (w' := w') (w := w) (T := T) D 0; rwa [Nat.zero_add] at this
theorem maps_var (l : ℕ) : Maps E w' w (Stacks (Tails Y Z) D) Eq (var D l) (var D l) := by
  cases D with
  | zero => rw [var, Nat.zero_sub]; exact maps_id.comp maps_fst
  | succ D =>
    have := maps_down (E := E) (w' := w') (w := w) (T := Tails Y Z) (D + 1 - 1 - l) (D - (D + 1 - 1 - l) + 1)
    rw [show D - (D + 1 - 1 - l) + 1 + (D + 1 - 1 - l) = D + 1 by omega] at this
    exact this.comp maps_fst
theorem maps_at (p) : Maps E w' w (Tails Y Z) Eq (atC p) (atC p) := (((maps_snd.comp maps_snd).comp maps_snd).comp maps_snd).comp (maps_path p)
theorem maps_atom (i : ℕ) (h : i = 1 → ∀ a b, Y a b → a = b) : Maps E w' w (Tails Y Z) Eq (atom up i) (atom up i) := by
  unfold atom; split_ifs with _ c
  exacts [maps_fst, (maps_snd.comp maps_fst).into (h c), (maps_snd.comp maps_snd).comp maps_fst, maps_at _, maps_at _, maps_num]
theorem maps_read (t : ℕ) : Maps E w' w (Both (Tails Y Z) Eq) Eq (readAt up t) (readAt up t) := by
  have g (p) : Maps E w' w (Both (Tails Y Z) Eq) Eq (getC p) (getC p) := (maps_fst.comp (maps_at p)).ap maps_snd
  unfold readAt; split_ifs
  exacts [g _, (g _).comp (maps_id.by.ite maps_id maps_num), maps_num]
def blind : Answers.X → Bool
  | .var _ | .lit .. => true | .st i => i ≠ 1 | .low e .. | .shr e .. | .shl e .. | .is e .. | .look _ _ e => blind e
  | .add a b | .sub a b | .mod a b | .shv a b | .eq a b => blind a && blind b | .ite c a b => blind c && blind a && blind b
def blindLine : Answers.Line → Bool | .set e => blind e | .dig _ f e => blind f && blind e
theorem blind_erase (s : Answers.Line) : blindLine s.erase = blindLine s := by
  have (e : Answers.X) : blind e.erase = blind e := by induction e <;> simp_all only [X.erase, blind]
  cases s <;> simp only [Line.erase, blindLine, this]
theorem maps_x (e : Answers.X) (h : blind e ∨ ∀ a b, Y a b → a = b) : Maps E w' w (Stacks (Tails Y Z) D) Eq (e.code (cx up) D) (e.code (cx up) D) := by
  induction e with
  | var l => exact maps_var l
  | st i => exact maps_tail.comp (maps_atom (up := up) i fun c => h.resolve_left (by simp [blind, c]))
  | lit => exact maps_num
  | low _ _ _ i | shr _ _ _ i | shl _ _ _ i | is _ _ _ _ i => exact (i h).by
  | add _ _ i j | sub _ _ i j | mod _ _ i j | shv _ _ i j | eq _ _ i j =>
    simp only [blind, Bool.and_eq_true] at h; exact (i (h.imp_left (·.1))).ap (j (h.imp_left (·.2)))
  | ite _ _ _ i j k => simp only [blind, Bool.and_eq_true] at h; exact (i (h.imp_left (·.1.1))).ite (j (h.imp_left (·.1.2))) (k (h.imp_left (·.2)))
  | look t k _ i => exact (maps_tail.pair (((i h).by.by.by.ap (maps_tail.comp (maps_atom (up := up) 0 nofun)).by).by)).comp (maps_read (up := up) t)
variable (K : Maps E w' w Eq Eq (.keep 3) (.keep 3))
include K
theorem maps_line : ∀ s : Answers.Line, blindLine s → Maps E w' w (Stacks (Tails Y Z) D) Eq (s.code (cx up) D) (s.code (cx up) D)
  | .set e, h => maps_x e (.inl h)
  | .dig false .., _ => maps_num
  | .dig true f e, h => by
    simp only [blindLine, Bool.and_eq_true] at h
    exact (maps_x f (.inl h.1)).ite ((maps_x e (.inl h.2)).by.by.comp K.by) maps_num
omit K in
theorem maps_prog : ∀ (l : List Answers.Line) D, (∀ i < l.length, Maps E w' w (Stacks T (D + i)) Eq ((l.getD i off).code (cx up) (D + i)) ((l.getD i off).code (cx up) (D + i))) →
    Maps E w' w (Stacks T D) (Stacks T (D + l.length)) (progC (cx up) D l) (progC (cx up) D l)
  | [], _, _ => maps_id
  | s :: l, D, h => by
    rw [List.length_cons, show D + (l.length + 1) = D + 1 + l.length by omega]
    refine Maps.comp (S := Stacks T (D + 1)) ((h 0 (Nat.succ_pos _)).pair maps_id) (maps_prog l (D + 1) fun i hi => ?_)
    rw [show D + 1 + i = D + (i + 1) by omega]; exact h (i + 1) (Nat.succ_lt_succ hi)

omit K in
theorem maps_cuts : ∀ l, Maps E w' w (Both (Stacks (Tails Y Z) D) Eq) Eq (lows D l) (lows D l) ∧ Maps E w' w (Both (Stacks (Tails Y Z) D) Eq) Eq (highs D l) (highs D l)
  | [] => ⟨maps_num, maps_snd⟩
  | _ :: l => ⟨(maps_fst.comp (maps_var _)).ite maps_snd.by (maps_cuts l).1, (maps_fst.comp (maps_var _)).ite maps_snd.by.by (maps_cuts l).2⟩
theorem maps_main {n P} (h : Maps E w' w (Stacks (Tails Y Z) 51) Eq c c') : Maps E w' w (Both (Stacks (Tails Y Z) 51) Eq) Eq
    (mainC (spec n up P) 51 (altBy n up P (restBy n up P c))) (mainC (spec n up P) 51 (altBy n up P (restBy n up P c'))) := by
  have v (l) := maps_var (E := E) (w' := w') (w := w) (Y := Y) (Z := Z) (D := 51) l
  have a (p) : Maps E w' w (Stacks (Tails Y Z) 51) Eq (deep (atC p)) (deep (atC p)) := maps_tail.comp (maps_at p)
  have key := (maps_num (i := 0)).pair (((v 44).pair (((v 45).pair (((v 46).pair (v 47)).into both_eq)).into both_eq)).into both_eq)
  have rest : Maps E w' w (Stacks (Tails Y Z) 51) Eq (restBy n up P c) (restBy n up P c') :=
    (v _).ite (v _) ((v _).ite (a _) ((v _).ite h ((v _).ite ((maps_id.pair ((key.into both_eq).comp K)).comp
      ((maps_fst.comp (v _)).ite ((maps_fst.comp (v _)).ap maps_snd.by.by) maps_snd)) maps_num)))
  have alt : Maps E w' w (Stacks (Tails Y Z) 51) Eq (altBy n up P (restBy n up P c)) (altBy n up P (restBy n up P c')) := by
    unfold altBy; split_ifs; swap; · exact rest
    exact (maps_id.pair ((a _).ap (((v _).pair (((v _).by.ap (maps_tail.comp maps_fst).by).by)).into both_eq))).comp
      (((maps_fst.comp (v _)).ite maps_snd.by maps_num).ite maps_snd.by (maps_fst.comp rest))
  exact (maps_fst.comp ((maps_id.pair alt).comp (maps_cuts _).1)).ap (maps_cuts _).2
end Rime.Counted.Kept
