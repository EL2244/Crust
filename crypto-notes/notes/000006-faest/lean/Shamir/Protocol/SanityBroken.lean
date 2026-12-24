import Shamir.Protocol.Setup
import Shamir.Protocol.Games
import Shamir.Spec.Sanity
/-! Broken protocols lose, and the collision term counts. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Prog hiding pure bind
open List (finRange range)
namespace Broken
open Games Lock
variable {n : Nat}

theorem real_eq (Φ : Frame n) (π E Z) : Φ.realProb π E Z =
    avg fun σ => val (E.real π Φ.ids (cut Φ.ids Φ.length σ)) (fun r => ind (r.1 = true)) Z [] := by
  simp only [Frame.realProb, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_interact, expect_pure]

theorem ideal_eq (Φ : Frame n) (P sim corrupt Z f) : Φ.idealRun P sim corrupt Z f =
    avg fun σ => avg fun coins => val (ideal corrupt Φ.roles P coins (sim (cut Φ.ids Φ.length σ))) (fun r => ind (f r.1
      ((sim (cut Φ.ids Φ.length σ)).pair (r.2.map Action.hide)
        ((boxOutput corrupt Φ.roles P coins (sim (cut Φ.ids Φ.length σ)) r.2).map (Φ.roles.only corrupt))) = true)) Z [] := by
  simp only [Frame.idealRun, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits, expect_interact, expect_pure]

theorem val_const (w : World n) (c : Rat) (Z) : val w (fun _ => c) Z [] = c := by rw [← expect_interact, expect_const]

theorem no_collision {Φ : Frame n} {sim} (h : NoCollisions Φ sim) (P E Z) : Φ.collisionProb P (sim E) E.corrupt Z = 0 := by
  have no (σ g o) : Φ.collides ((sim E σ).pair g o) = false := by
    have := h E σ g o
    simp only [Frame.collides]; grind
  simp only [Frame.collisionProb, ideal_eq, no, ind_false Bool.false_ne_true, val_const, avg_const]

/-- Fixed actions, and a test of the last view. -/
def script (test : View n Output → Bool) : List (Action n) → Action n → Env n
  | [], a => .query a fun v => .pure (test v)
  | b :: l, a => .query b fun _ => script test l a

theorem val_script (w : World n) (test l a h) : val w (fun r => ind (r.1 = true)) (script test l a) h = ind (test (w (h ++ l ++ [a])) = true) := by
  induction l generalizing h with
  | nil => simp [script, val]
  | cons b l ih => simp [script, val, ih]

theorem findSome_const {α β : Type} {l : List α} {f : α → Option β} {c o} (h : ∀ a x, f a = some x → x = c) (e : l.findSome? f = some o) :
    o = c := by
  obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some e
  exact h a o ha

theorem box_const {corrupt R} {P : Program} {coins S} {h : List (Action n)} {c o} (hc : ∀ x, P.run x coins = c)
    (e : boxOutput corrupt R P coins S h = some o) : o = c := by
  refine findSome_const (fun a x ha => ?_) e
  split at ha
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 ha; exact hc _
  · cases ha

theorem joined_hide (h : List (Action n)) (i) : joined (h.map Action.hide) i = (joined h i).map fun x => (x.1, fun _ => []) := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp only [joined, List.map_cons, List.findSome?_cons] at ih ⊢
    cases a with
    | join j ident input => by_cases e : j = i <;> simp [Action.hide, e, ih]
    | _ => simp [Action.hide, ih]

theorem allJoined_hide (corrupt) (h : List (Action n)) : allJoined corrupt (h.map Action.hide) = allJoined corrupt h := by
  simp [allJoined, joined_hide]

/-- If the program is constant, the box does not depend on the inputs. -/
theorem box_hide {corrupt R} {P : Program} {coins S} {c} (hc : ∀ x, P.run x coins = c) {h g : List (Action n)}
    (e : h.map Action.hide = g.map Action.hide) : boxOutput corrupt R P coins S h = boxOutput corrupt R P coins S g := by
  have l : h.length = g.length := by simpa using congrArg List.length e
  simp only [boxOutput, hc, l]
  congr 1; funext k
  rw [← allJoined_hide, ← allJoined_hide corrupt (g.take k), List.map_take, List.map_take, e]

/-! ## A wrong output -/

def setup : List (Action 2) := [.join 0 [] fun _ => [], .join 1 [] fun _ => [], .deliver 1 0, .deliver 0 1]

def saysFalse (v : View 2 Output) : Bool := match v.status 0 with | .output o => o.opened = [false] | _ => false

def nobody : Setting 2 := ⟨fun _ => false, fun _ _ => (0, 0), fun _ _ _ => false⟩

theorem says (ids σ) : saysFalse (nobody.real (fun _ _ _ _ => .done ⟨[false], fun _ => []⟩) ids σ ([] ++ setup ++ [.deliver 1 0])) = true := by
  rfl

theorem wrong : WrongOutputLoses := fun Φ sim ε nc re => by
  let E := nobody
  have h := (re.close E (script saysFalse setup (.deliver 1 0)) (Nat.zero_le _)).1
  rw [no_collision nc, real_eq, Frame.idealProb, ideal_eq] at h
  simp only [val_script] at h
  rw [avg_congr (g := fun _ => 1) fun σ => ind_true (says ..), avg_const,
    avg_congr (g := fun _ => 0) fun σ => (avg_congr (g := fun _ => 0) fun c => ind_false ?_).trans (avg_const _), avg_const] at h
  · grind
  · simp only [saysFalse, ideal]
    split
    · rename_i o e
      split at e
      · rename_i x _ b
        cases box_const (c := ⟨[true], fun _ => []⟩) (fun _ => rfl) b
        cases e; simp [Roles.only]
      all_goals cases e
    · simp

/-! ## A leak -/

def leakActs (b : Bool) : List (Action 3) := [.join 0 [] fun _ => [b], .join 2 [] fun _ => [],
  .send 1 0 [], .send 1 2 [], .deliver 0 2, .deliver 2 0, .send 1 0 []]

def guesses (b : Bool) (v : View 3 Output) : Bool := decide ((v.messages 0 1)[2]? = some [1]) == b

def spy : Env 3 := .unif 1 fun i => script (guesses (i = 1)) (leakActs (i = 1)) (.deliver 2 0)

theorem avg_two (f : Fin 2 → Rat) : avg f = (f 0 + f 1) / 2 := by
  simp [avg, Enum.elems, card, List.finRange_succ, lsum, Rat.add_zero]

theorem leaky_loses : LeakyLoses := fun Φ sim ε hd nc re => by
  let E : Setting 3 := ⟨fun i => i = 1, fun _ _ => (0, 0), fun _ _ _ => false⟩
  have h := (re.close E spy hd).1
  rw [no_collision nc, real_eq, Frame.idealProb, ideal_eq] at h
  simp only [spy, val, val_script] at h
  rw [avg_congr (g := fun _ => 1) fun σ => ?_, avg_const,
    avg_congr (g := fun _ => 1 / 2) fun σ => (avg_congr (g := fun _ => 1 / 2) fun c => ?_).trans (avg_const _), avg_const] at h
  · grind
  · have e : ([] ++ leakActs false ++ [Action.deliver 2 0]).map Action.hide = ([] ++ leakActs true ++ [Action.deliver 2 0]).map Action.hide := rfl
    have b := box_hide (corrupt := E.corrupt) (R := Φ.roles) (P := secretProgram) (coins := c) (S := sim E (cut Φ.ids Φ.length σ))
      (fun _ => rfl) e
    rw [avg_two]
    simp only [show decide ((0 : Fin 2) = 1) = false from rfl, decide_true, guesses, ideal, e, b]
    generalize (View.messages (n := 3) (α := Unit) _ 0 1)[2]? = y
    generalize decide (y = some [(1 : K)]) = x
    cases x <;> simp [ind] <;> decide +kernel
  · have a (b : Bool) : ((E.real leaky Φ.ids (cut Φ.ids Φ.length σ) ([] ++ leakActs b ++ [.deliver 2 0])).messages 0 1)[2]? =
        some [.ofBool b] := by rfl
    have z : (0 : K) ≠ 1 := by decide
    simp only [guesses, a]
    rw [avg_two, ind_true (by simp [GF.ofBool, z]), ind_true (by simp [GF.ofBool])]
    decide +kernel

theorem collisions : CollisionsCount := fun n Φ P sim corrupt Z x y h => by
  simp only [Frame.collisionProb, ideal_eq, h, val_const, avg_const, Frame.collides, decide_eq_true_eq]
  exact (ind_ite _).symm

/-! ## No corruption -/

def blank : Fin 3 → Proc 3 Output := fun i => leaky i [] (fun _ => []) fun _ _ => false

def mirror (ids : List (StreamId 3)) (E : Setting 3) (_ : Streams 3) : Simulator 3 where
  supply _ := some fun _ => []
  view h _ :=
    let v := play E ids blank h
    ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()⟩
  pair _ _ := ([], [])

theorem view_ext (u w : View 3 Output) (a : u.messages = w.messages) (b : ∀ i, u.status i = w.status i) : u = w := by
  cases u; cases w; cases a; cases funext b; rfl

theorem play_blank (E : Setting 3) (hc : ∀ i, E.corrupt i = false) (ids) (x : Fin 3 → Input) (h) :
    play E ids (fun i => leaky i [] (x i) fun _ _ => false) h = play E ids blank h ∧
      ∀ i o, (play E ids blank h).status i = .output o → o = ⟨[], fun _ => []⟩ := by
  have b := start_bisim E ids h (fun i _ _ _ => leaky i [] (x i) fun _ _ => false) (fun i _ _ _ => blank i) E.expand E.expand
    (fun _ _ _ m m' => m.length = m'.length) (fun _ s t => s = t ∧ ∀ o, t = .output o → o = ⟨[], fun _ => []⟩)
    (fun _ => ⟨rfl, nofun⟩) (fun _ => ⟨rfl, nofun⟩) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ e => by simp [hc, e])
    fun _ i _ q q' r => by
      have em (j) : (q' j).isEmpty = (q j).isEmpty := (r j).isEmpty
      have one (j) (u v : K) : Rel (fun _ m m' => m.length = m'.length) ((if j = i then none else some [u]).toList ++ [])
          ((if j = i then none else some [v]).toList ++ []) := by
        split
        · exact .nil
        · exact .cons rfl .nil
      simp only [blank, leaky, Proc.run, em]
      split
      · exact ⟨fun j => one j _ _, trivial, fun _ e => by cases e; rfl⟩
      · exact ⟨fun j => one j _ _, trivial, nofun⟩
  refine ⟨?_, fun i => (b.2 i).2⟩
  exact view_ext _ _ b.1 fun i => (b.2 i).1

theorem worlds (hs : SetupStep) (Φ : Frame 3) (E : Setting 3) (σ σ' coins h) (hc : (∀ i, E.corrupt i = false) ∨ allJoined E.corrupt h = false) :
    E.real leaky Φ.ids σ h = ideal E.corrupt Φ.roles secretProgram coins (mirror Φ.ids E σ') h := by
  have S := hs 3 E Φ.ids h
  have e : E.real leaky Φ.ids σ h = play E Φ.ids blank h := by
    rw [S.real]
    rcases hc with hc | hc
    · exact (play_blank E hc Φ.ids (inputOf h) h).1
    · exact (S.idle (fun r => by simp [r.1] at hc) _ _).1
  have v (out) : (mirror Φ.ids E σ').view (h.map Action.hide) out = (mirror Φ.ids E σ').view h out := by simp only [mirror, S.hide]
  simp only [e, ideal, v]
  refine view_ext _ _ rfl fun i => ?_
  generalize b : boxOutput E.corrupt Φ.roles secretProgram coins (mirror Φ.ids E σ') h = out
  simp only [mirror]
  cases st : (play E Φ.ids blank h).status i with
  | waiting => rfl
  | stopped => rfl
  | output o =>
    have r : Ready E h := Classical.byContradiction fun r => (S.idle r blank blank).2 i o st
    have hc := hc.resolve_right (by simp [r.1])
    cases (play_blank E hc Φ.ids (inputOf h) h).2 i o st
    cases out with
    | none =>
      have := List.findSome?_eq_none_iff.1 b h.length (by simp)
      simp [r.1, mirror] at this
    | some o => cases box_const (c := ⟨[], fun _ => []⟩) (fun _ => rfl) b; rfl

theorem leaky_wins (hs : SetupStep) : LeakyWinsUncorrupted := fun Φ hd => by
  have nc : NoCollisions Φ (mirror Φ.ids) := fun _ _ _ _ => .inl rfl
  have same (E : Setting 3) (Z) (few : E.corrupt.size ≤ Φ.d) : Φ.idealProb secretProgram (mirror Φ.ids E) E.corrupt Z = Φ.realProb leaky E Z := by
    have hc (i) : E.corrupt i = false := by
      have := List.countP_eq_zero.1 (show (finRange 3).countP E.corrupt = 0 from Nat.le_zero.1 (hd ▸ few)) i (List.mem_finRange i)
      simpa using this
    rw [Frame.idealProb, ideal_eq, real_eq]
    refine avg_congr fun σ => (avg_congr fun c => ?_).trans (avg_const _)
    exact congrArg (val · _ Z []) (funext fun h => (worlds hs Φ E _ _ c h (.inl hc)).symm)
  refine ⟨mirror Φ.ids, nc, fun _ _ _ _ _ _ => rfl, fun E Z few => ?_, fun E Z few => ?_, fun E σ σ' c h e => worlds hs Φ E σ σ' c h (.inr e)⟩
  · simp only [no_collision nc, same E Z few]; grind
  · rw [← same E Z few, Frame.idealProb, ideal_eq, ideal_eq]
    simp [mirror, Frame.collides, Rat.add_zero]

end Broken

theorem leakyLoses : LeakyLoses := Broken.leaky_loses
theorem leakyWinsUncorrupted : LeakyWinsUncorrupted := Broken.leaky_wins setupStep
theorem wrongOutputLoses : WrongOutputLoses := Broken.wrong
theorem collisionsCount : CollisionsCount := Broken.collisions

end Faest.Shamir
