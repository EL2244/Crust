import RobustTables.Witness.Names.Late
import RobustTables.Witness.Signs.Chance
import RobustTables.Witness.Rows.Counts
import RobustTables.Witness.Rows.Firm

/-! # The calls of the cheaters, and the chance of a refusal beside them -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Counts Signs
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {k : Public} {t : Twist X} {α : Type}
namespace Calls
/-- The code makes at most `n` calls. -/
abbrev Few (c : Code X α) (n : ℕ) : Prop := Takes (fun _ => 1) c n
/-- One call. -/
theorem few_peek (x : X.Peep) : Few (peek x) 1 := Cost.call (w := fun _ => 1) (Sum.inr x)
/-- One call of the hash. -/
theorem few_hashes (z : Bytes) : Few (hashes (X := X) z) 1 := Cost.call (w := fun _ => 1) (Sum.inl z)
attribute [local irreducible] Cost
/-- One call or none. -/
theorem few_if {c : Prop} {_ : Decidable c} {x : Code X α} {y : α} (h : Few x 1) : Few (if c then x else pure y) 1 := by split; exacts [h, .pure trivial]
variable (hN : p.N ≤ 25)
include hN
/-- A Commit takes 27 calls. -/
theorem few_forms (A a j) : Few (forms (X := X) A a j) 27 := by
  unfold forms remake
  refine .step (few_peek _) (by omega) fun _ => .bind (.step (few_peek _) (by omega) fun _ => ?_)
  exact .step (.each (a := 1) fun _ => few_if (few_peek _)) (by omega) fun _ => .pure (.pure trivial)
/-- One part for each cheater. -/
theorem few_each {β : Type} {f : p.Party → Code X β} {n : ℕ} (h : ∀ j, Few (f j) n) : Few (each' C f) (25 * n) :=
  (Cost.each (a := n) fun j => by split; exacts [.map (h j), .pure trivial]).mono (Nat.mul_le_mul_right _ hN)
omit hN in
/-- A message takes 65 calls. -/
theorem few_message (v π j) : Few (message t v π j) 65 := by
  unfold message
  refine .step (.each (a := 1) fun _ => few_if (few_peek _)) (by omega) fun _ => .step (.each (a := 1) fun _ => few_if (few_peek _)) (by omega) fun _ =>
    .step (a := 33) ?_ (by omega) fun _ => .pure trivial
  have rest (c : Tag) : Few (do
      let y : Fin 16 → Bool → Tag ← each 16 fun i => if Released v i then do
          let t₀ : Tag ← peek (.late (.tag v i j (.seed false (((zeros X).kit v i).seeds univ ((0 : Secrets X.R).2 i) j).1)))
          let t₁ : Tag ← peek (.late (.tag v i j (.seed true (((zeros X).kit v i).accept univ ((0 : Secrets X.R).2 i) j))))
          pure fun b => if b then t₁ else t₀
        else pure 0
      pure (c, y) : Code X Tags) 32 :=
    .seq (.each (a := 2) fun _ => by split; exacts [.seq (few_peek _) fun _ => .seq (few_peek _) fun _ => .pure (n := 0) trivial, .pure trivial])
      fun _ => .pure (n := 0) trivial
  unfold tags
  dsimp only
  split
  exacts [.step (few_peek _) (by omega) fun c => rest c, (rest 0).mono (by omega)]
omit hN in
/-- Pick at 16 positions takes 560 calls. -/
theorem few_picks (l toss s n) : Few (picks (X := X) k l toss s n) 560 :=
  .map ((Cost.mapM (a := 35) (fun _ => .seq (few_peek _) fun _ => .seq (.digest few_hashes ..) fun _ =>
    .map (.each (a := 2) fun _ => .map (.challengeOf few_hashes ..))) _).mono (by rw [List.length_range']; omega))
end Calls
open Calls
/-- **The cheaters make few calls.** Among at most 25 holders, with batches of 36 attempts, they make at most `2^20` calls for each word. -/
theorem cheat_eachWord (h : Laid X) (hN : p.N ≤ 25) : EachWord (cheat C k t) (2 ^ 20) (2 ^ 20) (2 ^ 20) := by
  refine eachWord_of_all _ _ fun w M => Cost.calls.1 (show Few _ (2 ^ 20) from ?_)
  have len (b j) : (X.leaves b j).length ≤ 36 := (List.length_filter_le ..).trans (by simp [h.attempts])
  cases w
  case round S r seen =>
    cases r
    case lock b =>
      refine .map (Cost.mono (few_each hN (n := 36 * 28 + 1) fun j => ?_) (by norm_num : 25 * (36 * 28 + 1) ≤ 2 ^ 20))
      refine .seq (Cost.mono (Cost.mapM (a := 28) (fun a => ?_) _) (Nat.mul_le_mul_right _ (len b j))) fun _ => few_peek _
      exact .step (few_forms hN ..) (by omega) fun _ => few_peek _
    case opens b K =>
      exact .map ((few_each hN (n := 36 * 27) fun j => (Cost.foldlM (a := 27) (fun _ _ => .map (few_forms hN ..)) _ _).mono
        (Nat.mul_le_mul_right _ (len b j))).mono (by norm_num))
    case list => exact .map ((few_peek _).mono (by norm_num))
    case step =>
      exact (Cost.seq (few_peek _) fun _ => .seq (few_picks ..) fun _ => .seq (few_each hN (few_message _ _)) fun _ => .pure (n := 0) trivial).mono (by norm_num)
    case dispute => exact (Cost.seq (few_peek _) fun _ => .seq (few_peek _) fun _ => .pure (n := 0) trivial).mono (by norm_num)
    all_goals exact .pure trivial
  all_goals exact .pure trivial

/-! ## Zero pieces and zero points -/
/-- The weight 1 marks the calls that name a piece or a point other than zero. -/
def named : Bytes ⊕ X.Move → ℕ
  | .inr (.name _ m n) => if m = {} ∧ n = 0 then 0 else 1
  | x => odd x
/-- No call names a piece or a point other than zero. -/
abbrev Plain (A : X.Player α) : Prop := Takes named A 0
/-- One move of weight zero. -/
theorem plain_play (x : X.Move) (h : named (.inr x) = 0 := by rfl) : Plain (play x) := (Cost.call (w := named) (Sum.inr x)).mono h.le
/-- An account names nothing. -/
theorem plain_judged (j c) : Plain (judged (X := X) j c) := by cases c <;> exact plain_play _
/-- Honest answers name nothing. -/
theorem plain_honest (j) (r : X.Round) : Plain (r.honest j) := by
  cases r
  case opens b K =>
    exact .seq (plain_play _) fun _ => .seq (.mapM (a := 0) (fun _ => .seq (plain_play _) fun _ => .map (plain_play _)) _) fun _ =>
      .seq (.mapM (a := 0) (fun _ => .map (plain_play _)) _) fun _ => .pure (n := 0) trivial
  case sums K s => exact .map (Cost.mapM (a := 0) (fun _ => .map (plain_play _)) _)
  case sign => exact .seq (plain_judged ..) fun _ => .seq (plain_play _) fun _ => .pure (n := 0) trivial
  all_goals exact plain_play _
/-- Notices name nothing. -/
theorem plain_notice (j) (x : X.Notice) : Plain (x.honest j) := by
  cases x
  case ready b =>
    refine Cost.seq (plain_play _) fun _ => .forM (a := 0) (fun y => ?_) _
    cases y
    exacts [.pure trivial, plain_play _, plain_play _]
  all_goals exact .map (plain_play _)
/-- Calls of the cheaters name nothing. -/
theorem plain_peep (fixed x T) : Plain (peep (X := X) fixed x T) := by
  rcases x with z | (z | a | y | z | (_ | _ | _ | _) | d | _ | _ | _)
  · exact .map (Cost.call (w := named) (Sum.inl z))
  all_goals first
    | exact .map (plain_play _)
    | (refine .map ?_; split; exacts [plain_play _, .pure trivial])
/-- A word to the cheaters names nothing. -/
theorem plain_tell (w N) : Plain (tell (cheat C k t) w N) := .map (.serve (w := fun _ => 0) (plain_peep _) (takes_zero _) _)
/-- A call of weight zero that the cheaters hear. -/
theorem plain_aloud (x N) (h : named (X := X) (.inr (.late (.call x fun _ => {}))) = 0) : Plain (aloud (cheat C k t) x N) :=
  .seq (plain_play _ h) fun _ => Cost.pure (n := 0) trivial
/-- The cheaters name zero points. -/
theorem plain_naming (y N) : Plain (naming (cheat C k t) y N) := .seq (plain_play (.name y {} 0) (if_pos ⟨rfl, rfl⟩)) fun _ => .pure (n := 0) trivial
/-- Items are made with zero pieces. -/
theorem plain_making (y N) : Plain (making (cheat C k t) y N) := by
  cases y
  exacts [.map (plain_aloud (.nonce _ 0) _ (if_pos rfl)), .map (plain_aloud (.kit _ 0) _ (if_pos rfl)), .map (plain_aloud _ _ rfl)]
/-- Each order names zero pieces and zero points alone. -/
theorem plain_network (x N) : Plain (network C (cheat C k t) x N) := by
  rcases x with z | (_ | _ | _ | _ | _ | b | _ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := named) (Sum.inl z))
  · exact .seq (plain_aloud _ _ rfl) fun _ => .seq (plain_naming ..) fun _ => .pure (n := 0) trivial
  iterate 4 exact .map (plain_play _)
  · exact .foldlM (a := 0) (fun _ _ => .seq (plain_making ..) fun _ => .seq (plain_naming ..) fun _ => .pure (n := 0) trivial) _ _
  · refine .seq (plain_tell ..) (b := 0) fun _ => ?_
    dsimp only
    split
    exacts [.seq (plain_play _) fun _ => .pure (n := 0) trivial, .pure trivial]
  · exact .seq (.each (a := 0) fun j => by split; exacts [plain_honest .., .pure trivial]) fun _ => .seq (plain_tell ..) fun _ => .pure (n := 0) trivial
  · exact .seq (Cost.forM (a := 0) (fun j => plain_notice ..) _) fun _ => plain_tell ..
  · refine .seq (.each (a := 0) fun j => by split; exacts [.map (plain_judged ..), .pure trivial]) (b := 0) fun _ =>
      .seq (plain_tell ..) (b := 0) fun y => .map (.each (a := 0) fun j => ?_)
    split
    · cases y.1 j
      · exact .pure trivial
      · rw [Option.elim_some]; split; exacts [.map (plain_judged ..), .pure trivial]
    · exact .pure trivial
  · exact .seq (plain_play _) fun _ => .seq (plain_tell ..) fun _ => .pure (n := 0) trivial
  · exact .map (plain_play _)
/-- This weight marks each call that names a piece other than zero. -/
theorem odd_le (x : Bytes ⊕ X.Move) : odd x ≤ named x := by
  rcases x with _ | x
  · exact le_rfl
  cases x <;> first | exact le_rfl | exact Nat.zero_le _
/-- Beside these cheaters, a made attempt and a made kit give a refusal with a chance of at most 0.44. -/
theorem cheat_refused_le {key : Key} {a κ : Name} {c : Chal} (F : Finset p.Party) (Q : ℕ) (hp : PassRate) (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4)
    (hk : KeyTest key.2) (hc : Fit c) (H ν next n) :
    mean (ends C (cheat C k t) F Q H ν key next n) (fun r => refusal key a κ c r.2.1.2.1.desk.book r.2.1.2.2) ≤ .ofReal 0.44 := by
  refine (mean_ends C F Q _ H ν next n fun r => refusal key a κ c r.2.2.1.desk.book r.2.2.2).trans ?_
  rw [Signs.played_eq]
  exact (most_potential (φ := fun s : X.State => refusal key a κ c s.2.1.desk.book s.2.2) (most_holders C F Q)
    (Cost.serve (w := fun _ => 0) (fun x N => (plain_network x N).lighter odd_le) (takes_zero _) _) _).trans (refusal_start hp ok h1 h2 hk hc)

end RobustTables.Witness.Names
