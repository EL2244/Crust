import Graupel.Adaptive.Keygen.Proof.Mirrors.Points
import Graupel.Adaptive.Keygen.Proof.Step
import Graupel.Keygen.Whole.Proof.Mirrors.Step
/-! # One step of the real party and of its stand-in -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Mirror
open Classical Finset Function Common _root_.Graupel.Adaptive.Keygen.One
open Graupel.Keygen.Whole (Held Point View Reply Message Coin Public Lead Others Same follows sameForms sameUploads)
open Graupel.Keygen.Whole.Mirror (Sound TrueCoins takes_sound share_same rows_congr map_same of_left)
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
variable {T N : ℕ} {h : Party} {P : Public}

/-! ## The drawn answers -/
theorem part_left {_ : DecidableEq Ask} {_ : DecidableEq (Oracle ⊕ Keygen.Whole.Stream)} (t : Answers) (z : Oracle) (a) :
    part (update t (.inl (.inl z)) a) = update (part t) (.inl z) a := by
  funext y
  rcases y with y | y
  · by_cases e : y = z
    · subst e; rw [update_self]; exact update_self ..
    · rw [update_of_ne fun c => e (Sum.inl.inj c)]; exact update_of_ne (fun c => e (Sum.inl.inj (Sum.inl.inj c))) ..
  · rw [update_of_ne Sum.inr_ne_inl]; exact update_of_ne Sum.inr_ne_inl ..
theorem part_right {_ : DecidableEq Ask} {_ : DecidableEq (Oracle ⊕ Keygen.Whole.Stream)} (t : Answers) (z : Keygen.Whole.Stream) (a) :
    part (update t (.inr z) a) = update (part t) (.inr z) a := by
  funext y
  rcases y with y | y
  · rw [update_of_ne Sum.inl_ne_inr]; exact update_of_ne Sum.inl_ne_inr ..
  · by_cases e : y = z
    · subst e; rw [update_self]; exact update_self ..
    · rw [update_of_ne fun c => e (Sum.inr.inj c)]; exact update_of_ne (fun c => e (Sum.inr.inj c)) ..
theorem part_planted (P : Public) : part (planted P) = P.planted := by
  have none : part (fun _ => none) = fun _ => none := by funext y; cases y <;> rfl
  rw [planted, part_right, part_right, part_right, opened, part_left, part_left, part_left, none]
  rfl

/-! ## Lost states -/
variable (P) in
/-- Party h has sent on a view with a false coin, or it has stopped. -/
def Doomed (s : Solo) : Prop := (∃ ι v, s.sent ι = some v ∧ ¬ TrueCoins P ι v) ∨ s.round = 0
/-- No change is made on true coins in such a state. -/
theorem doomed_coin {s : Solo} {t : Answers} (o : Orderly T N h s t) (l : s.round = 31) (e : Settled T s t s.view)
    (d : Doomed P s) : s.view.coin ≠ P.coin := by
  intro c
  obtain ⟨ι, v, a, d⟩ | d := d
  · obtain rfl : s.at ι = v := by rw [Solo.at, a]; rfl
    obtain ⟨k0, -, k1, -, k2, -⟩ := e.kept ι (o.range ι _ a).2.1
    exact d ⟨fun l => (k0 l).2.trans (congrFun c 0), fun l => (k1 l).1.trans (congrFun c 1), fun l => (k2 l).1.trans (congrFun c 2)⟩
  · omega
theorem doomed_after {s : Solo} {C : Finset Party} {x : Reply} {v : View} (c : ¬ TrueCoins P (s.round + 1) v) :
    Doomed P (One.after T N h C s x v).2 := by
  unfold One.after
  split_ifs
  · exact .inl ⟨_, v, update_self .., c⟩
  · exact .inr rfl

/-! ## One state under the two leads -/
variable (P) in
def Sounds (s : Solo) : Prop := ∀ ι v, s.sent ι = some v → Sound P ι v
theorem view_sound {s : Solo} {t : Answers} (o : Orderly T N h s t) (e : Sounds P s) : Sound P s.round s.view := by
  unfold Solo.view
  rcases a : s.sent s.round with _ | v
  · by_cases l : 23 ≤ s.round
    · have := (o.now l).2; rw [a] at this; cases this
    · exact ⟨by omega, by omega, by omega⟩
  · exact e _ _ a
section
variable (L : Lead) (φ ε : Party → Point) (s : Solo) (X : Held)
/-- The state s with the draws of the real party, and with the draws of the stand-in. -/
def left : Solo := { s with draw := L.draw, given := fun j => s.given j + (φ j + ε j), lift := 0, held := X }
def right : Solo := { s with draw := L.draw, lift := φ, held := X }
end
variable {L L' : Lead} {φ ε : Party → Point} {C B : Finset Party} {s : Solo} {ω : Fin 4 → Coin} {R : Others}
  (hS : Same P L L') (hs : Shift T N h P C L.draw.dealt L'.draw.dealt φ ε)
include hs
theorem point_same (X X' : Held) {i : Party} (m : i ∈ C) : (left L φ ε s X).point i = (right L' φ s X').point i := by
  show s.given i + (φ i + ε i) + 0 = s.given i + φ i
  rw [hs.fallen i m, add_zero, add_zero]
theorem share_eq (X X' : Held) (i : Party) : ((left L φ ε s X).point i).1 = ((right L' φ s X').point i).1 := by
  show (s.given i).1 + ((φ i).1 + (ε i).1) + 0 = (s.given i).1 + (φ i).1
  rw [hs.shares i, add_zero, add_zero]
theorem list_same (e : Sounds P s) (X X' : Held) (i : Party) : (left L φ ε s X).list i = (right L' φ s X').list i := by
  show (s.sent 28).map (fun v => v.list (s.given i + (φ i + ε i))) = (s.sent 28).map fun v => v.list (s.given i)
  rcases a : s.sent 28 with _ | v
  · rw [Option.map_none, Option.map_none]
  · rw [Option.map_some, Option.map_some, list_plus, hs.lists v ((e _ _ a).weights le_rfl), add_zero]
theorem note_left (sub : B ⊆ C) (X : Held) (x : Reply) :
    (left L φ ε s X).note T N h B x = left L φ ε ((right L' φ s 0).note T N h B x) X := by
  cases x with
  | opened came c n =>
    have e (y y' : Party → Point) (c : y = y') :
      (⟨L.draw, y, 0, X, s.round, s.sent, s.changed⟩ : Solo) = ⟨L.draw, y', 0, X, s.round, s.sent, s.changed⟩ := c ▸ rfl
    exact e _ _ (hs.dealt sub n s.given)
  | _ => rfl
omit hs in
theorem note_right (X : Held) (x : Reply) : (right L' φ s X).note T N h B x = right L' φ ((right L' φ s 0).note T N h B x) X := by
  cases x <;> rfl
include hS
omit hs in
theorem passes_same (X X' : Held) {v : View} {ι : ℕ} (hv : Sound P (ι + 1) v) :
    (left L φ ε s X).Passes T v ι ↔ (right L' φ s X').Passes T v ι := by
  unfold Solo.Passes
  split
  · rfl
  · simp only [left, right]
    rw [hv.bits le_rfl, (sameUploads P L L' hS).2.1]
  all_goals rfl
theorem message_same (sub : B ⊆ C) (X : Held) {v : View} {ι : ℕ} (hv : Sound P ι v) :
    ((left L φ ε s (L.whole ω R + X)).send T N h B ι v).1 = ((right L' φ s (L'.whole ω R + X)).send T N h B ι v).1 := by
  have hU := sameUploads P L L' hS
  have share := share_same sameForms sameUploads hS ω R hv X (if h = 0 then 1 else 0)
  have points : (fun c => if c ∈ B ∧ c.val < N ∧ c ∉ follows T N h then (left L φ ε s (L.whole ω R + X)).point c else 0) =
      fun c => if c ∈ B ∧ c.val < N ∧ c ∉ follows T N h then (right L' φ s (L'.whole ω R + X)).point c else 0 :=
    funext fun c => ite_congr rfl (fun m => point_same hs _ _ (sub m.1)) fun _ => rfl
  unfold Solo.send
  dsimp only
  rw [points]
  simp only [left, right, share]
  refine ite_congr rfl (fun e => ?_) fun _ => ite_congr rfl (fun e => ?_) fun _ => rfl
  · rw [rows_congr (T' := P.table) (hv.table e.ge), rows_congr (T' := P.table) (hv.table e.ge), hU.1]
  · rw [hv.bits e.ge, hU.2.1]
omit hs in
theorem ready_same (X : Held) (hv : Sound P s.round s.view) :
    (left L φ ε s (L.whole ω R + X)).Ready N h ↔ (right L' φ s (L'.whole ω R + X)).Ready N h := by
  refine and_congr Iff.rfl (and_congr_right fun (l : s.round = 31) => ?_)
  have := share_same sameForms sameUploads hS ω R (l ▸ hv) X 0
  simp only [View.share, Prod.mk.injEq, true_and] at this
  show s.view.check (L.whole ω R + X) + _ = 0 ↔ s.view.check (L'.whole ω R + X) + _ = 0
  rw [this]
  rfl
omit hS hs in
variable (P L L' φ ε) in
/-- The first result is lost, or the two results are those of one state under the two leads. -/
def Alike (X X' : Held) (y y' : (Option Message × Solo) × Answers) : Prop :=
  Doomed P y.1.2 ∨ y.1.1 = y'.1.1 ∧ y.2 = y'.2 ∧ ∃ s, Sounds P s ∧ y.1.2 = left L φ ε s X ∧ y'.1.2 = right L' φ s X'
theorem after_alike (sub : B ⊆ C) (e : Sounds P s) (X : Held) (x : Reply) {v : View} (hv : Sound P (s.round + 1) v) (t : Answers) :
    Alike P L L' φ ε (L.whole ω R + X) (L'.whole ω R + X) (One.after T N h B (left L φ ε s (L.whole ω R + X)) x v, t)
      (One.after T N h B (right L' φ s (L'.whole ω R + X)) x v, t) := by
  have same := passes_same (T := T) (φ := φ) (ε := ε) (s := s) hS (L.whole ω R + X) (L'.whole ω R + X) hv
  unfold One.after
  by_cases p : (left L φ ε s (L.whole ω R + X)).Passes T v s.round
  · rw [if_pos (by exact p), if_pos (by exact same.1 p), note_right (L'.whole ω R + X), note_left hs sub]
    refine .inr ⟨congrArg some (message_same hS hs sub X hv), rfl,
      (((right L' φ s 0).note T N h B x).send T N h B (s.round + 1) v).2, fun ι u a => ?_, rfl, rfl⟩
    rw [send_sent, note_sent, update_apply] at a
    split_ifs at a with c
    · cases a; exact c ▸ hv
    · exact e _ _ a
  · rw [if_neg (by exact p), if_neg (by exact mt same.2 p)]
    exact .inl (.inr rfl)
theorem step_alike (sub : B ⊆ C) (e : Sounds P s) (X : Held) (x : Reply) {t : Answers}
    (o : Orderly T N h (left L φ ε s (L.whole ω R + X)) t) (g : Grows (planted P) t) :
    Coupled (Alike P L L' φ ε (L.whole ω R + X) (L'.whole ω R + X)) 1 0
      (lawWith (ro dist) ((left L φ ε s (L.whole ω R + X)).step T N h B x) t)
      (lawWith (ro dist) ((right L' φ s (L'.whole ω R + X)).step T N h B x) t) := by
  by_cases l : s.round = 31
  · rw [step_last (s := left ..) l, step_last (s := right ..) l]
    exact Coupled.pure (.inr ⟨rfl, rfl, s, e, rfl, rfl⟩)
  rcases a : s.view.take s.round x with _ | p
  · rw [step_none (s := left ..) a, step_none (s := right ..) a]
    exact Coupled.pure (.inr ⟨rfl, rfl, s, e, rfl, rfl⟩)
  rw [step_some (s := left ..) l a, step_some (s := right ..) l a, lawWith_map, lawWith_map]
  refine map_same _ fun y hy => ?_
  by_cases c : TrueCoins P (s.round + 1) y.1
  · refine after_alike hS hs sub e X x (takes_sound (takes_of_mem a hy) ?_ (view_sound (s := left ..) o e) c) _
    exact part_planted P ▸ (g.trans (grows_law _ _ y hy)).part
  · exact .inl (doomed_after (s := left ..) c)
end Graupel.Adaptive.Keygen.Mirror
