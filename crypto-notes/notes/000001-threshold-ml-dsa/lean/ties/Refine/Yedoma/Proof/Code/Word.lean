import Refine.SeedEngine.Proof.Full.Even
import Refine.SeedEngine.Proof.Full.Adds
/-! # Only guard and seal change the word of a program -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Full
open seed_engine.program hiding Ring Unit
open Build (Makes need addStep told)

def wordOf (P : Plan) : Option Bool := P.seals.map (·.on)
structure Says (k : Option Bool) (c : Program) : Prop where (word : wordOf c.plan = k)
variable {c d : Program} {K : Option Bool}
namespace Says
variable (h : Says K c)
include h
theorem same (e : d.plan.seals = c.plan.seals := by rfl) : Says K d := ⟨by rw [wordOf, e]; exact h.word⟩
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, Says K d → Says K (f x d).2) (l : List α) : Says K (l.mapM (m := Makes) f c).2 := by
  induction l generalizing c with
  | nil => exact h
  | cons x l ih => rw [List.mapM_cons]; exact ih (hf x c h)
theorem need (p : Prop) : Says K (need c p) := h.same
theorem addStep (s : Step) : Says K (addStep s c).2 := ⟨by
  refine Eq.trans ?_ h.word
  show (Build.enrolled c.plan).map _ = _
  rw [Build.enrolled, Option.map_map, wordOf]
  exact congrArg (Option.map · _) (funext fun S => by simp only [Function.comp]; split <;> rfl)⟩
theorem told (s : Step) : Says K (told s c).2 := addStep (c := (Build.addShown _ _ _ _ c).2) h.same _
theorem drawn (u y r k b) : Says K (drawn u y r k b c).2 := h.same
theorem apart (u r k s o) : Says K (apart u r k s o c).2 := h.same
theorem maskedIn (s : Step) (y k a) : Says K (maskedIn s y k a c).2 :=
  addStep (c := (addNodes _ (Build.addShown _ _ _ _ (Full.drawnIn _ _ _ _ _ _ c).2).2).2) h.same _
theorem addLine (r k f w u s i) : Says K (Build.addLine r k f w u s i c) := h.same
theorem addRow (L : Line) : Says K (addRow L c) := h.same
theorem masked (s : Step) (y k) : Says K (masked s y k c).2 := h.maskedIn ..
theorem keepIn (f U t a) : Says K (keepIn f U t a c).2 := ((h.need _).maskedIn ..).addLine ..
theorem keepDot (x U t) : Says K (keepDot x U t c).2 := ((h.need _).masked ..).addRow _
theorem levels (r U l w) : Says K (levels r U l w c).2 :=
  h.mapM (fun b : ℕ × ℕ => Full.level r U b.1 (w + 1 + b.2)) (fun _ _ e => e.masked ..) _
theorem lastMask (r U l w) : Says K (lastMask r U l w c).2 := by
  unfold Full.lastMask
  split
  exacts [h, (h.drawn ..).told _]
theorem folds (P among after R) : Says K (Full.folds P among after R c).2 := by
  refine mapM (((h.levels ..).lastMask ..).apart ..) _ (fun s d e => ?_) _
  split
  exacts [e.apart .., e]
theorem runCheck (r : Usize) : Says K (runCheck r c).2 := by
  have s : Says K (settle c) := h.same
  unfold Full.runCheck
  dsimp only
  generalize Full.settle c = d at *
  have a (l : List (Batch.Ring × Batch.Ring × ℕ)) (x : Program) (hx : Says K x) :=
    hx.mapM (Full.folds d.plan (uncovered d) r.val) (fun _ _ e => e.folds ..) l
  exact ⟨(a _ _ (need (c := { d with slot := _, growth.covered := _ }) s.same _)).word⟩
theorem late (e r) : Says K (late e r c).2 := by
  unfold Full.late
  dsimp only
  have a (x U t) (y : Program) (hy : Says K y) (s : Usize) (L : Line) : Says K (Full.addRow L { (Full.keepDot x U t y).2 with slot := s }) := by
    have := hy.keepDot x U t
    generalize Full.keepDot x U t y = z at *
    exact this.same
  exact a _ _ _ _ (need (c := { c with slot := _, growth.ahead := _ }) h.same _) _ _
theorem call (x : Call) (hx : x.Ok c) (hg : ∀ U l, x ≠ .first (.guard U l)) (hs : ∀ b, x ≠ .first (.seal b)) (g : x ≠ .grow) : Says K (x.next c) := by
  cases x
  case first x =>
    cases x <;> simp only [Call.next, Build.Call.next]
    case guard U l => exact absurd rfl (hg U l)
    case «seal» b => exact absurd rfl (hs b)
    case checkRing | sourceUp | sourceDown | sourceSmall | low | keepUnder => exact hx.elim
    case paired =>
      unfold Full.paired; dsimp only; split
      exacts [h.apart .., (h.apart ..).apart ..]
    case sourceInAll => exact h.mapM _ (fun _ _ e => e.apart ..) _
    case input => exact (h.need _).masked ..
    case keep => exact h.keepIn ..
    case «open» => exact ((h.need _).told _).addLine ..
    case note => exact (h.need _).told _
    case loose => exact ((h.need _).drawn ..).addStep _
    case sum => exact h.told _
    case cut => exact addStep (c := (Build.addShown _ _ _ _ (Build.addShown _ _ _ _ (Build.need c _)).2).2) h.same _
    all_goals exact h.same
  case grow => exact absurd rfl g
  all_goals simp only [Call.next]
  case keepIn => exact h.keepIn ..
  case openParts | openDot => exact ((h.need _).told _).addRow _
  case early => exact ⟨((h.need _).told _).word⟩
  case keepDot => exact h.keepDot ..
  case late e r => exact h.late e r
  case check r => exact h.runCheck r
  all_goals exact h.same
end Says
/-- A longer plan keeps the guards and the list of sealed places. -/
theorem extends_seals {P Q : Plan} (h : ExtendsSeals Q P) :
    guarding Q = guarding P ∧ ∀ S ∈ P.seals, ∃ T ∈ Q.seals, S.forced.val <+: T.forced.val := by
  unfold ExtendsSeals at h
  unfold guarding
  cases x : Q.seals <;> cases y : P.seals <;> simp_all

end Refine.Yedoma.Joined
