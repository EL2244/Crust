import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Joined.Statement.Draws
-- A copy of `Glaze.Joined.Proof.Draws.Logs` at the constants of ML-DSA-87.
/-! # The verdict and the caps read the same log with other draws -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {D : Draws Γ.R}
/-- The same log, read beside exact draws. -/
def relog (w : Log (D.argued S).scheme) : Log (argued Γ S).scheme := ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
variable (Qa Qs : ℕ) (w : Log (D.argued S).scheme)
theorem started_eq : w.Started = (relog w).Started := by
  funext i n t
  simp only [Log.Started, relog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (relog w).Corrupt := by
  funext i
  simp only [Log.Corrupt, relog, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (relog w).Noted := by
  funext i n y
  simp only [Log.Noted, relog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
/-- The verdict reads the key, the corruptions, the commands and the notes. -/
theorem won {P P' : Below Γ} {w : Log P.scheme} {w' : Log P'.scheme} (pub : w'.pub = w.pub) (bad : w'.Corrupt = w.Corrupt) (started : w'.Started = w.Started) (noted : w'.Noted = w.Noted)
    {f : Forgery (types Γ)} (v : (P.model Qa Qs).Protects w (strictAt 0) f.origin ∧ (P.model Qa Qs).New w w.Approved false 0 f) :
    (P'.model Qa Qs).Protects w' (strictAt 0) f.origin ∧ (P'.model Qa Qs).New w' w'.Approved false 0 f := by
  have honest : (P'.model Qa Qs).Honest w' = (P.model Qa Qs).Honest w := by
    funext _ _; simp only [Model.Honest, Log.Party, bad, noted]; rfl
  have enough : (P'.model Qa Qs).Enough w' = (P.model Qa Qs).Enough w := by funext _ _; simp only [Model.Enough, honest]
  have party : w'.Party = w.Party := rfl
  have agreed {s x y} : (P'.model Qa Qs).Agreed w' s x y = (P.model Qa Qs).Agreed w s x y := by
    simp only [Model.Agreed, enough, party, started]
  have reach {s x y} (r : (P'.model Qa Qs).Reach w' s x y) : (P.model Qa Qs).Reach w s x y := by
    induction r with
    | first => exact .first
    | next _ m ih => exact .next ih (agreed ▸ m)
  have line {s x y} (r : (P'.model Qa Qs).Line w' s x y) : (P.model Qa Qs).Line w s x y := by
    induction r with
    | first => exact .first
    | next _ m c b ih => exact .next ih (agreed ▸ m) c (by simpa only [Log.Party, started, noted] using b)
  refine ⟨⟨?_, fun x r => ?_⟩, fun x l t => v.2 x (line l) ?_⟩
  · simpa only [Log.Born, Log.Party, started, noted, pub] using v.1.1
  · have := v.1.2 x (reach r)
    simp only [Model.Fit, honest] at this ⊢
    exact this
  · obtain ⟨r, e, c, hc, i, e', run, m⟩ := t
    exact ⟨r, e, c, hc, i, e', run, started ▸ m⟩
/-- The verdict reads the log alone. -/
theorem goal_eq (f) (g : Config (D.argued S).scheme) (st) :
    ((D.argued S).model Qa Qs).unapproved 0 f g = ((argued Γ S).model Qa Qs).unapproved 0 f ⟨relog g.log, st, g.shared⟩ := by
  have a := won (P := D.argued S) (P' := argued Γ S) (f := f) Qa Qs rfl (corrupt_eq g.log).symm (started_eq g.log).symm (noted_eq g.log).symm
  have b := won (P := argued Γ S) (P' := D.argued S) (f := f) Qa Qs (w := relog g.log) rfl (corrupt_eq g.log) (started_eq g.log) (noted_eq g.log)
  simp only [Model.unapproved, Model.forged, Model.valid, bind_pure_comp, Functor.map_map]
  exact congrArg (· <$> _) (funext fun y => propext ⟨fun m => ⟨⟨m.1.1, (a ⟨m.1.2, m.2⟩).1⟩, (a ⟨m.1.2, m.2⟩).2⟩, fun m => ⟨⟨m.1.1, (b ⟨m.1.2, m.2⟩).1⟩, (b ⟨m.1.2, m.2⟩).2⟩⟩)
theorem joins_eq : Below.joins (P := D.argued S) w = Below.joins (P := argued Γ S) (relog w) := by
  simp only [Below.joins, relog, List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun | .step _ _ (.inl _) .. => rfl | .step _ _ (.inr _) .. => rfl | .corrupt _ => rfl)
/-- What an event adds to the answered blocks. -/
def gives {P : Below Γ} (x : Command (types Γ) ⊕ P.In) (y : P.Out) : Option (Sid × ℕ) := x.getRight?.bind fun x => if P.responds y then P.answer x else none
theorem answers_step {P : Below Γ} (pub i run x y n l) : Below.answers (P := P) ⟨pub, .step i run x y n :: l⟩ = (gives x y).toList ++ Below.answers (P := P) ⟨pub, l⟩ := by
  rcases x with x | x
  · rfl
  · simp only [Below.answers, List.filterMap_cons, gives, Sum.getRight?, Option.bind_some]
    split <;> simp only [*, Option.toList, List.nil_append, List.singleton_append]
theorem answers_eq : Below.answers (P := D.argued S) w = Below.answers (P := argued Γ S) (relog w) := by
  obtain ⟨pub, l⟩ := w
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | corrupt => exact ih
    | step i run x y n => exact (answers_step ..).trans ((congrArg₂ (· ++ ·) (congrArg Option.toList (by unfold gives; rfl)) ih).trans (answers_step (P := argued Γ S) pub i run x y n _).symm)
theorem allows_eq : ((D.argued S).model Qa Qs).allows w = ((argued Γ S).model Qa Qs).allows (relog w) := by
  funext i run x
  cases x
  · rfl
  · simp only [Below.model, joins_eq, answers_eq]
/-- The move of the recast adversary. -/
def moved (D : Draws Γ.R) : (x : Move (D.argued S).scheme) → Prog (Move (argued Γ S).scheme) Move.Reply x.Reply
  | .oracle x => call (Q := Move (argued Γ S).scheme) (.oracle x) | .step i run x => call (Q := Move (argued Γ S).scheme) (.step i run x)
  | .ideal c x => call (Q := Move (argued Γ S).scheme) (.ideal c x) | .corrupt _ => pure none
theorem recast_eq {α : Type} (A : Adversary (D.argued S).scheme α) (x) : D.recast A x = (A (x.1, fun i => (x.2 i).map (·, {}))).via (moved D) :=
  congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)

end Glaze.Game.Joined.Redraw
