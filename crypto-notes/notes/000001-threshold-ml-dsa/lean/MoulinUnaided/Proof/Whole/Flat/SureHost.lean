import Moulin.Proof.Majority.Sure.LastHost
import MoulinUnaided.Proof.Shared.OneNameLowEngine
import MoulinUnaided.Proof.Shared.OneNameLowHost
import MoulinUnaided.Proof.Whole.Flat.SureSplit
import MoulinUnaided.Proof.Whole.Flat.TwoLine
import MoulinUnaided.Whole.Parts.Caps
open Common.Hop Moulin.Proof.Taken.Grant MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Parts.Sizes MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Listed
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task Mid Top Move)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Whole.CrsLayer (Tell Cell2 pledges)
open MoulinUnaided.Engine.Shared.Sides (act)
open MoulinUnaided.Whole.StrongWin.Flat (law_beside bind_over only_of)
open Moulin.Proof.Taken.Grant (Path)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Real.Firm (adds)
open MoulinUnaided.Whole.Parts (rules)
open Common.Hop (raise)
export MoulinUnaided.Whole.Lines.Listed (flat line apart Splits)
variable {G : Setup} {α β : Type}

abbrev posted (G : Setup) := Firm.booked (G := G) true fun (_ : Unit) _ _ => pure false
def Mild : Moulin.Engine.Top (Lower G) → Prop | .base y => ∀ s l, adds y.1 s l = l | _ => True
theorem path_beside {p : Mid (Lower G) β} {P} (hp : Moulin.Proof.Taken.Grant.Path Mild p P) (z : CheckKeys.Post G) (l : Book) :
    (ofCoins p).serve (posted G).around (z, l) = (fun r => (r.1, r.2, l)) <$> (ofCoins p).serve (bare G).around z := by
  induction p generalizing z with
  | ret b => rfl
  | coin q k ih => exact congrArg (Prog.draw _) (funext fun b => ih b (hp b) z)
  | ask x k ih =>
    have e : (posted G).around x (z, l) = (fun r => (r.1, r.2, l)) <$> (bare G).around x z := by
      cases x with
      | base y => exact congrArg (fun l' => (fun r => (r.1, r.2, l')) <$> (bare G).answer y z) (hp.1 _ l)
      | draw => rfl
      | enter => rfl
    show (posted G).around x (z, l) >>= _ = _ <$> ((bare G).around x z >>= _)
    rw [e]
    exact bind_over _ _ _ _ _ fun r => ih r.1 (hp.2 _) r.2
def told : Tell (ProtocolLayer.face G) (ComKeys (eng G)) Unit → Under G → Book → Book
  | .move (.base y), w, l => adds y.1 (seven w.2) l
  | _, _, l => l
theorem act_beside (nb S) (y : Move (Lower G)) (w : Under G) (l : Book) :
    (ofCoins (act (rules G nb) S y w.1)).serve (posted G).around (w.2, l) =
      (fun r => (r.1, r.2, told (.move y) w l)) <$> (ofCoins (act (rules G nb) S y w.1)).serve (bare G).around w.2 := by
  have calm (hb : ∀ x, y ≠ .base x) (hg : ∀ c v, y ≠ .pass c v) : Moulin.Proof.Taken.Grant.Path Mild (act (rules G nb) S y w.1) fun _ => True :=
    (Name.real_calm (W := Unit) (rules G nb) (F := Lower G) (S := fun q : Join.Ask G × _ => ∀ s l, adds q.1 s l = l) (fun _ => []) S y hg
      (fun x e => (hb x e).elim) fun _ _ => ⟨fun _ _ => rfl, fun _ => trivial⟩).mono (fun x h => by cases x <;> trivial) fun _ _ => trivial
  cases y with
  | base x =>
    simp only [act, Engine.Shared.answer, Moulin.Engine.answer]
    split
    · exact bind_over ((bare G).answer x w.2) _ _ _ _ fun _ => rfl
    · next n => rcases x with ⟨x | _ | _, _⟩ <;> first | rfl | exact (n ⟨x, rfl⟩).elim
  | pass c v =>
    refine path_beside (P := fun _ => True) ?_ _ l
    simp only [act, Engine.Shared.answer, Moulin.Engine.answer]
    split
    swap
    · trivial
    next a e =>
    split
    swap
    · trivial
    simp only [real, Moulin.Engine.real]
    cases w.1.entry (rules G nb) noStr a
    exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  | _ => exact path_beside (calm nofun nofun) _ l
variable (k : Places) (g : Table G) (nb : ℕ) (last : α → State G → Book → X Bool)
def cell' (y : Tell (ProtocolLayer.face G) (ComKeys (eng G)) Unit) (w : Under G × Book) : PMF (y.Reply × Under G × Book) :=
  (cell g nb y w.1).map fun r => (r.1, r.2, told y w.1 w.2)
def noted : Ask G → St G → Book → Book
  | .move (.base (.inl y)), z, l => adds y (seven z.2.2) l
  | _, _, l => l
def Unbased : Tell (ProtocolLayer.face G) (ComKeys (eng G)) Unit → Prop | .move (.base _) => False | _ => True
theorem law_noted {y : Ask G} {u} {p : Prog (Tell (ProtocolLayer.face G) (ComKeys (eng G)) Unit) Tell.Reply (Reply y × _)}
    (hp : p = lay k nb true y u ∨ p = lay k nb false y u ∨ ∃ x, p = layAt nb x y u) (w : Under G) (l : Book) :
    lawWith (cell' g nb) p (w, l) = (lawWith (cell g nb) p w).map fun r => (r.1, r.2, noted y (u, w) l) := by
  have calm (h : Only Unbased p) : lawWith (cell' g nb) p (w, l) = (lawWith (cell g nb) p w).map fun r => (r.1, r.2, l) :=
    law_beside (fun x s hx => by rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact hx.elim) h w
  have reply (c r h q) : Only Unbased (layAt nb 0 (.move (.reply c r h q)) u) :=
    only_of (Name.only_reply _ _ _ _ (fun y e _ => by cases y <;> first | trivial | exact (e _ rfl).elim) trivial (fun _ => trivial)
      (fun _ _ _ _ => trivial) ..)
  rcases y with ((y | _) | _ | _ | _ | _ | _ | _) | _
  case move.base.inl =>
    have : p = (fun y => ((y, []), u)) <$> call (Tell.move (.base (y, none))) := by rcases hp with h | h | ⟨_, h⟩ <;> exact h
    rw [this, law_map, law_map, law_call, law_call, cell', PMF.map_comp, PMF.map_comp]; rfl
  case move.reply => rcases hp with rfl | rfl | ⟨_, rfl⟩; all_goals exact calm (reply ..)
  all_goals
    refine calm ?_
    rcases hp with rfl | rfl | ⟨_, rfl⟩ <;>
      simp only [lay, layAt, CrsLayer.Any.layer, CrsLayer.layer] <;>
      repeat' first
        | trivial | exact ⟨trivial, fun _ => trivial⟩ | exact fun _ => trivial | refine Only.map _ ?_ | refine Only.bind ?_ fun _ => ?_ | split
def full (strict : Bool) (z : St G × Book) : (flat k nb last strict).σ := ((z.1.1, z.1.2.1, (z.1.2.2, z.2), none, fun _ => none, false), ())
def fullAt (x : Fin 128) (z : St G × Book) : (line nb last x).σ := ((z.1.1, z.1.2.1, (z.1.2.2, z.2), none, fun _ => none, false), ())
theorem fixed_beside (p : X β) : fixed g.inner ((Firm.booked true last).beside (R := Cell2 (eng G)) p) = fixed g.ora p := fixed_via (fun _ => rfl) p
theorem around_eq : (Firm.booked true last).around = (posted G).around := funext fun x => by cases x <;> rfl
def step' (strict : Bool) (y : Ask G) (z : St G × Book) : PMF (Reply y × St G × Book) :=
  (step k g nb strict y z.1).map fun r => (r.1, r.2, noted y z.1 z.2)
theorem host_flat (strict : Bool) (y : Ask G) (z : St G × Book) : fixed g (raise ((flat k nb last strict).host y (full k nb last strict z))) =
    (step' k g nb strict y z).map fun r => (r.1, full k nb last strict r.2) := by
  refine (congrArg (fixed g) (raise_map ..)).trans ((Hop.fixed_map ..).trans ?_)
  refine (congrArg (PMF.map _) ((fixed_inner g _).trans (congrArg (PMF.map _) ((Hop.fixed_map ..).trans
    (congrArg (PMF.map _) ((fixed_serve ..).trans (lawWith_embed (h' := cell' g nb)
      (fun w : Under G × Book => (w.1.1, (w.1.2, w.2), none, fun _ => none, false)) (fun q w => ?_) _ (z.1.2, z.2)))))))).trans ?_
  · rw [cell', PMF.map_comp]
    rcases q with y | ⟨j, t, _ | _⟩ | p | _ | _ | s | (b | _) | m
    iterate 3
      refine (Hop.fixed_map ..).trans ?_
      refine (congrArg (PMF.map _) (fixed_beside g last _)).trans (Eq.symm ((PMF.map_comp ..).trans ?_))
      rw [around_eq]
      erw [act_beside nb _ _ w.1 w.2, Hop.fixed_map, PMF.map_comp]; rfl
    all_goals exact Eq.symm ((PMF.pure_map _ _).trans rfl)
  · erw [law_noted k g nb (y := y) (u := z.1.1) (by cases strict; exacts [.inr (.inl rfl), .inl rfl])]
    erw [step', step, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem host_line (x : Fin 128) (y : Ask G) (z : St G × Book) : fixed g (raise ((line nb last x).host y (fullAt nb last x z))) =
    (stepAt g nb x y z.1).map fun r => (r.1, fullAt nb last x (r.2, noted y z.1 z.2)) := by
  refine (congrArg (fixed g) (raise_map ..)).trans ((Hop.fixed_map ..).trans ?_)
  refine (congrArg (PMF.map _) ((fixed_inner g _).trans (congrArg (PMF.map _) ((Hop.fixed_map ..).trans
    (congrArg (PMF.map _) ((fixed_serve ..).trans (lawWith_embed (h' := cell' g nb)
      (fun w : Under G × Book => (w.1.1, (w.1.2, w.2), none, fun _ => none, false)) (fun q w => ?_) _ (z.1.2, z.2)))))))).trans ?_
  · rw [cell', PMF.map_comp]
    rcases q with y | ⟨j, t, _ | _⟩ | p | _ | _ | s | (b | _) | m
    iterate 3
      refine (Hop.fixed_map ..).trans ?_
      refine (congrArg (PMF.map _) (fixed_beside g last _)).trans (Eq.symm ((PMF.map_comp ..).trans ?_))
      rw [around_eq]
      erw [act_beside nb _ _ w.1 w.2, Hop.fixed_map, PMF.map_comp]; rfl
    all_goals exact Eq.symm ((PMF.pure_map _ _).trans rfl)
  · erw [law_noted (.upTo 0) g nb (y := y) (u := z.1.1) (.inr (.inr ⟨x, rfl⟩))]
    erw [stepAt, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
def win (a : α) (z : St G × Book) : ℝ≥0∞ := fixed g.ora (last a (seven z.1.2.2) z.2) true
theorem last_flat (strict : Bool) (a : α) (z : St G × Book) :
    fixed g (raise ((flat k nb last strict).last a (full k nb last strict z))) true = win g last a z := by
  refine (congrArg (fun p => fixed g p true) (raise_bind ..)).trans ?_
  rw [Hop.fixed_bind]
  erw [fixed_inner, Hop.fixed_map, fixed_beside]
  erw [PMF.map_comp, PMF.bind_map]
  exact congrArg (· true) ((congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure (Bool.and_true b))).trans (PMF.bind_pure _))
theorem last_line (x : Fin 128) (a : α) (z : St G × Book) :
    fixed g (raise ((line nb last x).last a (fullAt nb last x z))) true = win g last a z := by
  refine (congrArg (fun p => fixed g p true) (raise_bind ..)).trans ?_
  rw [Hop.fixed_bind]
  erw [fixed_inner, Hop.fixed_map, fixed_beside]
  erw [PMF.map_comp, PMF.bind_map]
  exact congrArg (· true) ((congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure (Bool.and_true b))).trans (PMF.bind_pure _))
end MoulinUnaided.Whole.Marking.Spot.Listed
