import Graupel.Turns.Crew.Proof.Named
import Graupel.Turns.Crew.Proof.Pass.Base
/-! # Graupel by turns, the count at a pass: openers may be read by party, batch and attempt -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice)
variable {α : Type} {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (aim : Aim F Z (α × Noted))

def played (named : Bool) (A : Adversary F Z α) : Here Bool :=
  Hop.play ((fun y => (y.1, (y.2, ()), [])) <$> opening F Z C oraCell) (keeping (tabledHost F Z C named)) (judged F Z aim) A
theorem reads_whole (A) : Logs (fun _ l => ∃ s : Party → State E, Reads s l) (played F Z C aim false A) [] := by
  have ora {γ : Type} (p : Prog Graupel.Oracle Graupel.Oracle.Ans γ) : Only Unnamed (p.via oraCell) :=
    (only_true p).via fun _ _ => only_call trivial
  refine Logs.bind (P := fun y l => Reads y.2.1.1.state l) ?_ fun y l u => Logs.bind (logs_serve
    (I := fun (g : (Conf F Z × Unit) × Noted) l => Reads g.1.1.state l) ?_ _ _ _ u) fun z l v => ?_
  · refine ((Only.logs (P := Unnamed) (ora _).map []).leaves (leaves_opening F Z C oraCell)).map fun y l u => ?_
    obtain ⟨_, _, e⟩ := u.2.1.2
    exact ⟨fun i => by rw [show y.2.state = _ from e], 0, fun c m => .inl ((u.1 c m).resolve_left nofun)⟩
  · rintro x ⟨⟨g, _⟩, n⟩ l u
    refine Logs.map (P := fun y l' => Reads y.2.1.state l') ?_ fun _ _ => id
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact Logs.map (P := fun _ l' => Reads g.state l') (Logs.map (u.plain (plain_oracles z)) fun _ _ => id) fun _ _ => id
    · rw [tabledHost, hosting_step]
      split_ifs
      swap; · exact u
      cases input Z (g.state i : State E).secrets x with
      | none => exact (congrArg (Reads · l) (update_eq_self ..)).mpr u
      | some y =>
        exact Logs.map (P := fun y l' => Reads (update g.state i y.1.2) l')
          (Logs.map (adds_step F Z C (g.state i) r y l) fun _ _ v => u.step v.1 v.2.1 v.2.2) fun _ _ => id
    · exact u
    · exact x.elim
  · exact Logs.map (v.plain ((only_true _).via (f := fun y => oraCell (.H y)) fun _ _ => only_call trivial)) fun _ _ w => ⟨_, w⟩
theorem whole_byName (A) : (played F Z C aim false A).via byName = played F Z C aim true A := by
  unfold played
  rw [via_play]
  refine congrFun (congr (congr (congrArg Hop.play ?_) ?_) ?_) A
  · exact (Hop.via_map ..).trans (congrArg _ (opening_via ..))
  · funext x g
    refine (keeping_via ..).trans (congrArg (keeping · x g) (funext fun x => funext fun g => (hosting_via ..).trans ?_))
    congr 1
    · funext z _ u; exact (Hop.via_map ..).trans (congrArg _ (via_plain (plain_oracles z)))
    · funext r x s _ u
      exact (Hop.via_map ..).trans (congrArg _ ((via_twice ..).trans (congrArg (Prog.via · _) (funext (answers_byName F C _)))))
  · funext a g
    exact (Hop.via_map ..).trans (congrArg _ (via_twice ..))
theorem named (A : Adversary F Z α) : (tabled F Z C aim false).chance A ≤ (tabled F Z C aim true).chance A := by
  have logs := (reads_whole F Z C aim A).mono fun _ _ ⟨_, u⟩ => matched_names u
  have swap := Moment.rename_eq Cells.dist ((played F Z C aim false A).via lift) [] (fun _ => none) (fun _ => none)
    ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [show [] = List.map tag [] from rfl, rest_eq false _ _ logs, rest_eq true _ _ logs] at swap
  have one := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) _ back (played F Z C aim false A)
    place_injective map_back
  have two := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) (fun c => (c, .inl ())) (fun _ => id)
    (played F Z C aim true A) (fun _ _ e => congrArg Prod.fst e) fun _ => PMF.map_id _
  have e : (played F Z C aim false A).via (direct true) = (played F Z C aim true A).via fun c => id <$> call (c, .inl ()) := by
    refine Eq.trans ?_ (congrArg (Prog.via _) (whole_byName F Z C aim A))
    refine Eq.trans ?_ (via_twice byName (fun c => id <$> call (R := fun z : Spots => z.1.Ans) (c, .inl ())) _).symm
    exact congrArg (Prog.via · (played F Z C aim false A)) (funext fun c => rfl)
  refine (chance_on ..).trans_le (le_of_eq (Eq.trans ?_ (chance_on ..).symm))
  exact congrArg ENNReal.toReal ((congrArg (· true) one).symm.trans (swap.trans ((congrArg (lazy _ · _ true) e).trans
    (congrArg (· true) two))))
end Graupel.Turns.Crew.Pass
