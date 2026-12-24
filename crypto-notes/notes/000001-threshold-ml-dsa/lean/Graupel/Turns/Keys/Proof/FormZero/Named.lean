import Graupel.Turns.Crew.Proof.Named
import Graupel.Turns.Keys.Proof.FormZero.Runs
/-! # After key generation, form 0 by turns: openers may be read by party, batch and attempt -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice)
open Graupel.Turns.Crew (Sizes Aim Here Cells Conf Logs Only Reads Unnamed Spots only_true only_call logs_serve plain_oracles back
  via_plain rest_eq)
open Graupel.Turns.Crew.Pass (Noted tabledHost)
namespace Names
variable {α : Type} {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (o : Origin) (C : Finset Party) (aim : Aim F Z (α × Noted))

def played (named : Bool) (A : Player o (Crew.scheme F Z) Tamper.Change α) : Here Bool :=
  Runs.run (dealt F Z C) o C Crew.oracles () (tabledHost F Z C named) (noting F Z Tamper.Release.Opens) (judged F Z aim) false
    (fun _ u => u) A
theorem reads_move (x) (c : Conf F Z × Unit) (l) (u : Reads c.1.state l) :
    Logs (fun y l' => Reads y.2.1.state l') (tabledHost F Z C false x c) l := by
  obtain ⟨g, _⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Logs.map (P := fun _ l' => Reads g.state l') (Logs.map (u.plain (plain_oracles z)) fun _ _ => id) fun _ _ => id
  · rw [tabledHost, Crew.hosting_step]
    split_ifs
    swap; · exact u
    cases Crew.input Z (g.state i : State E).secrets x with
    | none => exact (congrArg (Reads · l) (update_eq_self ..)).mpr u
    | some y =>
      exact Logs.map (P := fun y l' => Reads (update g.state i y.1.2) l')
        (Logs.map (Crew.adds_step F Z C (g.state i) r y l) fun _ _ v => u.step v.1 v.2.1 v.2.2) fun _ _ => id
  · exact u
  · exact x.elim
theorem reads_whole (A) : Logs (fun _ l => ∃ s : Party → State E, Reads s l) (played F Z o C aim false A) [] := by
  refine Logs.bind (P := fun y l => Reads y.2.2.2.1.2.1.state l) ?_ fun y l u => Logs.bind (logs_serve
    (I := fun (s : Staged (Dealt.Held (Crew.scheme F Z) Unit Release.Entry)) l => Reads s.2.2.1.2.1.state l) ?_ _ _ _ u) fun z l v => ?_
  · refine ((Only.logs (P := Unnamed) ((only_true _).via fun z _ => plain_oracles z).map []).leaves
      (Runs.idle_begun F Z C _ ())).mono fun y l ⟨u, κ, g, ⟨_, p, _, id, e⟩, e'⟩ => ?_
    rw [e']
    exact ⟨fun i => by rw [show g.state = _ from e]; exact (id i).1, 0, fun c m => .inl ((u c m).resolve_left nofun)⟩
  · rintro ((x | d) | c) s l u <;> simp only [Dealt.hosted, staged] <;> split_ifs
    exacts [Logs.map (Logs.map (reads_move F Z C x _ l u) fun _ _ => id) fun _ _ => id, u, u, u, fun _ => u, u]
  · obtain ⟨a, t, _ | b, s⟩ := z
    · exact ⟨_, v⟩
    · exact Logs.map (Logs.map (v.plain ((only_true _).via (f := fun y => Crew.oraCell (.H y)) fun _ _ => only_call trivial))
        fun _ _ w => ⟨_, w⟩) fun _ _ => id
theorem whole_byName (A) : (played F Z o C aim false A).via Crew.byName = played F Z o C aim true A := by
  unfold played
  rw [Runs.run_via]
  congr 1
  · funext z; exact via_plain (plain_oracles z)
  · funext x g
    refine (Crew.hosting_via ..).trans ?_
    congr 1
    · funext z _ u; exact (Hop.via_map ..).trans (congrArg _ (via_plain (plain_oracles z)))
    · funext r x s _ u
      exact (Hop.via_map ..).trans (congrArg _ ((via_twice ..).trans (congrArg (Prog.via · _) (funext (Crew.answers_byName F C _)))))
  · funext a l g
    exact (Hop.via_map ..).trans (congrArg _ (via_twice ..))
end Names
open Names in
theorem by_name : ByName := fun _ F Z o C A aim => by
  have logs := (reads_whole F Z o C aim A).mono fun _ _ ⟨_, u⟩ => Crew.matched_names u
  have swap := Moment.rename_eq Cells.dist ((played F Z o C aim false A).via Crew.lift) [] (fun _ => none) (fun _ => none)
    ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [show [] = List.map Crew.tag [] from rfl, rest_eq false _ _ logs, rest_eq true _ _ logs] at swap
  have one := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) _ back (played F Z o C aim false A)
    Crew.place_injective Crew.map_back
  have two := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) (fun c => (c, .inl ())) (fun _ => id)
    (played F Z o C aim true A) (fun _ _ e => congrArg Prod.fst e) fun _ => PMF.map_id _
  have e : (played F Z o C aim false A).via (Crew.direct true) =
      (played F Z o C aim true A).via fun c => id <$> call (c, .inl ()) := by
    refine Eq.trans ?_ (congrArg (Prog.via _) (whole_byName F Z o C aim A))
    refine Eq.trans ?_ (via_twice Crew.byName (fun c => id <$> call (R := fun z : Spots => z.1.Ans) (c, .inl ())) _).symm
    exact congrArg (Prog.via · (played F Z o C aim false A)) (funext fun c => rfl)
  refine (Runs.chance_gameOf ..).trans_le (le_of_eq (Eq.trans ?_ (Runs.chance_gameOf ..).symm))
  exact congrArg ENNReal.toReal ((congrArg (· true) one).symm.trans (swap.trans ((congrArg (lazy _ · _ true) e).trans
    (congrArg (· true) two))))
end Graupel.Turns.Keys.FormZero
