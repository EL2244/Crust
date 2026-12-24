import Graupel.Turns.Keys.Proof.Tokens.BarredRun
import Graupel.Turns.Whole.Proof.BarredNamed
/-! # After key generation, Graupel with tokens: openers may be read by party, batch and attempt -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice)
open Graupel.Turns.Crew (Logs logs_serve Only only_true only_call)
open Graupel.Turns.Whole.Barred hiding Always ByName Masks Never Openers Random gameOf late played tabled by_name
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α : Type} (aim : Aim F Z α)

/-- The host of the real steps on random functions. -/
abbrev real (named : Bool) : Host F Z Unit := Whole.hosting F Z (fun z _ u => (·, u) <$> oracles z)
  fun r x s _ u => (·, u) <$> (Whole.step Z s r x).via (answers F C named s.secrets)
theorem reads_move (x g l) (u : Reads (E := E) g.1.state l) :
    Logs (fun y l' => Reads (E := E) y.2.1.state l') (real F Z C false x g) l := by
  obtain ⟨g, _⟩ := g
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Crew.Logs.map (P := fun _ l' => Reads g.state l') (Crew.Logs.map (u.plain (plain_oracles z)) fun _ _ => id) fun _ _ => id
  · rw [real, Whole.hosting_step]
    split_ifs
    swap; · exact u
    cases Whole.input Z (g.state i : Whole.State E).secrets x with
    | none => exact (congrArg (Reads · l) (update_eq_self ..)).mpr u
    | some y =>
      exact Crew.Logs.map (P := fun y l' => Reads (update g.state i y.1.2) l')
        (Crew.Logs.map (adds_step F Z C (g.state i) r y l) fun _ _ v => u.step v.1 v.2.1 v.2.2) fun _ _ => id
  · exact u
  · exact x.elim
theorem reads_played (A) :
    Logs (fun _ l => ∃ s : Party → Whole.State E, Reads s l) (played F Z o C aim () (real F Z C false) (fun _ u => u) A) [] := by
  refine Crew.Logs.bind (P := fun y l => Reads (E := E) y.2.2.2.1.2.1.state l) ?_ fun y l u => Crew.Logs.bind (logs_serve
    (I := fun (s : Staged (Dealt.Held (Whole.scheme F Z) Unit _)) l => Reads (E := E) s.2.2.1.2.1.state l) ?_ _ _ _ u) fun z l v => ?_
  · refine ((Crew.Only.logs (P := Unnamed) ((only_true _).via fun z _ => plain_oracles z).map []).leaves
      (leaves_begun oracles ())).mono fun y l ⟨u, _, _, h, e⟩ => ?_
    obtain ⟨_, h⟩ := h.2
    rw [e]; exact ⟨fun i => (h i).1, 0, fun c m => .inl ((u c m).resolve_left nofun)⟩
  · rintro ((x | d) | c) s l u <;> simp only [staged] <;> split_ifs
    exacts [Crew.Logs.map (Crew.Logs.map (reads_move F Z C x _ l u) fun _ _ => id) fun _ _ => id, u, u, u, fun _ => u, u]
  · obtain ⟨a, t, _ | b, s⟩ := z
    · exact ⟨_, v⟩
    · exact Crew.Logs.map (P := fun _ l => ∃ s : Party → Whole.State E, Reads s l) (Crew.Logs.map (v.plain
        ((only_true _).via (f := fun y => oraCell (.H y)) fun _ _ => only_call trivial)) fun _ _ w => ⟨_, w⟩) fun _ _ => id
theorem played_byName (A) : (played F Z o C aim () (real F Z C false) (fun _ u => u) A).via byName =
    played F Z o C aim () (real F Z C true) (fun _ u => u) A := by
  unfold played
  rw [via_play]
  refine congrFun (congr (congr (congrArg play ?_) ?_) ?_) A
  · exact via_plain ((only_true _).via fun z _ => plain_oracles z).map
  · funext x s
    refine (staged_via ..).trans (congrArg (staged _ _ · _ _ _ x s) (funext fun x => funext fun s =>
      (Hop.via_map ..).trans (congrArg _ ((Whole.hosting_via ..).trans ?_))))
    congr 1
    · funext z _ u; exact (Hop.via_map ..).trans (congrArg _ (via_plain (plain_oracles z)))
    · funext r x s _ u
      exact (Hop.via_map ..).trans (congrArg _ ((via_twice ..).trans (congrArg (Prog.via · _) (funext (answers_byName F C _)))))
  · funext a s
    exact (ended_via ..).trans (congrArg (ended false · a s) (funext fun a => funext fun s =>
      (Hop.via_map ..).trans (congrArg _ (via_twice ..))))
/-- A run in which each opener has one name may read the openers by name. -/
theorem lazy_byName {p : Here Bool} (logs : Logs (fun _ l => Rename.Matched (l.map Whole.Barred.tag)) p []) :
    lazy Cells.dist p (fun _ => none) true = lazy Cells.dist (p.via byName) (fun _ => none) true := by
  have swap := Moment.rename_eq Cells.dist (p.via lift) [] (fun _ => none) (fun _ => none) ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [show [] = List.map Whole.Barred.tag [] from rfl, rest_eq false _ _ logs, rest_eq true _ _ logs] at swap
  have one := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) _ back p place_injective map_back
  have two := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) (fun c => (c, .inl ())) (fun _ => id)
    (p.via byName) (fun _ _ e => congrArg Prod.fst e) fun _ => PMF.map_id _
  have e : p.via (direct true) = (p.via byName).via fun c => id <$> call (c, .inl ()) := by
    refine Eq.trans ?_ (via_twice byName (fun c => id <$> call (R := fun z : Spots => z.1.Ans) (c, .inl ())) _).symm
    exact congrArg (Prog.via · p) (funext fun c => rfl)
  exact (congrArg (· true) one).symm.trans (swap.trans ((congrArg (lazy _ · _ true) e).trans (congrArg (· true) two)))
theorem by_name : ByName := fun _ F Z o C _ aim A => by
  refine (chance_gameOf ..).trans_le (le_of_eq (Eq.trans ?_ (chance_gameOf ..).symm))
  exact congrArg ENNReal.toReal ((lazy_byName ((reads_played F Z o C aim A).mono fun _ _ ⟨_, u⟩ => matched_names u)).trans
    (congrArg (lazy _ · _ true) (played_byName F Z o C aim A)))
end Graupel.Turns.Keys.WithTokens.Barred
