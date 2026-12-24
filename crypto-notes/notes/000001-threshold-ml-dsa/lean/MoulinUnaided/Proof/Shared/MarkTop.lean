import MoulinUnaided.Proof.Shared.Mark
import MoulinUnaided.Proof.Whole.Channels.LateMarkKeys
import MoulinUnaided.Proof.Whole.Channels.LateMarkTop
import MoulinUnaided.Whole.Parts.Rules
noncomputable section
namespace MoulinUnaided.Whole.Parts.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Piece Move World advance)
open MoulinUnaided.Whole.CrsLayer (Cell2 oracles)
open Moulin.Proof.Mark (Left Tw via_via via_call via_self serve_still map_bind' marks_via marks_call plain_marks under_marks coined_marks enter_marks fresh_marks calls_plain calls_zero calls_under calls_apart calls_coined Starts starts_drawn dithers_keyed plain enter coined outside)
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Common.Hop (via_bind via_map via_serve)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ ι Z Z' : Type} {V' : Z' → Type}

theorem around_marks {eL : (z : Ora) → Left V' z.Ans}
    {eK : (z : Draw ι Unit ⊕ Ora) → Draws.Keyed ι Unit V' (Two (fun _ => ℕ) Ora.Ans z)}
    (hd : ∀ d, eK (.inl d) = call (Sum.inl d)) (ho : ∀ z, Marks (eL z) (eK (.inr z)))
    (last : α → State G → X Bool) (c c') (x : Moulin.Engine.Top (Face G)) (z) :
    Marks (((ProtocolLayer.bound true last).around x z).via eL) ((around last c c' x z).via eK) := by
  cases x with
  | base x => exact plain_marks ho _
  | draw exact l => rw [around, Hop.via_map]; exact under_marks hd c _ fun _ => .ret _
  | enter v e =>
    show Tw eL eK ((_ : _ → _) <$> (Join.enter v.1 { e with t := e.t.back } _ >>= _)) (Moulin.Proof.Mark.enter c' v.1 { e with t := e.t.back } _ >>= _)
    exact map_bind' .. ▸ Tw.bind (enter_marks hd ho c' v.1 _ _) fun r => Tw.map (plain_marks ho _) _

variable (k : Kit G) (last : α → State G → X Bool)
theorem inner_still {U : Z → Type} : (oracles (eng G) Unit).inner U = fun y u => (·, u) <$>
    match y with | .inl p => call (Sum.inr (Sum.inr p)) | .inr z => call (Sum.inr (Sum.inl z)) :=
  funext fun y => funext fun _ => by cases y <;> rfl

omit k in
theorem calls_around {S : Set ι} {c : Option ι} {c' : Party G → Option ι} (h : ∀ x ∈ c, x ∈ S) (h' : ∀ j, ∀ x ∈ c' j, x ∈ S) (x z) :
    Law.Calls (outside S) (around last c c' x z) 0 := by
  cases x with
  | base x => exact calls_plain _
  | draw exact l => exact calls_zero (calls_under h _) fun _ => trivial
  | enter rid e =>
    refine calls_zero ?_ fun _ => calls_zero (calls_plain _) fun _ => trivial
    unfold Moulin.Proof.Mark.enter
    split
    · split_ifs
      exacts [calls_zero (calls_plain _) fun _ => calls_zero (fun _ _ => trivial) fun _ =>
        calls_zero (calls_apart _ _ _ h') fun _ => trivial, trivial]
    · exact calls_plain _
end MoulinUnaided.Whole.Parts.Mark
