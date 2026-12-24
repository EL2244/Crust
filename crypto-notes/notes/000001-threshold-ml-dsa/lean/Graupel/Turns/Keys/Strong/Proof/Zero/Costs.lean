import Graupel.Turns.Keys.Proof.FormZero.Costs
import Graupel.Turns.Keys.Strong.Proof.Zero.Counted
/-! # After key generation, the strong forms of form 0 by turns: the calls of the three reductions to a PRF -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof
open Graupel.Proof.Whole (costs_call)
open Graupel.Proof.Text (leaves_then)
open Graupel.Turns.Crew (Sizes Approval PairCall Only Until only_true only_call namedPair)
open Graupel.Turns.Crew.Priced (naming_step calls_only)
open Graupel.Turns.Crew.Ways (Names Member between)
open FormZero (dealt)
open FormZero.Priced (costs_playing only_playing costs_host Few leaves_until aimed_host until_after free_last)
attribute [local irreducible] Dealt.playing
namespace Priced
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} {α : Type} (win : Aim F Z α)
theorem named_pairs (A : Caller F Z o α) :
    Only (fun c : PairCall => c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2) ((toPairPrf F Z o C win).run A ()) := by
  refine only_playing (fun _ => only_call trivial) ?_ fun _ _ _ => Only.map ((only_true _).via fun _ _ => only_call trivial)
  rintro (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) ⟨g, u⟩
  · exact Only.map (Only.map (only_call trivial))
  · dsimp only [Crew.toPairPrf, Crew.playing]
    rw [Crew.hosting_step]
    refine Only.ite (Only.map ?_) trivial
    cases e : Crew.input Z (g.state i : State E).secrets x with
    | none => trivial
    | some x =>
      refine Only.map ((naming_step Z (g.state i) r fun z u => Crew.input_noSign Z (u ▸ e)).via ?_)
      rintro ((z | y | ⟨k, y⟩) | (q | ⟨k, y⟩)) u
      exacts [only_call trivial, trivial, Only.ite trivial (only_call ⟨min_le_max, u⟩), only_call trivial,
        Only.ite trivial (Only.map (only_call ⟨u, rfl⟩))]
  · trivial
  · exact x.elim
/-- No approval value is asked before the change, and from then on all parties hold one handle. -/
theorem until_change {last : α → List Release.Entry → _ → Prog _ _ Bool} (quiet : ∀ D a l s, Only (Names D) (last a l s))
    {note turn} (p t κ g l) (idle : FormZero.Runs.Idle F Z C g) : Until (Names ∅) Few (Prog.serve ((dealt F Z C).hosted o
      (Crew.toApprovalPrf F Z C (Crew.barred F Z)).host note turn) p (t, none, (κ, g, ()), l) >>= fun r =>
        FormZero.Runs.closing false last r.1 r.2) := by
  induction p generalizing t κ g l with
  | ret a => exact .here ⟨∅, by simp, trivial⟩
  | draw q k ih => exact .draw fun b => ih b t κ g l idle
  | ask x k ih =>
    rcases x with ((z | _ | _ | _) | d) | c <;> cases t
    iterate 2 exact .ask (x := .inr (.inl z)) trivial fun r => ih r _ κ g _ idle
    iterate 6 exact ih _ _ κ g l idle
    · obtain ⟨-, p, T, same, e⟩ := idle
      refine .here ⟨between (d.handle.getD (F.hash (.sharing (d.table T).toPublished (Z.f + 1) Z.N))), Crew.Ways.card_between, ?_⟩
      refine (congrArg (Only _ <| · >>= _) (serve_signing ..)).mpr (Only.bind (Only.map ((only_true _).served
        (J := fun s : Dealt.Held _ Unit _ => ∀ i, Member _ (s.1.2.1.state i)) (fun x s _ j => ⟨(aimed_host x _ j).1.map,
          leaves_then (aimed_host x _ j).2 fun _ u => u⟩) _ fun i => ?_)) ?_)
      · refine (congrArg (fun s => Member _ ((dealt F Z C).change d κ i s)) (congrFun e i)).mpr ⟨?_, fun _ => trivial, fun _ => trivial⟩
        rw [← (same i).2]; rfl
      · rintro ⟨a, t, _ | b, s⟩
        exacts [trivial, (quiet ..).map]
    · exact ih _ _ κ g l idle
    · exact ih _ _ κ g l idle
    · exact .draw fun κ' => ih _ _ κ' _ l (idle.filled _)
theorem few_directions (A : Caller F Z o α) : Leaves (#· ≤ 16256) (Crew.directions ((toApprovalPrf F Z o C win).run A ())) := by
  have all {p : Prog (Approval ⊕ _) (Two (fun _ => Key) _) Bool} (h : Until (Names ∅) Few p) :
      Leaves (#· ≤ 16256) (Crew.directions (aside (Crew.toApprovalPrf F Z C (Crew.barred F Z)).ν p)) :=
    leaves_then (P := (#·.2 ≤ 16256)) ((congrArg _ (Proof.Text.serve_map ..)).mpr (leaves_then (leaves_until h _) fun _ u => u)) fun _ u => u
  erw [toApprovalPrf, FormZero.Runs.playing_run, FormZero.Runs.run, play]
  refine all (until_after ?_ (FormZero.Runs.idle_begun F Z C _ ()) ?_)
  · exact Only.map ((only_true _).via fun _ _ => only_call trivial)
  rintro ⟨y, _⟩ ⟨κ, g, idle, rfl⟩
  refine until_change (fun _ _ _ _ => ?_) _ _ κ g [] idle
  exact Only.map ((only_true _).via fun _ _ => only_call trivial)
end Priced
open Priced in
theorem costs : Costs := fun form E F Z o C A qH M b => by
  refine ⟨?_, calls_only (named_pairs _ A), ?_, ?_, few_directions _ A, ?_⟩
  · refine Whole.Costs.calls (w := fun _ => 1) (Whole.Costs.mono (costs_playing ?_
      (costs_host (e := 1) (a := 1) (f := fun _ => 1) (fun _ _ => le_rfl) _ ?_ ?_ ?_) (fun _ _ _ => free_last ?_ ..) b)
      (Nat.mul_le_mul_right _ (by norm_num))) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
  · refine Whole.Costs.calls (w := fun _ => 1) (Whole.Costs.mono (costs_playing ?_
      (costs_host (e := 0) (a := 1) (f := fun _ => 1) (fun _ _ => le_rfl) _ ?_ ?_ ?_) (fun _ _ _ => free_last ?_ ..) b)
      (Nat.mul_le_mul_right _ (by norm_num))) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
  · let w (x : Approval) := (decide (¬ (x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi)))).toNat
    refine Whole.Costs.calls (w := w) (Whole.Costs.mono (costs_playing ?_ (costs_host (e := 0) (a := 0) (f := w)
      (fun x u => by simp only [w, u.1, u.2, and_self, not_true, decide_false]; rfl) w ?_ ?_ ?_) (fun _ _ _ => free_last ?_ ..) b)
      (by simp)) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
  · refine Whole.Costs.calls (w := fun _ => 1) (Whole.Costs.mono (costs_playing ?_
      (pays_toPrf F.toPrimitives (Z.f + 1) Z.N .opened C (d := 0) (e := 1)).host (fun _ _ _ => free_last ?_ ..)
      ((counted E F Z o C A).1 qH M b)) (by omega)) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
end Graupel.Turns.Keys.Strong.Zero
