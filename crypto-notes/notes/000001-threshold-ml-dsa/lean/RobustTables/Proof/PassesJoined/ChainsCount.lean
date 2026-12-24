import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Game.Counts
import RobustTables.Proof.Blame.ChainsCount

/-! # Blame with joined accounts and the run on messages: the calls on names and steps -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open MoulinCores (Costs costs_iff)
open RobustTables.Knitting.Counting (atop Priced costs_port costs_play costs_own costs_deed costs_moving weighed)
open RobustTables.Sworn.Counting (costs_foldlM costs_lift signs)
open RobustTables.Blame.Lucky (costs_left free_seq costs_steps)
namespace Lucky

/-- A call on a name or a step costs one. -/
def marks : J.Oracle C → ℕ | .inr (.inl (.name ..)) | .inr (.inl (.step ..)) => 1 | _ => 0
def inward : J.Inner C → ℕ | .inr z => marks (.inr z) | .inl _ => 0
/-- An account costs the parts of its message. -/
def parts : Groups.Act (J.accounting C) → ℕ | .prove _ _ S _ => Checks.depth (G := (J.accounting C).toChecks) (flat C S) + 2 | .answer .. => 0
def fee : Bytes ⊕ J.Deed C → ℕ | .inl _ => 0 | .inr x => if x.Tries then 1 else J.Y.deep + 3

section Ports
variable {Z α : Type} {A : Z → Type}
variable (Z) in
/-- The cost of accounts alone. -/
abbrev acting : (Z ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → ℕ := Sum.elim (fun _ => 0) parts
theorem port_free (x : Prog Z A α) : Costs (acting Z) (port (J := J) (C := C) x) 0 := costs_left (fun _ => rfl) _
theorem service_free (x : J.Y.Γ.Call p.N) : Costs (acting (C := C) Z) (service (A := A) x) 0 := costs_left (fun _ => rfl) _
variable (U : Sets p.Party p.f) (E : Ports J C Z A) (B : J.Board) (O : J.Oath C)
/-- A party proves a statement of at most `deep` levels alone. -/
theorem acting_deed (strict) (x : J.Deed C) : Costs (acting Z) (deed U E B O strict x) (if x.Tries then 0 else J.Y.deep + 2) := by
  cases x with
  | move | fix => trivial
  | ask | pairs => exact ((port_free _).le (Nat.zero_le _)).map
  | keys => exact ((service_free _).le (Nat.zero_le _)).map
  | secret j => exact Costs.ite ((service_free _).le (Nat.zero_le _)).map trivial
  | prove j y =>
    show Costs _ (proving U E B O j y) (J.Y.deep + 2)
    unfold proving
    cases O.fixed with
    | none => trivial
    | some k =>
      cases O.proved j y with
      | some r => trivial
      | none =>
        refine Costs.ite trivial (free_seq (port_free _) fun S => ?_)
        cases e : S.filter fun S => decide (Allowed C S) with
        | none => trivial
        | some S' =>
          have hS : Allowed C S' := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
          refine free_seq (port_free _) fun _ => free_seq (port_free _) fun st => ?_
          refine Costs.bind (a := J.Y.deep + 2) (b := 0) (Costs.call (Nat.add_le_add_right hS.2.2.1 2)) (fun t => free_seq ?_ fun _ => trivial) le_rfl
          cases t with
          | none => trivial
          | some t => exact free_seq (port_free _) fun _ => (service_free _).map
  | answer l z σ =>
    refine Costs.map (Costs.le (a := 0) ?_ (Nat.zero_le _))
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Costs.ite (free_seq (port_free _) fun _ => free_seq (service_free _) fun _ =>
        Costs.ite (free_seq (port_free _) fun _ => Costs.map (Costs.call le_rfl)) trivial) trivial
  | sign j l y mine ψ =>
    exact Costs.map (Costs.le (a := 0) (Costs.ite trivial (free_seq (port_free _) fun _ => free_seq (port_free _) fun _ =>
      Costs.ite (free_seq (port_free _) fun _ => service_free _) trivial)) (Nat.zero_le _))
  | point g j l y ψ ψ' σ σ' =>
    refine Costs.map (Costs.le (a := 0) ?_ (Nat.zero_le _))
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      exact Costs.ite (free_seq (port_free _) fun _ => free_seq (service_free _) fun _ => free_seq (service_free _) fun _ =>
        Costs.ite (port_free _).map trivial) trivial
end Ports

theorem priced (B : J.Board) : Priced (falsePorts (J := J) (C := C) B) inward 0 0 1 0 1 where
  early z := costs_play _ le_rfl
  late z := costs_play _ le_rfl
  extra z := by
    cases z with
    | pad l y k => exact free_seq (costs_own _ le_rfl) fun _ => Costs.ite (costs_play _ (Nat.zero_le _)).map (costs_own _ (Nat.zero_le _))
    | _ => exact costs_own _ (by simp [inward, marks])
  keys := costs_own _ le_rfl
  name j y := costs_own _ le_rfl
  sketch j y := costs_own _ (Nat.zero_le _)
  summary z := costs_own _ le_rfl
  world src runs side := free_seq (costs_own _ le_rfl) fun _ => (costs_foldlM (a := 0) (fun _ y => (costs_play (.inl (.late (.masks y))) le_rfl).map) _ _).map
  told j y := by cases y <;> exact costs_play _ le_rfl
  holds j n l := costs_play _ le_rfl
  chain z := costs_play _ le_rfl
/-- The costs of ports and of accounts. -/
abbrev both : (J.Inner C ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → ℕ := fun x => atop J C inward 0 x + acting _ x
theorem costs_down {α : Type} {x : J.Over C (J.Inner C) Inner.Val α} {n} (hx : Costs both x n) (L b) : Costs inward (lowered (own (V := Extra.Val)) x L b) n := by
  refine Costs.serve (c := Sum.elim inward (signs J.Y 0)) ?_ (Costs.serve ?_ hx _) _
  · rintro (z | z) b
    · exact (Costs.call le_rfl).map
    · cases z with
      | sign => exact (Costs.sample _ _).map
      | _ => trivial
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · exact (Costs.call le_rfl).map
    · exact (costs_steps (flat C S) (fun r g e => costs_lift (costs_own _ le_rfl)) (fun _ => Costs.sample _ _) ..).bind (b := 0) (fun _ => trivial) (zero_add _).ge
    · exact fun _ _ => trivial
variable {U : Sets p.Party p.f} (w : Hid J C) (Q : ℕ) (key : Key)
theorem costs_feigned (x : Bytes ⊕ J.Deed C) (u) : Costs both (feigned U x u) (fee x) := by
  have one {α : Type} (y : Prog (J.Inner C) Inner.Val α) (h : Costs inward y 0) (n) : Costs both (port (J := J) (C := C) y) n :=
    ((costs_port h).add (port_free y)).le (Nat.zero_le _)
  have rest (x : J.Deed C) (s : J.Board × Set Item × Prop) (O) : Costs both ((fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x) (fee (.inr x)) :=
    (((costs_deed (priced s.1) U s.1 O 0 True x).add (acting_deed U _ s.1 O True x)).le (by simp only [fee]; split_ifs <;> omega)).map
  obtain ⟨s, O⟩ := u
  rcases x with z | x
  · exact (one (call _) ⟨le_rfl, fun _ => trivial⟩ _).map
  · cases x with
    | move x => exact (one _ ((costs_moving (priced s.1) s.1 (fun y => (costs_play y (Nat.zero_le _)).map) s x).le (by simp)) _).map
    | _ => exact rest _ s O
/-- The calls on names and steps that one call of the network makes. -/
theorem costs_whole (x : Bytes ⊕ J.Deed C) (u : Upper J C) : Costs marks (whole U w Q key x u) (fee x) := by
  refine Costs.map (Costs.serve (c := inward) ?_ (Costs.serve (c := inward) ?_ (costs_down (costs_feigned x _) _ _) _) _)
  · rintro (z | z) s
    exacts [costs_left (fun _ => rfl) _, (Costs.call le_rfl).map]
  · rintro (z | z | z) N <;> exact (Costs.call le_rfl).map
theorem lift_free {α : Type} (x : J.R.Below C (Course.Oracle X) Course.Oracle.Val α) : Costs marks (lift x : J.Code C α) 0 := costs_left (fun _ => rfl) _
/-- The values for a name are formed with no such call. -/
theorem valuing_free (u : Upper J C) (x : Bytes ⊕ J.Deed C) : Costs marks (valuing U u x) 0 := by
  have v (B : J.Board) (k : X.Side × J.Streams C) (j) (c : J.Matter) : Costs marks (do
      let S ← stating (C := C) B.front j c
      valOf U k.2 j S <$> holdingOf B (sourcesOf c).1 (sourcesOf c).2 k.1) 0 := by
    refine free_seq ?_ fun S => Costs.map (free_seq (Costs.call le_rfl) fun _ => Costs.map ((costs_foldlM (a := 0) (fun _ _ => (lift_free _).map) _ _).le (by simp)))
    rcases c with ((_ | _) | _ | _) | _
    exacts [(lift_free _).map.map, trivial, (lift_free _).map.map, (lift_free _).map.map, trivial]
  unfold valuing
  dsimp only
  split
  exacts [v .., v .., trivial]
theorem costs_fee {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) : Costs fee A (h' + (J.Y.deep + 3) * m) :=
  (weighed hA 1 (J.Y.deep + 3)).mono (by rintro (z | x) <;> exact le_rfl) (by omega)
end Lucky

end RobustTables.Passes.Onward
