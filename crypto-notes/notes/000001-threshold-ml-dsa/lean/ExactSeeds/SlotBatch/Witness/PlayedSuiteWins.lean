import ExactSeeds.SlotBatch.Witness.PlayedSuiteSteps
import ExactSeeds.Joined.Witness.RunsWins
/-! # The honest coordinator of key generation, up to Verdict -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Plan Program inTurn)
open SeedEngine.Proof.Honest (rh rh_eq inTurn_support)

namespace Keygen
export ExactSeeds.Joined.Witness.Keygen (upTo run_eq each_sum)
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (p : S.E.Plan)
theorem upTo_calls (none₁ : ∀ s l, p.lasting s l = none) (none₂ : ∀ x, p.prog.target x = none) :
    (upTo S.X p).Calls apartFrom 0 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog S.E.Call (Call.Ans S.E) γ} (h : ∀ i, (f i).Calls apartFrom 0) :
      (inTurn f).Calls apartFrom 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ i, (f i).Calls apartFrom 0) : (p.ask z f).Calls apartFrom 0 := turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog S.E.Hash (Hash.Ans S.E) γ) : (SeedEngine.Setting.hashing q).Calls apartFrom 0 :=
    (Prog.Calls.via (o := fun _ => false) (o' := apartFrom) (k := 0) (m := 0) (g := fun z => call (Call.hash z))
      (fun _ => .call_zero rfl _) (.none q 0)).mono le_rfl
  have sends {ν v f y} (h : ∀ i, (f i).Calls apartFrom 0) : (p.sends S.X ν v f y).Calls apartFrom 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have rounds (ν n v o a) : (p.rounds S.X ν n v o a).Calls apartFrom 0 := by
    induction n generalizing v o a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero rfl _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog S.E.Call (Call.Ans S.E) α} {f : α → Prog S.E.Call (Call.Ans S.E) β} (h : q.Calls apartFrom 0)
      (k : ∀ x, (f x).Calls apartFrom 0) : (q >>= f).Calls apartFrom 0 := h.bind k
  have one (c : S.E.Call) (h : apartFrom c = false) : (call (R := Call.Ans S.E) c).Calls apartFrom 0 := .call_zero h _
  unfold upTo
  refine seq (one _ rfl) fun _ => seq (turn fun l => by rw [none₁]; trivial) fun _ => ?_
  refine seq (ask fun j => one (.draw j) rfl) fun d => seq (one _ rfl) fun rid => ?_
  refine seq (ask fun j => one (.start j _ _) rfl) fun b => ?_
  refine seq (sends fun j => one (.join j _ _ _) rfl) fun o => seq (rounds ..) fun y => ?_
  split
  · trivial
  · exact seq (ask fun _ => turn fun x => by rw [none₂]; trivial) fun _ => seq (ask fun j => one (.verdict j _ _) rfl) fun _ => trivial
variable (i : G.H)
/-- A start at the holder `i`. -/
def begins : S.E.Call → Bool
  | .start j .. => j = S.holder i
  | _ => false
theorem upTo_begins (none₁ : ∀ s l, p.lasting s l = none) : (upTo S.X p).Calls (begins i) 1 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog S.E.Call (Call.Ans S.E) γ} (h : ∀ j, (f j).Calls (begins i) 0) :
      (inTurn f).Calls (begins i) 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ j, (f j).Calls (begins i) 0) : (p.ask z f).Calls (begins i) 0 :=
    turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog S.E.Hash (Hash.Ans S.E) γ) : (SeedEngine.Setting.hashing q).Calls (begins i) 0 :=
    (Prog.Calls.via (o := fun _ => false) (o' := begins i) (k := 0) (m := 0) (g := fun z => call (Call.hash z))
      (fun _ => .call_zero rfl _) (.none q 0)).mono le_rfl
  have sends {ν v f y} (h : ∀ j, (f j).Calls (begins i) 0) : (p.sends S.X ν v f y).Calls (begins i) 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have rounds (ν n v o a) : (p.rounds S.X ν n v o a).Calls (begins i) 0 := by
    induction n generalizing v o a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero rfl _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog S.E.Call (Call.Ans S.E) α} {f : α → Prog S.E.Call (Call.Ans S.E) β} {n}
      (h : q.Calls (begins i) 0) (k : ∀ x, (f x).Calls (begins i) n) : (q >>= f).Calls (begins i) n := (h.bind k).mono (Nat.zero_add n).le
  have one (c : S.E.Call) (h : begins i c = false) : (call (R := Call.Ans S.E) c).Calls (begins i) 0 := .call_zero h _
  have starts (x) : (p.ask none fun j => call (R := Call.Ans S.E) (Call.start j x (p.priv j))).Calls (begins i) 1 := by
    refine .map ((each_sum (a := fun n => if n = Fintype.equivFin _ (S.holder i) then 1 else 0) fun n => .ite ?_ (Prog.Calls.pure _ _)).mono (by simp))
    refine (Prog.Calls.call _).mono ?_
    split_ifs with c
    · exact Bool.toNat_le _
    · simp [begins, Equiv.symm_apply_eq, c]
  unfold upTo
  refine seq (one _ rfl) fun _ => seq (turn fun l => by rw [none₁]; trivial) fun _ => ?_
  refine seq (ask fun j => one (.draw j) rfl) fun d => seq (one _ rfl) fun rid => ?_
  refine (starts _).bind (b := 0) fun b => ?_
  refine seq (sends fun j => one (.join j _ _ _) rfl) fun o => seq (rounds ..) fun y => ?_
  split
  · trivial
  · exact seq (ask fun _ => turn fun x => .ite (one _ rfl) trivial) fun _ =>
      seq (ask fun j => one (.verdict j _ _) rfl) fun _ => trivial
end Keygen
end ExactSeeds.SlotBatch.Joined.Witness
