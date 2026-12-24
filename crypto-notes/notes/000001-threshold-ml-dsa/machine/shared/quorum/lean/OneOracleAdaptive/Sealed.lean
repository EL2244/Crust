import OneOracle.UpperA
import Model.AG.Sims
import Model.AS.SimS
/-! The simulator of the sealed layer under adaptive corruption reads on credit. -/
namespace Threshold.Moulin.OneOracle.AR
open Skel Skel.Dist Classical E2E E2E.RO E2E.AX E2E.AR Quant.Cnt
variable {K : Kem1} {α β : Type}

def gain : E2E.AR.SQ K → Nat | .idl _ c => 2 * c.isHash | _ => 0
def gainA : SQA K → Nat | .q x => gain x | _ => 0
def MR (F : Sb → E2E.AR.M K α) : Prop := ∀ x, OneOracle.RP gain False none' 0 fun sb => F sb x
theorem MR.const (T : E2E.AR.M K α) : MR fun _ => T := fun _ => .const _
theorem MR.bind {F : Sb → E2E.AR.M K α} {G : Sb → α → E2E.AR.M K β} (h : MR F) (h' : ∀ a, MR (G · a)) :
    MR fun sb => (F sb).bind (G sb) := fun x => (h x).bind fun r => h' r.1 r.2
theorem MR.ite {p : Prop} [Decidable p] {F G : Sb → E2E.AR.M K α} (h : MR F) (h' : MR G) : MR fun sb => if p then F sb else G sb := by
  split
  · exact h
  · exact h'
theorem liftS_rp {m : α → Nat} {k : Nat} {P : Sb → Prog (E2E.AR.SQ K) (E2E.AR.SA K) α} (h : OneOracle.RP gain False m k P) :
    OneOracle.RP gainA False m k fun sb => liftS (P sb) := by
  induction h with
  | ret x l => exact .ret x l
  | ask x _ ih =>
    simp only [liftS]
    refine .ask _ fun a => ?_
    cases a
    case a y => exact ih y
    all_goals exact .fail
  | coin d _ ih => exact .coin d ih
  | read c _ ih => exact .read c ih
  | more _ l ih => exact .more ih l
  | _ => exact False.elim ‹_›
variable (xa : Rho → Mat) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool)
theorem loc_mr (σ) {T : Sb → BP K α} (h : OneOracle.RP box False none' 0 T) : MR fun sb => E2E.AR.loc cd nk cm σ (T sb) := fun x =>
  h.via (f := fun _ => E2E.AR.locImpl cd nk cm σ.shown) (fun y q => by
    cases q
    case hash b => exact .ask _ fun _ => .const _
    all_goals exact .const _) x
theorem one_mr (σ h P rid cs k t φ x s) : MR fun sb => E2E.AR.sOne (K := K) cd U ⟨xa, sb⟩ nk cm σ h P rid cs k t φ x s := by
  unfold E2E.AR.sOne
  dsimp only
  exact (MR.const _).bind fun _ => .ite (.const _) ((MR.const _).bind fun _ => (MR.const _).bind fun _ => .ite (.const _)
    ((MR.const _).bind fun σ => (loc_mr cd nk cm σ (liftB_rp (picks_rp xa ..))).bind fun _ => .const _))
theorem phase_mr (σ h t) {f : Sb → RProc K → Y → List Common → E2E.Key → RPhase → E2E.AR.SP K} (hf : ∀ P r c k φ, MR (f · P r c k φ)) :
    MR fun sb => E2E.AR.sPhase σ h t (f sb) := by
  unfold E2E.AR.sPhase
  split
  · split
    · exact .ite (.const _) (hf _ _ _ _ _)
    · exact .const _
  · exact .const _
theorem ctrl_mr (σ q) : MR fun sb => E2E.AR.sctrl (K := K) cd U cap ⟨xa, sb⟩ np nk cm named σ q := by
  suffices h : ∀ σ, MR fun sb => E2E.AR.sstep0 (K := K) cd U cap ⟨xa, sb⟩ np nk cm named σ q from h _
  intro σ
  cases q
  case phase h t x s lk => exact phase_mr σ h t fun _ _ _ _ _ => .ite (one_mr xa cd U nk cm _ _ _ _ _ _ _ _ _ _) (.const _)
  all_goals exact fun _ => .of_eq fun _ => rfl
theorem cut_eq (sb : Sb) : sCut (K := K) U cap ⟨xa, sb⟩ = sCut U cap ⟨xa, sb0⟩ := by
  have e : form ⟨xa, sb⟩ = form ⟨xa, sb0⟩ := by
    funext a b w
    cases w <;> rfl
  unfold sCut ownAll trueMsg truePsi msgOf
  rw [e]
theorem step_rp (z q) : OneOracle.RP gainA False none' 0 fun sb => sstepA (K := K) cd cap ⟨xa, sb⟩ np nk cm named z q := by
  have go := fun V y (f : _ → RAnsA K × ZS K) =>
    (liftS_rp (ctrl_mr xa cd V cap np nk cm named z.σ y z.x)).map (m' := none') f fun _ => Nat.le_refl _
  cases q with
  | corrupt p => exact .of_eq fun sb => by simp only [sstepA, sCorruption, cut_eq xa _ cap sb]
  | c y =>
    unfold sstepA
    refine .ite (.const _) ?_
    cases y
    case ro => exact .const _
    case setEk => exact .ite (go ..) (.const _)
    case task => exact .ite (go ..) (.const _)
    all_goals exact go ..
theorem impl_rp (g q) : OneOracle.RP (fun c : AL.CmdA => 2 * c.isHash) False (fun _ => gainA q) 0 fun _ => implSA (K := K) cap g q := by
  cases q with
  | cor p => exact .const _
  | q x =>
    cases x
    case idl p c =>
      simp only [implSA, implS, E2E.AR.liftC, Prog.map, Prog.bind]
      refine .coin _ fun _ _ => .ask _ fun a => ?_
      cases a
      · exact .ret _ (Nat.le_of_eq (Nat.zero_add _).symm)
      · exact .dead
    all_goals exact .const _
theorem simBy_rp {B : RAdvA K α} {m : Nat} (a : OneOracle.RP none' False none' m fun sb => B ⟨xa, sb⟩) (φ : α → E2E.AR.Sh K → β) :
    OneOracle.RP (fun c : AL.CmdA => 2 * c.isHash) False none' m fun sb => simBy K cd U cap np nk cm named φ B ⟨xa, sb⟩ :=
  ((a.via (step_rp xa cd cap np nk cm named) _).via (f := fun _ => implSA cap) (impl_rp cap) _).map _ fun _ => Nat.le_refl _
theorem simP_rp {B : RAdvA K α} {m : Nat} (a : OneOracle.RP none' False none' m fun sb => B ⟨xa, sb⟩) :
    OneOracle.RP (fun c : AL.CmdA => 2 * c.isHash) False none' m fun sb => AG.simP K cd U cap np nk cm named B ⟨xa, sb⟩ :=
  simBy_rp xa cd U cap np nk cm named a fun o _ => o
theorem simS_rp {B : RAdvA K ((Party × Nat) × E2E.Vec)} {m : Nat} (a : OneOracle.RP none' False none' m fun sb => B ⟨xa, sb⟩) :
    OneOracle.RP (fun c : AL.CmdA => 2 * c.isHash) False none' m fun sb => AS.simS K cd U cap np nk cm B ⟨xa, sb⟩ :=
  simBy_rp xa cd U cap np nk cm false a (AS.placeA cap)
end Threshold.Moulin.OneOracle.AR
