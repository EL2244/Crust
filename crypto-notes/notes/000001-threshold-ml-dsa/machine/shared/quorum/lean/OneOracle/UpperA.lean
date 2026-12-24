import OneOracle.Middle
import Model.S2.SpDefs
import Model.SR.SimR
/-! The simulators of the sealed layer read on credit. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.RO Quant.Cnt

def box {K : Kem1} : BQ K → Nat | .hash _ => 2 | _ => 0
theorem liftB_rp {K : Kem1} {α : Type} {m : α → Nat} {k : Nat} {P : Sb → Prog Bytes Y α} (h : RP (fun _ => 2) False m k P) :
    RP (box (K := K)) False m k fun sb => liftB (P sb) := by
  induction h with
  | ret x l => exact .ret x l
  | ask x _ ih =>
    refine RP.ask (BQ.hash x) fun a => ?_
    cases a
    case y y => exact ih y
    all_goals exact .coin _ fun b => b.elim
  | coin d _ ih => exact .coin d ih
  | read c _ ih => exact .read c ih
  | more _ l ih => exact .more ih l
  | _ => exact False.elim ‹_›

namespace SR
open E2E.SR
variable {K : Kem1} {α β : Type}
def gain : E2E.SR.SQ K → Nat | .idl _ c => 2 * c.isHash | _ => 0
def MR (F : Sb → E2E.SR.M K α) : Prop := ∀ x, RP gain False none' 0 fun sb => F sb x
theorem MR.const (T : E2E.SR.M K α) : MR fun _ => T := fun _ => .const _
theorem MR.bind {F : Sb → E2E.SR.M K α} {G : Sb → α → E2E.SR.M K β} (h : MR F) (h' : ∀ a, MR (G · a)) :
    MR fun sb => (F sb).bind (G sb) := fun x => (h x).bind fun r => h' r.1 r.2
theorem MR.ite {p : Prop} [Decidable p] {F G : Sb → E2E.SR.M K α} (h : MR F) (h' : MR G) : MR fun sb => if p then F sb else G sb := by
  split
  · exact h
  · exact h'
variable (xa : Rho → Mat) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat)
theorem loc_mr (σ) {T : Sb → BP K α} (h : RP box False none' 0 T) : MR fun sb => E2E.SR.loc cd nk cm σ (T sb) := fun x =>
  h.via (f := fun _ => E2E.SR.locImpl cd nk cm σ.shown) (fun y q => by
    cases q
    case hash b => exact .ask _ fun _ => .const _
    all_goals exact .const _) x
theorem one_mr (σ h P rid cs k t φ x s) : MR fun sb => E2E.SR.sOne (K := K) cd U ⟨xa, sb⟩ nk cm σ h P rid cs k t φ x s := by
  unfold E2E.SR.sOne
  dsimp only
  refine (MR.const _).bind fun _ => .ite (.const _) ((MR.const _).bind fun _ => (MR.const _).bind fun _ => .ite (.const _) ((MR.const _).bind fun σ => ?_))
  exact (loc_mr cd nk cm σ (liftB_rp (picks_rp xa ..))).bind fun L => .const _
theorem step_rp (named : Bool) (z q) :
    RP gain False none' 0 fun sb => E2E.SR.sstep (K := K) cd U cap ⟨xa, sb⟩ np nk cm named z q := by
  refine RP.map (m := none') ?_ _ fun _ => Nat.le_refl _
  suffices h : ∀ σ, MR fun sb => E2E.SR.sstep0 (K := K) cd U cap ⟨xa, sb⟩ np nk cm named σ q from h _ _
  intro σ
  cases q
  case phase h t x s lk =>
    simp only [E2E.SR.sstep0, E2E.SR.sPhase]
    split
    · split
      · exact .ite (.const _) (.ite (one_mr xa cd U nk cm _ _ _ _ _ _ _ _ _ _) (.const _))
      · exact .const _
    · exact .const _
  all_goals exact fun _ => .of_eq fun _ => rfl
theorem impl_rp (g q) : RP (fun c : E2E.Cmd => 2 * c.isHash) False (fun _ => gain q) 0 fun _ => implS (K := K) g q := by
  cases q
  case idl p c => exact .coin _ fun _ _ => .ask c fun _ => .ret _ (Nat.le_of_eq (Nat.zero_add _).symm)
  all_goals exact .const _
end SR

namespace TS
open E2E.TS E2E.TR
variable {K : Kem1} {α β : Type}
def gain : E2E.TS.SQ K → Nat | .idl _ c => 2 * c.isHash | _ => 0
def MR (F : Sb → E2E.TS.M K α) : Prop := ∀ x, RP gain False none' 0 fun sb => F sb x
theorem MR.const (T : E2E.TS.M K α) : MR fun _ => T := fun _ => .const _
theorem MR.bind {F : Sb → E2E.TS.M K α} {G : Sb → α → E2E.TS.M K β} (h : MR F) (h' : ∀ a, MR (G · a)) :
    MR fun sb => (F sb).bind (G sb) := fun x => (h x).bind fun r => h' r.1 r.2
theorem MR.ite {p : Prop} [Decidable p] {F G : Sb → E2E.TS.M K α} (h : MR F) (h' : MR G) : MR fun sb => if p then F sb else G sb := by
  split
  · exact h
  · exact h'
variable (xa : Rho → Mat) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat)
theorem loc_mr (σ) {T : Sb → BP K α} (h : RP box False none' 0 T) : MR fun sb => E2E.TS.loc cd nk cm σ (T sb) := fun x =>
  h.via (f := fun _ => E2E.TS.locImpl cd nk cm σ.shown) (fun y q => by
    cases q
    case hash b => exact .ask _ fun _ => .const _
    all_goals exact .const _) x
theorem one_mr (σ h P rid cs k t φ x s) : MR fun sb => E2E.TS.sOne (K := K) cd U ⟨xa, sb⟩ nk cm σ h P rid cs k t φ x s := by
  unfold E2E.TS.sOne
  dsimp only
  refine (MR.const _).bind fun _ => .ite (.const _) ((MR.const _).bind fun _ => (MR.const _).bind fun _ => .ite (.const _) ((MR.const _).bind fun σ => ?_))
  exact (loc_mr cd nk cm σ (liftB_rp (picks_rp xa ..))).bind fun L => .const _
theorem step_rp (named : Bool) (z q) :
    RP gain False none' 0 fun sb => E2E.TS.sstep (K := K) cd U cap ⟨xa, sb⟩ np nk cm named z q := by
  refine RP.map (m := none') ?_ _ fun _ => Nat.le_refl _
  suffices h : ∀ σ, MR fun sb => E2E.TS.sstep0 (K := K) cd U cap ⟨xa, sb⟩ np nk cm named σ q from h _ _
  intro σ
  cases q
  case phase h t x s lk =>
    simp only [E2E.TS.sstep0, E2E.TS.sPhase]
    split
    · split
      · exact .ite (.const _) (.ite (one_mr xa cd U nk cm _ _ _ _ _ _ _ _ _ _) (.const _))
      · exact .const _
    · exact .const _
  all_goals exact fun _ => .of_eq fun _ => rfl
theorem impl_rp [Tb K] (g₂ z q) :
    RP (fun c : E2E.Cmd => 2 * c.isHash) False (fun _ => gain q) 0 fun _ => S2.Sp.implE (K := K) g₂ cd nk cm z q := by
  cases q
  case idl p c => exact .coin _ fun _ _ => .ask c fun _ => .ret _ (Nat.le_of_eq (Nat.zero_add _).symm)
  all_goals exact .const _
end TS
theorem stepE_rp {K : Kem1} (xa : Rho → Mat) (cd U cap c g g₂ named z q) : RP (fun c : E2E.Cmd => 2 * c.isHash) False none' 0 fun sb =>
    S2.Sp.stepE (K := K) cd U cap c g g₂ named ⟨xa, sb⟩ z q :=
  letI : Tb K := ⟨g⟩
  ((TS.step_rp xa cd U cap c.np c.nk c.cm named z.1 q).via (f := fun _ => S2.Sp.implE g₂ cd c.nk c.cm)
    (TS.impl_rp cd c.nk c.cm g₂) z.2).map _ fun _ => Nat.le_refl _
end Threshold.Moulin.OneOracle
