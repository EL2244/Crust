import Rime.Estimates.Proof.ExpandA.Plan
import Rime.Estimates.Repair.Proof.Bound.Route
import Rime.Estimates.Repair.Proof.ExpandA.Spec
import Rime.Estimates.Repair.Proof.HashBytes.Plan
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Keygen
variable {I Q α Z O β : Type} {R : Q → Type}
export Rime.Estimates.Wide (Kept widenFull Apart expands Slots Slotted Hides' Three Seen' byStreams byMatrix Swaps Exact)
export Rime.Estimates.Wide (Off Homed)
structure Route.Holds (p : Route) : Prop where
  top : p.toRoute.Holds
  home : ∀ G (T : Signer G) C' ld r, let D := p.S.toDealt T C' ld r
    ∃ home put get, Homed D.ν (p.homes T C' ld r) home put get ∧ ∃ keep : Dealt.Input G → D.σ → Prop,
      (∀ i, Leaves (keep i ·.2) (D.first i)) ∧ (∀ i x s, keep i s → Leaves (keep i ·.2) (D.host x s)) ∧
      ∀ i rho s, keep i s → D.host (.ora (.a rho)) s =
        if rho = i.1 then .ret (i.2.1, s) else .ask (.inr (home rho)) fun v => .ret (get rho v, s)
  reads : ∀ G (T : Signer G) C' ld w r, Keygen.Fit T C' ld w → let D := p.S.toDealt T C' ld r
    ∃ ans, D.Reads Call.isOra Dealt.Call.isOra (fun s => p.data T C' ld s.2.2) ans (max · (p.width G)) ∧
      (∀ d z, Plain (.ora z) → Off (fun y => ∃ z, y = .inr z ∧ (p.homes T C' ld r z).isSome) (ans d (.ora z))) ∧
      Bound.CodedIf p.codes (fun x => x.isOra && decide (Plain x)) Dealt.Call.isOra ans (p.width G)
def Plants (p : Route) : Prop := ∀ G (T : Signer G) c C' ld r (A : Attacker T),
  (dealtGame T c C').chance ((p.S.toDealt T C' ld r).run ((toMat T).run A)) = (dealtGame T c C').chance ((planted p T C' ld r).run A)
def Slotting : Prop := ∀ G (T : Signer G) C' ld w l, Keygen.Fit T C' ld w → Whole.Ending l →
  (∃ σ, Slots { Repair.game T .weak with last := l } Call.isOra Plain typed (.ora <| .a ·) (fun _ A => A) σ (work G w)) ∧
  ∀ C : Whole.Coding T, ∃ σ, Slots (Whole.game C false l) Whole.Ask.isOra (Bare C) (bytes C) (.hash <| .a ·) (fun _ A => A) σ (work G w)
def Passing (p : Route) : Prop :=
  (∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) ok ask read A (v : Gains) N, (∀ rho, o (ask rho)) → v.Bounds (Ask.isOra o) A →
    Sends (Ask.isOra o) A N → let B := (narrow I R α ok ask read).run A; (v.under (· + 1) 0).Bounds o B ∧ Sends o B N) ∧
  ∀ G (T : Signer G), (∀ (C : Whole.Coding T) A (v : Gains) N, v.Bounds (Ask.isOra Whole.Ask.isOra) A → Sends (Ask.isOra Whole.Ask.isOra) A N →
      v.Bounds mark ((toWide C).run A) ∧ Sends mark ((toWide C).run A) N) ∧
    ∀ C' ld w r A (v : Gains) N, Keygen.Fit T C' ld w → v.Bounds mark A → Sends mark A N → let B := (planted p T C' ld r).run A
      (v.under (max · (p.width G)) ((w + 1) * (N + 2))).Bounds Dealt.Call.isOra B ∧ Sends Dealt.Call.isOra B (N + 2)
def Commutes : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) (A : Both C), (Whole.toTyped C false).run
  ((narrow _ Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A).run A) = (toMat T).run ((toWide C).run A)
end Rime.Estimates.Repair.Wide
