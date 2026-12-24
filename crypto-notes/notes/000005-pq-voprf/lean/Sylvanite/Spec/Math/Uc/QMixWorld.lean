import Sylvanite.Spec.Uc.QMixPhys
import Sylvanite.Spec.Math.Protocol.Omu.Queries
/-! The ideal world as a program over a private oracle and further calls. -/
namespace Sylvanite.Final.Uc
open Quantum Model Sylvanite.Comp
variable {Q O Ω C α : Type} {R : Q → Type} {RΩ : Ω → Type} {RC : C → Type}
abbrev Wide (RΩ : Ω → Type) (R : Q → Type) (O : Type) : Ω ⊕ (Q ⊕ Point) → Type := SumR RΩ (XR R O)

/-- The query that gets `blank` at the points of `L`. -/
noncomputable def maskWide {M' : Reg (Ω ⊕ (Q ⊕ Point))} (blank : O) (L : Point → Prop)
    (q : Query (Wide RΩ R O) M') : Query (Wide RΩ R O) M' where
  at' := q.at'
  σ H := q.σ (joinH (fun c => H (.inl c)) (blanked blank L fun x => H (.inr x)))
  dom := q.dom
  reads H H' w h := q.reads _ _ w fun x hx => by
    have := h x hx
    rcases x with x | x | p <;> simp [joinH, blanked, this]
  keeps H := q.keeps _

variable (R RΩ RC) in
/-- A world whose effects are operations on a register and the calls `C`. Only its programs are used. -/
@[reducible] noncomputable def wideWorld [∀ c, Nonempty (RC c)] [∀ q, Nonempty (R q)]
    (M' : Reg (Ω ⊕ (Q ⊕ Point))) (bytes : O → Bytes) (blank : O) : World Q R O where
  M := { E := Op (Wide RΩ R O) M' ⊕ C
         RE := SumR OpR RC
         σ := Unit
         init := PMF.pure ()
         step := fun
          | .inl (.inl (.act I)), _ => (I.born M'.init).map fun o => (o.1, ())
          | .inl (.inl (.query _)), _ => PMF.pure ((), ())
          | .inl (.inr _), _ => PMF.pure (Classical.arbitrary _, ())
          | .inr (.inl _), _ => PMF.pure (Classical.arbitrary _, ())
          | .inr (.inr _), _ => PMF.pure (blank, ())
         cost := fun _ => 0 }
  gate L
    | .inl (.query q) => ask (Q := (Op _ M' ⊕ C) ⊕ _) (R := SumR (SumR OpR RC) (XR R O))
        (.inl (.inl (.query (maskWide blank L q))))
    | e => ask (Q := (Op _ M' ⊕ C) ⊕ _) (R := SumR (SumR OpR RC) (XR R O)) (.inl e)
  bytes := bytes
  blank := blank

end Sylvanite.Final.Uc
