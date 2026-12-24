import Sylvanite.Spec.Uc.QMixPhys
import Sylvanite.Spec.Math.Uc.QForeignDefs
/-! The simulator for mixed keys, from an engine and a transformer that renames last hashes. -/
namespace Sylvanite.Final.Uc
open Quantum Foreign Sylvanite.Comp
variable {Q O T N Z Ω C Leak : Type} {R : Q → Type} {RZ : Z → Type} {RΩ : Ω → Type} {RC : C → Type}

variable (T O RZ) in
abbrev RT : T ⊕ Z → Type := SumR (fun _ => O) RZ

variable (O T R RZ) in
/-- Names are points of the ideal oracle; `T` and `Z` are kept in a table. A query fills the
table on its whole domain; an implementation uses a sparse compressed oracle instead. -/
def own [DecidableEq T] [DecidableEq Z] (name : N → Point) :
    Local (SumR (R2 O RZ : Q2 T N Z → Type) (XR R O)) (XR R O) (RT O T RZ) where
  Φ H G
    | .inl (.inl (.inl t)) => G (.inl t)
    | .inl (.inl (.inr n)) => H (.inr (name n))
    | .inl (.inr z) => G (.inr z)
    | .inr x => H x
  link
    | .inl (.inl (.inl t)) => ask (R := SumR (XR R O) (RT O T RZ)) (.inr (.inl t))
    | .inl (.inl (.inr n)) => ask (R := SumR (XR R O) (RT O T RZ)) (.inl (.inr (name n)))
    | .inl (.inr z) => ask (R := SumR (XR R O) (RT O T RZ)) (.inr (.inr z))
    | .inr x => ask (R := SumR (XR R O) (RT O T RZ)) (.inl x)
  link_eval H G := by rintro (((_ | _) | _) | _) <;> rfl
  link_cost := by
    rintro (((_ | _) | _) | _) <;> first | exact Cost.ask _ | exact (Cost.ask _).mono (Nat.zero_le _)
  src
    | .inl (.inl (.inr n)) => some (.inr (name n))
    | .inr x => some x
    | _ => none
  side
    | .inl (.inl (.inl t)) => {.inl t}
    | .inl (.inr z) => {.inr z}
    | _ => ∅
  dep := by
    rintro (((_ | _) | _) | _) _ _ _ _ h h' <;>
      first | exact h _ rfl | exact h' _ (Finset.mem_singleton_self _)

variable [DecidableEq Q] [DecidableEq T] [DecidableEq N] [DecidableEq Z] [Fintype O] [Nonempty O]
  [∀ q, Nonempty (R q)] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [∀ c, Nonempty (RΩ c)] {M : Reg Q}
  {S : Scheme Q R Leak}

omit [DecidableEq Q] [Fintype O] in
theorem xrNe (x : Q ⊕ Point) : Nonempty (XR R O x) := by cases x <;> infer_instance
attribute [local instance] xrNe

/-- The front for `u` keys, the engine `V`, the transformer `Ψ` beside the ideal oracle, and the table. -/
noncomputable def Mix.final (D : Dummy S) (u : ℕ) (V : Open R O RΩ RC M Leak)
    (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) V.reg.left C RC (Q2 T N Z) (R2 O RZ)) (name : N → Point) :
    QSim R O M Leak :=
  (((Mix.wired D u V).comp (Ψ.beside (YQ Q) (YR R O))).comp
    ((own O T R RZ name).phys Ψ.wide .inl fun x => ask (R := YR R O) (.inl x))).qsim

end Sylvanite.Final.Uc
