import Sylvanite.Spec.Math.Uc.QFLaws
/-! The register over the parts of the whole oracle, and the transformer of world 2 for programs on the whole oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.QF
open Function
open Quantum Nizk Suite Foreign
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type}
variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {M : Reg (Z C c k QR)}
variable (RR) in
/-- The register over the parts. -/
noncomputable abbrev reg₃ (M : Reg (Z C c k QR)) := (emb C c k QR RR).keep.reg M

/-! ### The transformer of world 2 on the whole oracle -/

variable (Φ : Renamer (RK := RK C c k) (T := T C) (RZ := RZ C c k QR RR) (N := Name C) (Ref := Digest)
  (Key := Key P) (Ld := Bytes) (CK := Suite.ClientKey (C.suite (Nz C c k))) Digest (reg₃ RR M))

/-- The transformer, for programs on the whole oracle. -/
noncomputable def physW : Phys (RZ C c k QR RR) (R2 Digest (RZ C c k QR RR) : Q2 (T C) (Name C) (Z C c k QR) → Type) M ((Z C c k QR) ⊕ FQ Digest Bytes)
    (SumR (RZ C c k QR RR) (FR (Suite.ClientKey (C.suite (Nz C c k))))) (Q2 (T C) (Name C) (Z C c k QR)) (R2 Digest (RZ C c k QR RR)) where
  Z := Φ.Z
  reg := Φ.reg
  e := Φ.e
  z₀ := Φ.z₀
  init_eq := Φ.init_eq
  σ := Φ.σ
  init := Φ.init
  query q := Φ.query ((emb C c k QR RR).keep.query q fun _ => Classical.arbitrary _)
  call
    | .inl q, s => Prod.map (part C c k QR RR q).2 id <$> Φ.call (.inl (part C c k QR RR q).1) s
    | .inr x, s => Φ.call (.inr x) s
  query_local _ s K h := Φ.query_local _ s K ⟨fun _ => h.1 _, fun v w e =>
    congrArg (Option.bind · (emb C c k QR RR).keep.src) (h.2 v w e)⟩
  call_local
    | .inl _, s, K => (Φ.call_local _ s K).map _
    | .inr _, s, K => Φ.call_local _ s K

end Sylvanite.Final.Uc.QF
