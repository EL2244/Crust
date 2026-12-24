import Sylvanite.Proof.Math.Passwords.Sure.YardCost
import Sylvanite.Proof.Math.Passwords.LiveKit
import Sylvanite.Spec.Passwords.CrowdUses
/-! The resources of the reductions in games that are `Covered`. -/
namespace Sylvanite.Pw.Sure
open Final Final.Model Final.Uc Nizk Quantum
variable {Leak G α : Type} {RG : G → Type} {γ : Game G RG α} {ω : Weights G} (V : ∀ U, Covered γ ω U)
include V

theorem at_of {M : Model Bytes H} {o : Oprf M Leak} {hard} {uses : Count → ℕ × ℕ → ℕ → Env M free Leak Bool → Prop}
    (h : ∀ n g t E, o.fits n g t → 0 < n.key → Within E Call.srvCalls Call.cliCalls n → Calls E Call.wHash g.1 →
      Calls E Call.wCorrupt g.2 → uses n g t E) : o.FrugalAt hard uses γ ω := fun _ b _ ⟨hA, f⟩ =>
  h _ _ _ _ f hA.pos ((V b.keys).within hA).1 ((V b.keys).within hA).2 ((V b.keys).corrupts hA)

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes) {κ : Numbers} (R : ℕ)

section
variable {D : Data C (proofs C.hashes c k)} [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  (hC : C.id < 256) {real : ∀ {free}, ℕ∞ → Env Rom free Leak Bool → ENNReal}
include hC
theorem at_plain (h : D.Simulates f real κ) : (D.plainOprf f hard κ).FrugalAt hard (D.plainUses f) γ ω :=
  at_of V fun n g t E ok u w c _ => (h _ (fun b e => .inl (outside_of_free C hC b e).1) ⊤ E n g.1 t w c u ok).2
theorem at_capped (h : D.SimulatesVerifiable f real κ) : (D.verOprf f hard κ).FrugalAt hard (fun n g t E =>
      Uses (D.setup fun _ _ => pure (Data.emptyTag, [])) (D.ucRed f (min R n.finish : ℕ) n.key (n.hash + g.1) 0 E) t
        (n.eval + n.finish) (n.hash + g.1 + n.finish * D.spec.nOut)) γ ω := by
  refine at_of V fun n g t E ok u w c _ => ?_
  exact (h _ (fun b e => .inl (outside_of_free C hC b e).1) (min R n.finish) E n g.1 t w c u
    ((Nat.add_le_add_left (min_le_right ..) _).trans ok)).2
end

end Sylvanite.Pw.Sure
