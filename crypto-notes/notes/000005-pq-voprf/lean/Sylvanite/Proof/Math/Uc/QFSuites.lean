import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Uc.QFSuites
import Sylvanite.Proof.Math.Uc.QFWhole
import Sylvanite.Proof.Math.Uc.QFGoodSuites
import Sylvanite.Proof.Math.Uc.QFRenOf
import Sylvanite.Proof.Math.Uc.QFSideB
/-! The foreign hop for each suite. -/
open ENNReal
namespace Sylvanite.Final.Uc.QF
open Quantum Nizk Foreign
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} [∀ q, Fintype (RR q)]
  [∀ q, Nonempty (RR q)] (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k)

variable (RR) in
/-- The hop, for a prefix of `q₀` queries and a context of `q` queries, `n` loads and `nO` outputs. -/
def Hop : Prop :=
  ∀ (M : Reg (Z C c k QR)) (α ρ : Type) (pre : Comp (Z C c k QR) (RZ C c k QR RR) ρ) hon
    (G : ρ → Ctx₀ RR M α) q₀ q n nO, pre.Cost wH2 0 → pre.QBound q₀ → (∀ r, (G r).Cost wPin₀ 0) →
    (∀ r, (G r).Cost wHash₀ q) → (∀ r, (G r).Cost wLoad₀ n) → (∀ r, (G r).Cost wOut₀ nO) →
    ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) →
    rt (Ex (w₀ W Good (ctx₀ pre hon G)) g) ≤
      rt ((rt (Ex (w₂ W Good pc (renamer W Good pc M) (ctx₀ pre hon G)) g) +
        dRen (loadCalls k) (Fintype.card Digest : ℝ≥0∞)⁻¹ q n nO) ^ 2 +
        dlKey (loadCalls k) (q₀ + q) n nO ^ 2) + cmKey (loadCalls k) (q₀ + q) n nO

variable {Good}
theorem hop_keys {a Nice} (ok : k.Ok num(level) a) (hG : k.C.Good (P := P) = Good)
    (hK : (C.suite (Nz C c k)).KeyBound Good Nice (2 ^ 2048)⁻¹) : Hop RR W Good pc :=
  fun _ _ _ _ _ _ _ _ _ _ h₀ hq₀ hp hq hl ho _ hg =>
    have L := laws (RR := RR) W Good pc (KeyCfg.sys_costs ok _)
    hop₀ W Good pc _ (online_keys W pc ok hG hK)
      (L.renames_of (qb_load W Good pc (KeyCfg.sys_costs ok _)) (insens_find W Good pc) _
        fun _ G _ hg => L.valB (inside W Good pc) G hg) h₀ hq₀ hp hq hl ho hg

open Suites

set_option maxRecDepth 4000 in
protected theorem _root_.Sylvanite.SuiteId.foreign_hop (s : SuiteId) (ht : s.tagged) (W pc) : Hop (C := s.C) (c := s.cl) (k := s.key) RR W
    s.priv.Good pc := hop_keys W pc s.keyOk s.good s.noShort

end Sylvanite.Final.Uc.QF
