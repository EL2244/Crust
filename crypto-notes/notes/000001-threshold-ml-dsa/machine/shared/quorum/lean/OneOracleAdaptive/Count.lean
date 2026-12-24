import OneOracleAdaptive.Upper
import OneOracleAdaptive.Sealed
import OneOracleAdaptive.Middle
import Adaptive.EndS
import Adaptive.EndT
import Adaptive.SeedTop
import Adaptive.ManyTDef
/-! The counts for the reductions under adaptive corruption. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Classical E2E E2E.RO E2E.AX E2E.AC E2E.AG E2E.AN E2E.Fig Quant.Cnt
open Target (still)
open Threshold.Orc (budget_map)

def FewA (z : Size) (s : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol) : Prop :=
  ∀ M t, Quant.Uses (3 * z.all 0) fun sb => (.ofProg (s sb M t) : QP still Bytes Y Sol)
variable {W : Num → Com} {z : Size} {ν : Nat} {γ : Rat}
theorem forgerA_few {L : Kem1} {B : RAdvA L Out} {b c : Nat} (h : WithinA B (z.q + 2 ^ 32 * z.n) b (2 * z.n) c)
    (hr : ∀ xa, RP none' False none' (z.q + 2 * 2 ^ 31 * z.n) fun sb => B ⟨xa, sb⟩) :
    FewA z (solveOf (forgerA (AG.simP L) simB codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false a1025 B)) := fun M t => by
  unfold forgerA callers
  exact uses_of (.more (idealB a1025 _ _ _ _ .one ((hopsA L).refB codec (setupOf W) z.cap z.n z.k z.r false _ B _ _ _ _ h)
    (fun xa => AR.simP_rp xa codec (setupOf W) z.cap z.n z.k z.r false (hr xa)) M t) (by unfold Size.all; omega))

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep} (hR : Refines code room Rep) (C : Moulin.Clock)
include hR
theorem lateA_few {A} (h : Moulin.Within some W A z ν γ) : FewA z (Adaptive.reduce code room W A z).solve :=
  forgerA_few (advF_within hR h) fun xa => advLate_rp xa room hR.cost_le h _
theorem clockedA_few {α : Type} {A : AdvA (Timed XQ) α} (h : Moulin.Within Timed.cmd W A z ν γ) (f) :
    FewA z (redOf (AG.simP K) simB W z (clockedA C.model (advLT code room C W A f))).solve :=
  forgerA_few (hopTimed K C.model _ _ _ _ _ _ (advLT_within hR.cost h f)).2 fun xa => clockedA_rp xa _ (advLT_rp xa room hR.cost_le C h f)
theorem lateT_few {A} (h : Moulin.Within Timed.cmd W A z ν γ) : FewA z (Adaptive.reduceT code room W C A z).solve := clockedA_few hR C h _
theorem lateBT_few {A} (h : Moulin.Within Timed.cmd W A z ν γ) : FewA z (Adaptive.reduceMT code room W C A z).2.1.solve := clockedA_few hR C h _
theorem lateB_few {A} (h : Moulin.Within some W A z ν γ) : FewA z (Adaptive.reduceB code room W A z).solve :=
  let ⟨a, b, c, d, h0, h1, h2, h3, h4, h5⟩ := h
  lateA_few (ν := ν) hR ⟨a, b, c, d, budget_map h0 _, budget_map h1 _, budget_map h2 _, budget_map h3 _, budget_map h4 _, budget_map h5 _⟩
theorem lateD_few {A} (h : Moulin.Within some W A z ν γ) : FewA z (reduceD code room W A z).solve :=
  have b := fun pad => within_tR (Z := seedsK) (padS_within (room := room) hR.cost h pad)
  have J : WithinA (advD code room W A) _ _ _ _ := fun E =>
    ⟨fun pad _ => (b pad E).1, fun pad _ => (b pad E).2.1, fun pad _ => (b pad E).2.2.1, fun pad _ => (b pad E).2.2.2⟩
  forgerA_few J fun xa => advD_rp xa room hR.cost_le h
theorem lateTD_few {A} (h : Moulin.Within Timed.cmd W A z ν γ) : FewA z (reduceTD code room W C A z).solve :=
  have b := fun pad => within_tT (Z := seedsK) (padTS_within (room := room) (C := C) hR.cost h pad)
  have J : CWithinA (advTD code room C W A) _ _ _ _ := fun E =>
    ⟨fun pad _ => (b pad E).1, fun pad _ => (b pad E).2.1, fun pad _ => (b pad E).2.2.1, fun pad _ => (b pad E).2.2.2⟩
  forgerA_few (hopTimed mlkemS C.model _ _ _ _ _ _ J).2 fun xa => clockedA_rp xa _ (advTD_rp xa room hR.cost_le C h)
theorem lateH_few {A} (h : Moulin.Within some W A z ν γ) : FewA z (Adaptive.reduceH code room (AS.simS K) AS.simG W A z).solve := fun M t => by
  have b := fun pad E => padA_within (room := room) hR.cost W A h.2.2.2.2.1 h.2.2.2.2.2.1 pad E
  have J : WithinA (Adaptive.advH code room W A) _ _ _ _ := fun E => ⟨fun pad _ => budget_map (b pad E).1 _,
    fun pad _ => budget_map (b pad E).2.1 _, fun pad _ => budget_map (b pad E).2.2.1 _, fun pad _ => budget_map (b pad E).2.2.2 _⟩
  have hn := h.2.2.2.1
  unfold Adaptive.reduceH
  exact uses_of (.more (idealG a1025 _ _ _ _ ((AS.hopFound K codec (setupOf W) z.cap z.n z.k z.r ν (by omega) (setsOf h.1) _).2 _ _ _ _ J)
    (fun xa => AR.simS_rp xa codec (setupOf W) z.cap z.n z.k z.r (advLate_rp xa room hR.cost_le h _)) M t) (by unfold Size.all; omega))
end Threshold.Moulin.OneOracle
