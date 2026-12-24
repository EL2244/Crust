import SpongeKem.UsesA
import SpongeKem.Bud
import SpongeJoin.Top
import OneOracle.Count
import OneOracleAdaptive.Sealed
import Model.AG.Main
/-! The two solvers read the table of SampleInBall a bounded number of times. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Q Skel.Dist Classical E2E E2E.RO E2E.AX E2E.Fig Quant.Cnt OneOracle
attribute [local irreducible] unifT MM.FinT.elems xaLaw envLaw a1025 forger solveOf tblLaw AG.koAll2 conv convA

theorem simP_rp {L : Kem1} {α : Type} (xa : Rho → Mat) (cd U cap np nk cm) {B : RAdv L α} {m : Nat} (a : RP none' False none' m fun sb => B ⟨xa, sb⟩) :
    RP (fun c : E2E.Cmd => 2 * c.isHash) False none' m fun sb => simP L cd U cap np nk cm false B ⟨xa, sb⟩ :=
  ((a.via (SR.step_rp xa cd U cap np nk cm false) _).via (f := fun _ => SR.implS) SR.impl_rp _).map _ fun _ => Nat.le_refl _
section
variable {a b c : Nat} {U : Setup} {cap : Caps} {d : Dist Orc.Pad}
theorem drawn {Q A α : Type} {g : Q → Nat} {F : Env → Tbl → Prog Q A α} (h : ∀ xa O, RP g False none' c fun sb => F ⟨xa, sb⟩ O) (xa) :
    RP g False none' c fun sb => .coin (tblLaw d ⟨xa, sb⟩) (F ⟨xa, sb⟩) := by
  simp only [tblLaw_same xa d]
  exact .coin _ fun O _ => h xa O
/-- The solvers for a forger F over ideal channels that draws a table first. -/
theorem forger_reads {F : Env → Tbl → Prog E2E.Cmd E2E.Ans Out} (h : ∀ E O, (F E O).Budget E2E.Cmd.isHash a ∧ (F E O).Budget E2E.Cmd.isMsg b)
    (hr : ∀ xa O, RP (fun c : E2E.Cmd => 2 * c.isHash) False none' c fun sb => F ⟨xa, sb⟩ O) {u : Nat}
    (l : c + 2 * (a + 384 * b + 3) + 4096 * (8 * b) + 1 ≤ u) :
    reads u (solveOf (forger U cap a1025 false (fun E => .coin (tblLaw d E) (F E)) (forged (Signed U)))) := fun M t =>
  uses_of (.more (readsC a1025 U cap _ (fun j E => PG.both_bud U cap false E j (fun E => .coin (tblLaw d E) (F E)) _
    (fun a b g => PG.forged_bud a b g _) (fun O _ => (h E O).1) fun O _ => (h E O).2) (drawn hr) M t) l)
theorem forgerA_reads {F : Env → Tbl → Prog AL.CmdA AL.AnsA Out} (h : ∀ O, AL.WithinI (F · O) a b)
    (hr : ∀ xa O, RP (fun c : AL.CmdA => 2 * c.isHash) False none' c fun sb => F ⟨xa, sb⟩ O) {u : Nat}
    (l : c + 2 * (a + 384 * b) + 4096 * (8 * b) + 1 ≤ u) :
    reads u (solveOf (AG.koAll2 a1025 cap.blk cap.kg (AG.adv2 AG.simB U cap (fun E => .coin (tblLaw d E) (F E)) (AL.forgedA .one)))) := fun M t =>
  uses_of (.more (idealB a1025 _ _ U cap .one (A := fun E => .coin (tblLaw d E) (F E)) (fun E => ⟨fun O _ => (h O E).1, fun O _ => (h O E).2⟩)
    (drawn hr) M t) l)
/-- The solver under adaptive corruption, for any forger B in the model. -/
theorem solverA_reads {B : Env → (O : Tbl) → Prog (RCmdA (Perm.mlkemAt O)) (RAnsA (Perm.mlkemAt O)) Out} {q n k r : Nat}
    (h : ∀ O, WithinA (B · O) (q + 2 ^ 32 * n + 2 * (2 * n) + 2) a (2 * n) b) (hr : ∀ xa O, RP none' False none' (q + 2 * 2 ^ 31 * n) fun sb => B ⟨xa, sb⟩ O) :
    reads (3 * (q + 2 ^ 34 * (n + 1))) (solveOf (AG.koAll2 a1025 cap.blk cap.kg (AG.adv2 AG.simB (wide U cap) cap
      (fun E => .coin (tblLaw d E) fun O => AG.simP (Perm.mlkemAt O) codec U cap n k r false (B · O) E) (AL.forgedA .one)))) :=
  forgerA_reads (fun O => (AG.hopsA (Perm.mlkemAt O)).refB codec U cap n k r false _ (B · O) _ _ _ _ (h O))
    (fun xa O => AR.simP_rp xa _ _ _ _ _ _ _ (hr xa O)) (by omega)
end
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n)
  (m : Nat) (W : Num → Com) {z : Size} {q : Nat}
include hC
theorem reduce_reads (hn : z.n ≤ 2 ^ 59) {A : Adv XQ} (h0 : A.Budget Cmd.isXof q) (hh : A.Budget isHead z.q) (h1 : A.Budget Cmd.isCall z.n)
    (hr : ∀ xa O, RP none' False none' (z.q + 2 ^ 31 * z.n) fun sb => padR code room W (setupOf W) ⟨xa, sb⟩ O A) :
    reads (3 * (z.q + 2 ^ 33 * (z.n + 1))) (reduce code room m W A z).solve :=
  have w := fun E O => (inner_within O (padR_within (room := room) (W := W) hC (setupOf W) E O A h0 hh h1)).2 E
  forger_reads (fun E O => (SR.hopRef (Perm.mlkemAt O) codec (setupOf W) (z.per m).lim.cap z.n z.k z.r false (by omega)).2.2 _
    (fun E => conv O (routed O (padR code room W (setupOf W) E O A))) E _ _ (w E O).1 (w E O).2.2.1)
    (fun xa O => simP_rp xa _ _ _ _ _ _ (inner_rp O (hr xa O))) (by omega)
theorem reduceA_reads {A : AdvA (Cmd XQ) Forgery} (h0 : A.Budget (·.cost Cmd.isXof 0) q) (hh : A.Budget (·.cost isHead 0) z.q)
    (h1 : A.Budget (·.cost Cmd.isCall 1) z.n)
    (hr : ∀ xa O, RP none' False none' (z.q + 2 * 2 ^ 31 * z.n) fun sb => padA code room ⟨xa, sb⟩ O W A) :
    reads (3 * (z.q + 2 ^ 34 * (z.n + 1))) (reduceA code room m W A z).solve :=
  solverA_reads (fun O E => (inner_withinA O _ (padA_within (room := room) (W := W) hC E O A h0 hh h1)).2 E) fun xa O => inner_rpA O _ (hr xa O)
end Threshold.Moulin.Ora
