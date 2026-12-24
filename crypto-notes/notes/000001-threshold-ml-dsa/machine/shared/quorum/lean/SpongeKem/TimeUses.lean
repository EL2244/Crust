import SpongeKem.Uses
import SpongeKem.TimeRoute
import SpongeJoin.TimeTop
/-! The solver for the game with the clock reads the table of SampleInBall a bounded number of times. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Q Skel.Dist Classical E2E E2E.RO E2E.AX E2E.AC E2E.Fig Quant.Cnt OneOracle
open Sponge (St isPerm onCmd)

section
variable (xa : Rho → Mat) {code : Entry → Lang.Proc} (room : Setup → E2E.Head → Nat → Nat → Prop) {N : Nat} (C : Moulin.Clock) (pad : Tbl)
theorem xof_rpT (s : Shade × Time) (p v) : RP none' False (fun r => N * r.2.1.acts.length) (N * s.1.acts.length)
    fun sb => redTA code room C ⟨xa, setAt sb (keyOf p.2.1) v⟩ pad s (.base (.base (.xof p))) := by
  have h : RP none' False (fun r => N * r.2.acts.length) (N * s.1.acts.length)
      fun sb => redC code room ⟨xa, setAt sb (keyOf p.2.1) v⟩ pad s.1 (.xof p) := (upA_rp (xof_rp xa room pad _ _ _ p v _)).map _ fun _ => Nat.le_refl _
  unfold redTA
  exact .ite (RP.map (m := fun r => N * r.2.1.acts.length) ((belowA_rp h).map _ fun _ => Nat.le_refl _) _ fun _ => Nat.le_refl _)
    (.ret _ (Nat.le_refl _))
variable (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n)
include hC
theorem redTA_rp (s : Shade × Time) (c) : RP none' False (fun r => N * r.2.1.acts.length) (price Timed.cmd N c + N * s.1.acts.length)
    fun sb => redTA code room C ⟨xa, sb⟩ pad s c := by
  cases c with
  | corrupt p => exact .more ((belowA_rp (redF_rp xa hC pad s.1 p)).map _ fun _ => Nat.le_refl _) (Nat.le_add_left ..)
  | base c =>
    refine .ite (RP.map (m := fun r => N * r.2.1.acts.length) ?_ _ fun _ => Nat.le_refl _) (.ret _ (Nat.le_add_left ..))
    unfold redTC
    cases e : inner C s.1.s.w s.2 c with
    | none => exact .ask _ fun _ => .ret _ (Nat.le_add_left ..)
    | some x =>
      refine .more ((belowA_rp (redC_rp xa room hC pad s.1 x)).map _ fun _ => Nat.le_refl _) ?_
      unfold inner at e
      repeat' split at e
      all_goals cases e <;> exact Nat.le_refl _
theorem padT_rp (W : Num → Com) {L q n : Nat} (T : List (St × St)) (get) {β : Type} (f : Forgery → Shade → β)
    {A : Perm.AdvP (Adaptive (Timed XQ)) (Threshold.Ans ⊕ Loot Lang.Store)} (hq : A.Budget isPerm q) (h0 : A.Budget (onCmd (costT Cmd.isXof 0)) 0)
    (hn : A.Budget (onCmd (costT Cmd.isCall 1)) n) : RP none' False none' (q + 2 * N * n)
      fun sb => padTA code room C W (Sponge.Five.joined L (.base <| .base <| .xof ·) get T A) f pad ⟨xa, sb⟩ :=
  (joined_rp (ψ := fun s : Shade × Time => N * s.1.acts.length) (redTA_rp xa room C pad hC) (xof_rpT xa room C pad) hq (paid h0 hn (2 * N)) T
    ({ W := W, W0 := W }, {})).map _ fun _ => Nat.le_refl _
end
attribute [local irreducible] unifT MM.FinT.elems xaLaw envLaw a1025 solveOf tblLaw AG.koAll2 padTA clockedA in
theorem reduceT_reads {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n)
    (m : Nat) (W : Num → Com) (C : Moulin.Clock) {z : Size} {q : Nat} {A : AdvA (Timed XQ) Forgery} (h0 : A.Budget (costT Cmd.isXof 0) q)
    (hh : A.Budget (costT isHead 0) z.q) (h1 : A.Budget (costT Cmd.isCall 1) z.n) (hr : ∀ xa O, RP none' False none' (z.q + 2 * 2 ^ 31 * z.n)
      fun sb => padTA code room C W A (fun o x => forgery o x.s) O ⟨xa, sb⟩) :
    reads (3 * (z.q + 2 ^ 34 * (z.n + 1))) (reduceT code room m W C A z).solve :=
  solverA_reads (fun O E => cAdvA_within (κ := real) (tabled O) (fun _ => (hopTimed K C.model _ _ _ _ _ _ fun E =>
      routedT_within O (fun _ => padT_within (room := room) (W := W) C A hC _ O h0 hh h1 E) E).2 E) E)
    fun xa O => onto_rp _ (clockedA_rp xa _ (((hr xa O).beneath _ _).bind fun _ => RP.const (k := 0) _))
end Threshold.Moulin.Ora
