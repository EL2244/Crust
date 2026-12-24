import SpongeKem.ReadsTop
import SpongeKem.TimeRoute
import SpongeJoin.TimeTop
/-! The adversary against ML-KEM for the game with the clock reads the tables a bounded number of times. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog E2E E2E.RO E2E.AX E2E.AC Spec Classical
open Perm (Reads toO ofO)
variable {α β : Type} {xa : Tbl → Rho → Mat} {sb : Sb} {m : α → Nat} {k : Nat}

theorem belowA_rd {c : RCmd K → Nat} {F : Tbl → RCA α} (h : Rd (RCmdA.cost c 0) m k F) : Rd (CCmdA.cost c 0) m k fun O => belowA (F O) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [belowA]
    cases x with
    | c x => exact .ask (c := CCmdA.cost c 0) (.c (.base x)) ih
    | corrupt p => exact .ask (c := CCmdA.cost c 0) (.corrupt p) ih
  | coin d _ ih => simp only [belowA]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
theorem turnT_rd (s) (q : CCmdA K) : Rd (CCmdA.cost nil 0) nil (q.cost RCmd.isHash 0) fun O => turnT O s q := by
  rcases q with (d | x) | p
  · exact .pass (fun _ => .ret _ (Nat.le_refl _)) rfl
  · exact (belowA_rd (upA_rd (turn_rd _ s.1 x))).map _ fun _ => Nat.le_refl _
  · exact .pass (fun _ => .ret _ (Nat.le_refl _)) rfl
theorem routedT_rd {F : Tbl → CCA Out} (h : Rd (CCmdA.cost RCmd.isHash 0) nil k F) : Rd (CCmdA.cost nil 0) nil k fun O => routedT O (F O) :=
  (h.via turnT_rd _).bind fun _ => (belowA_rd (upA_rd (.zero _))).map _ fun _ => Nat.le_refl _
theorem clocked_rd (D : E2E.RO.Clock) {F : Tbl → CCA Out} (h : Rd (CCmdA.cost RCmd.isHash 0) nil k F) :
    Rd (RCmdA.cost nil 0) nil k fun O => ((routedT O (F O)).via (clkA D) ({}, [])).map (·.1) := by
  rw [show RCmdA.cost (K := K) nil 0 = nil from funext fun q => by cases q <;> rfl]
  exact ((routedT_rd h).via (f := fun _ => clkA D) (fun _ _ => .zero _) _).map _ fun _ => Nat.le_refl _
variable {code : Entry → Lang.Proc} (room : Setup → E2E.Head → Nat → Nat → Prop) (C : Moulin.Clock) {W : Num → Com} {A : AdvA (Timed XQ) Forgery}
theorem padT_rd {N q n : Nat} (hC : ∀ e, ∃ n, n < N ∧ (code e).cost = some n) (f : Forgery → Shade → β) (hq : A.Budget (costT Cmd.isXof 0) q)
    (hn : A.Budget (costT Cmd.isCall 1) n) :
    Rd (CCmdA.cost RCmd.isHash 0) nil (q + 2 * N * n) fun O => padTA code room C W A f O ⟨xa O, sb⟩ := by
  refine (Rd.pot (ψ := fun s : Shade × Time => N * s.1.acts.length) (f := fun O => redTA code room C ⟨xa O, sb⟩ O) (fun s c => ?_)
    (hq.add (hn.scale (2 * N))) ({ W := W, W0 := W }, {})).map _ fun _ => Nat.le_refl _
  cases c with
  | corrupt p => exact .more ((belowA_rd (redF_rd hC s.1 p)).map _ fun _ => Nat.le_refl _) (Nat.le_add_left ..)
  | base c =>
    refine .ite (Rd.map (m := fun r => N * r.2.1.acts.length) ?_ _ fun _ => Nat.le_refl _) (.ret _ (Nat.le_add_left ..))
    unfold redTC
    cases e : inner C s.1.s.w s.2 c with
    | none => exact .pass (fun _ => .ret _ (Nat.le_add_left ..)) rfl
    | some x =>
      refine .more ((belowA_rd (redC_rd room hC s.1 x)).map _ fun _ => Nat.le_refl _) ?_
      unfold inner at e
      repeat' split at e
      all_goals cases e <;> exact Nat.le_refl _
theorem reduceT_counted (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n) (j : Nat) {z : Size} {q h : Nat} (h0 : A.Budget (costT Cmd.isXof 0) q)
    (hh : A.Budget (costT isHead 0) h) (h1 : A.Budget (costT Cmd.isCall 1) z.n) :
    Reads toO ofO (q + 2 ^ 34 * (z.n + 1)) (reduceT code room j W C A z).kem :=
  (corruptible_reads _ _ _ (X := fun E O => clockedA C.model (fun E => routedT O (padTA code room C W A (fun o x => forgery o x.s) O E)) E)
    (fun _ => clocked_rd _ (padT_rd room C hC _ h0 h1))
    fun O => (hopTimed K C.model _ _ _ _ _ _ fun E => routedT_within O (fun _ => padT_within C A hC _ O h0 hh h1 E) E).2).mono (by omega)
end Threshold.Moulin.Ora
