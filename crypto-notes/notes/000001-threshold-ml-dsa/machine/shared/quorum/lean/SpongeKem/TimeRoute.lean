import SpongeKem.TimeOk
import SpongeKem.Route
import SpongeKem.Bud
import Adaptive.TBud
/-! J and PRF move to their table, in the game with the clock. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX E2E.AC Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)

theorem via_via {D R Q A Q' A' S S' α β : Type} (f : S → D → Prog Q A (R × S)) (g : S' → Q → Prog Q' A' (A × S')) (B : Prog D R α)
    (k : (α × S) × S' → Prog Q' A' β) (s : S × S') : ((B.via f s.1).via g s.2).bind k =
      (B.via (fun s q => ((f s.1 q).via g s.2).map fun r => (r.1.1, r.1.2, r.2)) s).bind fun r => k ((r.1, r.2.1), r.2.2) := by
  induction B generalizing s with
  | ret a => rfl
  | coin d h ih => exact congrArg (Prog.coin d) (funext fun b => ih b s)
  | ask q h ih => rw [via, via, via_bind, bind_bind, bind_bind, map_bind']; exact congrArg _ (funext fun r => ih _ (r.1.2, r.2))
theorem routedT_bud (O : Tbl) {c : RCmd K → Nat} {u : Nat} (hc : ∀ x, c (.hash x) = u) {B : CCA Out} {k n m : Nat} (h : Budget (CCmdA.cost c k) B n)
    (hm : Budget (CCmdA.cost RCmd.isMsg 1) B m) : Budget (CCmdA.cost c k) (routedT O B) (n + 2 * u * m + 2 * u) :=
  (Budget.via (impl := turnT O) (fun _ q => match q with
    | .c (.base q) => Orc.budget_map (budget_belowA (budget_upA (turn_bud O hc _ _ q))) _
    | .c (.tick _) => ⟨Nat.le_add_right .., fun _ => trivial⟩
    | .corrupt _ => ⟨Nat.le_add_right .., fun _ => trivial⟩) (h.add (hm.scale (2 * u))) _).bind fun _ =>
      Orc.budget_map (budget_belowA (budget_upA (ahead_bud hc ..))) _
variable (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (E : Env) (τ : Tbl) {a m : Nat} (G : PP Bool) (C : E2E.RO.Clock)
theorem route_leT (fin : EndA K (Out × CS)) (hf : ∀ o V s, Verifies E o.1 (fin E o V s)) (B : CCA Out)
    (ha : B.Budget (CCmdA.cost RCmd.isHash 0) a) (hm : B.Budget (CCmdA.cost RCmd.isMsg 1) m) (h : ∀ Ω, (under Ω G).E ind ≤
      (under Ω ((rprogA U cap np false (fun _ _ => True) (timedA C fun _ => B) fin E).via (@boxPA (kit (kor τ Ω)) cd nk cm) ({}, {}))).E hit) :
    runP G ind ≤ (tables.E fun j => runP ((rprogA U cap np false (fun _ _ => True) (timedA C fun _ => routedT (mixJ τ j) B) fin E).via
      (@boxPA (kit (mixJ τ j)) cd nk cm) ({}, {})) hit) + meets nk (a + 2 ^ 9 * (m + 1)) := by
  have e : ∀ B, rprogA U cap np false (fun _ _ => True) (timedA C fun _ => B) fin E = (Rt.gameT C cap np E fin).bare B (({}, []), { U := U }) :=
    fun B => by
      simp only [rprogA, timedA, if_true]
      exact via_via (clkA C) (rctrlA cap E np false) B _ (({}, []), { U := U })
  simp only [e] at h ⊢
  exact Rat.le_trans (Rt.game_le Rt.laws (Rt.gameT_ok hf) big_ne (n := (([], []), [])) (z := (({}, []), { U := U })) ha hm
    ⟨rfl, rfl, rfl, fun _ y => absurd y List.not_mem_nil⟩ rfl G h)
    (Rat.add_le_add_left.2 (meets_ge ..))
theorem routedT_within (O : Tbl) {h r : Nat} {B : CCA Out} (w : CWithinA (fun _ => B) h r m a) :
    CWithinA (fun _ => routedT O B) (h + 2 * m + 2) r m a := fun E =>
  ⟨routedT_bud O (u := 1) (fun _ => rfl) (w E).1 (w E).2.2.1, (routedT_bud O (u := 0) (fun _ => rfl) (w E).2.1 (w E).2.2.1).mono (by omega),
    (routedT_bud O (u := 0) (fun _ => rfl) (w E).2.2.1 (w E).2.2.1).mono (by omega),
    (routedT_bud O (u := 0) (fun _ => rfl) (w E).2.2.2 (w E).2.2.1).mono (by omega)⟩
end Threshold.Moulin.Ora
