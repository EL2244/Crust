import SpongeKem.Def
import Adaptive.JBud
/-! The budgets of the adversaries in the model. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)

theorem onto_bud {Q A Q' A' α : Type} {c : Q → Nat} {c' : Q' → Nat} {f : Q → Q'} {g : A' → A} (hc : ∀ q, c' (f q) ≤ c q) {T : Prog Q A α}
    {n : Nat} (h : Budget c T n) : Budget c' (onto (fun q => .ask (f q) fun a => .ret (g a)) T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (hc q) h.1, fun a => (ih _ (h.2 _)).mono (by have := hc q; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
section
variable {κ : KOps} (κ' : KOps) {α : Type} {h r m a : Nat}
theorem cCmd_cost (q : RCmd κ.kem) : (cCmd κ' q).isHash ≤ q.isHash ∧ (cCmd κ' q).isRo ≤ q.isRo ∧ (cCmd κ' q).isMsg ≤ q.isMsg ∧
    (cCmd κ' q).isKeyed ≤ q.isKeyed := by cases q <;> exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
theorem cAdv_within {B : Prog (RCmd κ.kem) (RAns κ.kem) α} (w : RWithin (fun _ => B) h r m a) : RWithin (fun _ => cAdv κ' B) h r m a := fun E =>
  ⟨onto_bud (fun q => (cCmd_cost κ' q).1) (w E).1, onto_bud (fun q => (cCmd_cost κ' q).2.1) (w E).2.1,
    onto_bud (fun q => (cCmd_cost κ' q).2.2.1) (w E).2.2.1, onto_bud (fun q => (cCmd_cost κ' q).2.2.2) (w E).2.2.2⟩
theorem cCmdA_cost {c : RCmd κ.kem → Nat} {c' : RCmd κ'.kem → Nat} (e : ∀ q, c' (cCmd κ' q) ≤ c q) (n : Nat) :
    ∀ q, RCmdA.cost c' n (cCmdA κ' q) ≤ RCmdA.cost c n q
  | .c q => e q
  | .corrupt _ => Nat.le_refl _
theorem cAdvA_within {B : Prog (RCmdA κ.kem) (RAnsA κ.kem) α} (w : WithinA (fun _ => B) h r m a) : WithinA (fun _ => cAdvA κ' B) h r m a := fun E =>
  ⟨onto_bud (cCmdA_cost κ' (fun q => (cCmd_cost κ' q).1) _) (w E).1, onto_bud (cCmdA_cost κ' (fun q => (cCmd_cost κ' q).2.1) _) (w E).2.1,
    onto_bud (cCmdA_cost κ' (fun q => (cCmd_cost κ' q).2.2.1) _) (w E).2.2.1,
    onto_bud (cCmdA_cost κ' (fun q => (cCmd_cost κ' q).2.2.2) _) (w E).2.2.2⟩
end

variable (O : Tbl)
section
variable {c : RCmd K → Nat} {u : Nat} (hc : ∀ x, c (.hash x) = u)
include hc
theorem askT_bud (tr x) : Budget c (askT tr x) u :=
  Orc.budget_map (T := askH x) ⟨Nat.le_of_eq (hc x), fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩ _
theorem ahead_bud (tr k M) : Budget c (ahead tr k M) (2 * u) :=
  ((askT_bud hc ..).bind fun _ => Orc.budget_map (askT_bud hc ..) _).mono (by omega)
theorem turn_bud (ok s) (q : RCmd K) : Budget c (turn O ok s q) (c q + 2 * u * q.isMsg) := by
  have one : ∀ {β : Type} (q : RCmd K) (f : RAns K → β) (n : Nat), Budget c (.ask q fun a => .ret (f a)) (c q + n) := fun _ _ _ =>
    ⟨Nat.le_add_right .., fun _ => trivial⟩
  cases q <;> first | exact one _ _ _ | skip
  · rw [turn]; split
    · trivial
    · exact (Orc.budget_map (askT_bud hc ..) _).mono (by rw [hc]; omega)
  · rw [turn]
    refine (Budget.bind (n := 2 * u) ?_ fun _ => one _ _ 0).mono (by simp only [RCmd.isMsg]; omega)
    generalize Option.bind _ _ = o
    cases o with
    | none => trivial
    | some k => exact ahead_bud hc ..
theorem routed_bud {B : RC Out} {n m : Nat} (h : Budget c B n) (hm : Budget RCmd.isMsg B m) : Budget c (routed O B) (n + 2 * u * m + 2 * u) :=
  (Budget.via (turn_bud O hc _) (h.add (hm.scale (2 * u))) _).bind fun _ => Orc.budget_map (ahead_bud hc ..) _
theorem routedA_bud (U : Setup) {B : RCA Out} {k n m : Nat} (h : Budget (RCmdA.cost c k) B n) (hm : Budget (RCmdA.cost RCmd.isMsg 1) B m) :
    Budget (RCmdA.cost c k) (routedA O U B) (n + 2 * u * m + 2 * u) :=
  (Budget.via (impl := turnA O) (fun s q => match q with
    | .c q => Orc.budget_map (budget_upA (turn_bud O hc _ _ q)) _
    | .corrupt _ => ⟨Nat.le_add_right .., fun _ => trivial⟩) (h.add (hm.scale (2 * u))) _).bind fun _ =>
      Orc.budget_map (budget_upA (ahead_bud hc ..)) _
end
variable {h r m a : Nat}
theorem inner_within {B : RC Out} (w : RWithin (fun _ => B) h r m a) :
    RWithin (fun _ => routed O B) (h + 2 * m + 2) r m a ∧ RWithin (fun _ => conv O (routed O B)) (h + 2 * m + 2) r m a :=
  have x : RWithin (fun _ => routed O B) (h + 2 * m + 2) r m a := fun E =>
    ⟨routed_bud O (u := 1) (fun _ => rfl) (w E).1 (w E).2.2.1, (routed_bud O (u := 0) (fun _ => rfl) (w E).2.1 (w E).2.2.1).mono (by omega),
      (routed_bud O (u := 0) (fun _ => rfl) (w E).2.2.1 (w E).2.2.1).mono (by omega),
      (routed_bud O (u := 0) (fun _ => rfl) (w E).2.2.2 (w E).2.2.1).mono (by omega)⟩
  ⟨x, cAdv_within (κ := real) (tabled O) x⟩
theorem inner_withinA (U : Setup) {B : RCA Out} (w : WithinA (fun _ => B) h r m a) :
    WithinA (fun _ => routedA O U B) (h + 2 * m + 2) r m a ∧ WithinA (fun _ => convA O (routedA O U B)) (h + 2 * m + 2) r m a :=
  have x : WithinA (fun _ => routedA O U B) (h + 2 * m + 2) r m a := fun E =>
    ⟨routedA_bud O (u := 1) (fun _ => rfl) U (w E).1 (w E).2.2.1,
      (routedA_bud O (u := 0) (fun _ => rfl) U (w E).2.1 (w E).2.2.1).mono (by omega),
      (routedA_bud O (u := 0) (fun _ => rfl) U (w E).2.2.1 (w E).2.2.1).mono (by omega),
      (routedA_bud O (u := 0) (fun _ => rfl) U (w E).2.2.2 (w E).2.2.1).mono (by omega)⟩
  ⟨x, cAdvA_within (κ := real) (tabled O) x⟩
end Threshold.Moulin.Ora
