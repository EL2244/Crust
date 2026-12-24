import SpongeKem.RouteRun
import SpongeKem.RouteLaw
import SpongeKem.RouteOk
import Model.AX.Cuts
/-! J and PRF move from H to a table of their own. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)

def Verifies (E : Env) (o : Out) (T : BP K Bool) : Prop := T = .ret false ∨ T = liftB (verifyProg E o.1 o.2.1 o.2.2)
def meets (k N : Nat) : Rat := k * N / 2 ^ 256 + (N : Rat) ^ 2 / 2 ^ 512
theorem meets_ge (k a m : Nat) : Rt.cost (1 / 2 ^ 512) (1 / 2 ^ 256) ((a + 2 * m + 2) * a) ((a + 2 * m + 2) * k) ≤ meets k (a + 2 ^ 9 * (m + 1)) := by
  refine Rat.le_trans (Rt.cost_le Rt.laws.pos (Nat.mul_le_mul (show _ ≤ a + 2 ^ 9 * (m + 1) by omega) (show _ ≤ a + 2 ^ 9 * (m + 1) by omega))
    (Nat.mul_le_mul_right k (show _ ≤ a + 2 ^ 9 * (m + 1) by omega))) (le_of_eq' ?_)
  generalize a + 2 ^ 9 * (m + 1) = N
  simp only [Rt.cost, meets, Rat.natCast_mul, Rat.div_def]
  generalize ((2 : Rat) ^ 512)⁻¹ = x
  generalize ((2 : Rat) ^ 256)⁻¹ = y
  grind
theorem up_over {C R S α : Type} (st : S → C → BP K (R × S)) (B : Prog C R α) (z : S) :
    AX.up (B.via st z) = B.via (fun z q => AX.up (st z q)) z := by
  induction B generalizing z with
  | ret a => rfl
  | coin d k ih => simp only [via, AX.up, ih]
  | ask q k ih => simp only [via, up_bind, ih]
theorem big_ne : univ Big ≠ [] := E2E.PF.univ_ne (α := Big) (h := ⟨big0⟩)
variable (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (E : Env) (τ : Tbl) {a m : Nat} (G : PP Bool)
theorem route_le (pr) (fin : Env → Out → RWorld K → BP K Bool) (hf : ∀ o s, Verifies E o (fin E o s)) (B : RC Out)
    (ha : B.Budget RCmd.isHash a) (hm : B.Budget RCmd.isMsg m) (h : ∀ Ω, (under Ω G).E ind ≤
      (under Ω ((rprog U cap np false pr (fun _ => B) fin E).via (@boxP (kit (kor τ Ω)) cd nk cm) ({}, {}))).E hit) :
    runP G ind ≤ (tables.E fun j => runP ((rprog U cap np false pr (fun _ => routed (mixJ τ j) B) fin E).via
      (@boxP (kit (mixJ τ j)) cd nk cm) ({}, {})) hit) + meets nk (a + 2 ^ 9 * (m + 1)) := by
  have e : ∀ (k : Kit) B, (rprog U cap np false pr (fun _ => B) fin E).via (boxP cd nk cm) ({}, {}) =
      ((Rt.gameS U cap np E pr fin).bare B {}).via (boxPA cd nk cm) ({}, {}) := fun k B => by
    rw [← Rt.up_boxed, rprog, up_bind, up_over]; rfl
  simp only [e] at h ⊢
  exact Rat.le_trans (Rt.game_le Rt.laws (Rt.gameS_ok hf) big_ne (n := ([], [])) (z := {}) ha hm rfl rfl G h)
    (Rat.add_le_add_left.2 (meets_ge ..))
theorem route_leA (pr) (fin : EndA K Out) (hf : ∀ o V s, Verifies E o (fin E o V s)) (B : RCA Out)
    (ha : B.Budget (RCmdA.cost RCmd.isHash 0) a) (hm : B.Budget (RCmdA.cost RCmd.isMsg 1) m) (h : ∀ Ω, (under Ω G).E ind ≤
      (under Ω ((rprogA U cap np false pr (fun _ => B) fin E).via (@boxPA (kit (kor τ Ω)) cd nk cm) ({}, {}))).E hit) :
    runP G ind ≤ (tables.E fun j => runP ((rprogA U cap np false pr (fun _ => routedA (mixJ τ j) U B) fin E).via
      (@boxPA (kit (mixJ τ j)) cd nk cm) ({}, {})) hit) + meets nk (a + 2 ^ 9 * (m + 1)) :=
  Rat.le_trans (Rt.game_le Rt.laws (Rt.gameA_ok (pr := pr) hf) big_ne (n := (([], []), U)) (z := { U := U }) ha hm ⟨rfl, rfl⟩ rfl G h)
    (Rat.add_le_add_left.2 (meets_ge ..))
end Threshold.Moulin.Ora
