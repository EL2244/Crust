import Shamir.Spec.AdaptiveQuantum
import Shamir.EndToEnd.Adaptive
import Shamir.EndToEnd.Quantum
/-! The theorems of Spec/AdaptiveQuantum.lean. -/
namespace Faest.Shamir.E2E.Adaptive
open Prog hiding pure bind
open Faest.Quantum
open Faest.Quantum.Lift (dequantise count_sim)
variable (D : Scenario) {A : QuantumAttacker D.G}

theorem quantumAdvantage_le (ht : 0 < D.G.t) (strong) :
    quantumAdvantage D strong A ≤ overGuesses D.G fun c => (D.corrupting c).quantumAdvantage strong (quantumGuessing D c A) := by
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => dequantise D.H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
  have e : quantumAdvantage D strong A = qnorm (qinit A.d) * advantage D strong B :=
    Rep3.E2E.QLift.acts_prob (Lift.Acts.after D.drawOwner fun o => (((hB _).1.simulate (oracles D (realBox D) o) {}).simulate (drawKeys D.G _) []).map
      (fun r => wins D o strong r.1.1 r.1.2) fun r (h : r.1.1.2 = []) => by simp [wins, Scenario.wins, h])
  have k (c) : (D.corrupting c).quantumAdvantage strong (quantumGuessing D c A) =
      qnorm (qinit A.d) * (D.corrupting c).advantage strong (guessing D c B) :=
    QLift.advantage_eq (D.corrupting c) (A := quantumGuessing D c A) (B := guessing D c B)
      (fun s => (((hB _).1.simulate (copy D c s) {}).simulate (drawKeys D.G _) []).map (·.1.1) fun _ h => h) strong
  simp only [e, k, overGuesses_eq, lsum_mul_left]
  rw [← overGuesses_eq]
  exact Rat.mul_le_mul_of_nonneg_left (advantage_le D ht strong B) (qnorm_nonneg _)

theorem quantumGuessing_bounded (g) {qh qr qs} (h : A.Bounded qh qr qs) : (quantumGuessing D g A).Bounded qh qr qs := fun start =>
  have go {c c' n} (o : Online c) (h : (A.run (start.map (·.1))).AtMost (Request.is c) c' n) : ((quantumGuessing D g A).run start).AtMost c c' n :=
    QProg.AtMost.map (count_sim (fun h => Thr.Count.sim1 (drawKeys_count c) h)
      (count_sim (fun h => Thr.Count.sim1 (S := Requests D.G) (copy_count D g o start) h) h {}) []) (·.1.1)
  have e : Request.is (G := D.G) (fun _ => false) = fun _ => false := funext fun q => by cases q <;> rfl
  ⟨fun t => go (by constructor <;> intros <;> rfl) (by rw [e]; exact (h _).1 t), go online_request (h _).2.1, go online_sign (h _).2.2⟩

theorem quantumGuessingWorks : QuantumGuessing := fun D _ ht => ⟨quantumAdvantage_le D ht, fun c _ _ _ => quantumGuessing_bounded D c⟩

theorem quantumAdaptiveComposes_of (composes : QuantumComposes) : QuantumAdaptiveComposes := fun D M hD hR _ qh qr qs hA strong η hη =>
  Rat.le_trans (quantumAdvantage_le D (pos D hD) strong) (overGuesses_mono fun c hc =>
    composes (D.corrupting c) M (standard_corrupting D c hD hc) (realised_corrupting D c hR) _ qh qr qs
      (quantumGuessing_bounded D c hA) strong η hη)

theorem adaptiveUnforgeable_of (c : AdaptiveComposes) (s : Secure) : AdaptiveUnforgeable := fun D L hD hL =>
  c (D.running L) (D.simulation L) hD (realised_of s hL)

theorem quantumAdaptiveUnforgeable_of (c : QuantumAdaptiveComposes) (s : Secure) : QuantumAdaptiveUnforgeable := fun D L hD hL =>
  c (D.running L) (D.simulation L) hD (realised_of s hL)

end Faest.Shamir.E2E.Adaptive
