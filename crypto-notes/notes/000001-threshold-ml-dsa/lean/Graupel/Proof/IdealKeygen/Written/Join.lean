import Graupel.Proof.IdealKeygen.Opened.Join
import Graupel.Proof.IdealKeygen.Tied
import Graupel.Proof.IdealKeygen.Written.Link
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after the ideal key generation: the bounds for the game on one coin -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common.Threshold
open Common (Gains)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem quantumRandom (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
    (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d k M : ℕ) (tn : T ≤ N) (most : N ≤ 128) (few : #C < T)
    (pos : 0 ≤ ε) (right : Correct E ε) (cap : B.Caps (isOracle F T N) 1 q d k) (b : ∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) :
    let A : Adversary F T N := B.shadow
    (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤ quantumBound (d * q + calls (q + k) M) ε
      (collision F ((toCollision F T N C).run A ())) (machinery F T N C A) (core F T N C A) := by
  intro A
  have main := random_gained F T N C A tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
    (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨-, r, l, s, c, -⟩ := signs F T N C A
  exact OneMore.quantum_fold (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
    ENNReal.toReal_nonneg most pos r l s c (LastMessage.mixed_beside q d _ M) main
end Graupel.IdealKeygen
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common.Threshold
open Graupel.IdealKeygen.Tied (exchange_calls calls_exchange caps_exchange alike_exchange law_alike)
variable {Ω : Type} {coin : Coin Ω} {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party) (count : Count)
theorem calls_recoined {c : Call F T N → Bool} (same : ∀ s t x b, Law.Calls c (exchange F T N s t x b) (c x).toNat) {A : Adversary F T N Ω} {n}
    (h : ∀ x, Law.Calls c (A x) n) (x) : Law.Calls c (recoined coin F T N A x) n :=
  fun _ _ => calls_exchange F T N _ x.1 (same _ _) _ _ _ (h _)
theorem keeps : Keeps := fun E F T N Ω coin M => by
  refine ⟨fun A qH b x => ⟨calls_recoined (fun s t x b => (exchange_calls F T N s t x b).1) (fun x => (b x).1) x,
    calls_recoined (fun s t x b => (exchange_calls F T N s t x b).2) (fun x => (b x).2) x⟩, fun B q d h caps sends => ?_⟩
  have same (x) : Alike ((quantum coin F T N B).shadow x) (recoined coin F T N B.shadow x) :=
    Alike.draw _ fun ω _ => alike_exchange F T N _ x.1 (caps.2 _) _ _
  exact ⟨⟨caps.1, fun y ω _ => caps_exchange F T N _ y.1 (caps.2 _) _⟩, fun x => ((same x).calls_iff M).2
    (calls_recoined (fun s t x b => (exchange_calls F T N s t x b).2) sends x), same⟩
theorem plain_alike {B B' : IdealKeygen.Adversary F T N} (h : ∀ x, Alike (B x) (B' x)) :
    lazy Cell.dist (plain C count B) (fun _ => none) = lazy Cell.dist (plain C count B') fun _ => none :=
  (Out.law_random ..).symm.trans ((law_alike _ (Alike.bind_right _ fun _ => Alike.bind_right _ fun _ => Alike.bind_right _ fun _ =>
    Alike.bind_right _ fun _ => Alike.bind_right _ fun _ => Alike.bind_left ((h _).serve_left _ _) _)).trans (Out.law_random ..))
theorem unforgeable : Unforgeable := fun count E F T N C ε Ω coin A qH M tn most few pos right blind b => by
  refine (forge_le_plain coin C count blind A).trans (add_le_add le_rfl ?_)
  have b' := (keeps E F T N Ω coin M).1 A qH b
  cases count
  · exact (plain_eq_opened C _).trans_le (Opened.random E F T N C ε _ qH M tn most few pos right b')
  · exact (plain_le_late C .answered nofun _).trans (IdealKeygen.random E F T N C ε _ qH M tn most few pos right b')
  · exact (plain_le_late C .released nofun _).trans (IdealKeygen.random E F T N C ε _ qH M tn most few pos right b')
theorem quantumUnforgeable : QuantumUnforgeable := fun count E F T N C ε Ω coin B q d h M tn most few pos right blind caps sends => by
  refine (forge_le_plain coin C count blind _).trans (add_le_add le_rfl ?_)
  obtain ⟨caps', sends', same⟩ := (keeps E F T N Ω coin M).2 B q d h caps sends
  rw [← plain_alike C count same]
  cases count
  · exact (plain_eq_opened C _).trans_le (Opened.quantumRandom E F T N C ε _ q d h M tn most few pos right caps' sends')
  · exact (plain_le_late C .answered nofun _).trans (IdealKeygen.quantumRandom E F T N C ε _ q d h M tn most few pos right caps' sends')
  · exact (plain_le_late C .released nofun _).trans (IdealKeygen.quantumRandom E F T N C ε _ q d h M tn most few pos right caps' sends')
end Graupel.IdealKeygen.Written
