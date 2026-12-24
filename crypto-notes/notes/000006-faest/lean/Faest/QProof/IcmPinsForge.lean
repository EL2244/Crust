import Faest.Spec.QIdealSanity
import Faest.QProof.IcmPins
import Faest.QProof.IcmForgeBase
/-! The budgets and rows of `QLevelsIdeal`. -/
namespace Faest.QI.Pins
open Prog hiding pure bind
variable {S : Sig} {m d : Nat} {α : Type}

theorem atMost_weaken {P P' : S.Q → Bool} {p p' : Query → Bool} (h : ∀ q, P' q = true → P q = true)
    (h' : ∀ q, p' q = true → p q = true) {B : QProg S m d α} (e : B.AtMost P p 0) : B.AtMost P' p' 0 := by
  induction B with
  | pure a => trivial
  | unif i k ih => exact fun i => ih i (e i)
  | query q k ih =>
    simp only [QProg.AtMost] at e ⊢
    split at e
    · exact absurd e.1 (by decide)
    · rename_i g; rw [ite_eq_right fun g' => g (h q g')]; exact fun r => ih r (e r)
  | gate U hU k ih => exact ih e
  | measure b k ih => exact fun i => ih i (e i)
  | qquery x put hk k ih =>
    simp only [QProg.AtMost] at e ⊢
    split at e
    · exact absurd e.1 (by decide)
    · rename_i g
      rw [ite_eq_right fun g' => g (by obtain ⟨w, a, b⟩ := List.any_eq_true.1 g'; exact List.any_eq_true.2 ⟨w, a, h' _ b⟩)]
      exact ih e

theorem qIForgerBudgets : QIForgerBudgets := fun C q qs => by
  refine ⟨fun A h => ⟨Forge.bounded_given h, fun pk => (h pk).2.2⟩, fun B => ⟨fun X hB hX h0 pk => ⟨fun t => ?_, ?_, ?_⟩,
    ?_⟩⟩
  · exact QProg.AtMost.bind0 (atMost_weaken (fun q e => by cases q <;> first | rfl | cases e) (fun _ _ => rfl) h0)
      fun _ => (blind_atMost _ _ (fun _ => rfl) _ _ _).2 ((hB pk).1 t)
  · exact QProg.AtMost.bind0 (atMost_weaken (fun q e => by cases q <;> first | rfl | cases e) (fun _ _ => rfl) h0)
      fun _ => (blind_atMost _ _ (fun _ => rfl) _ _ _).2 (hB pk).2
  · exact Forge.calls_bind hX fun _ => calls_blind _
  · have e adv : Ctx.QIForger.avg ⟨B.d, fun pk => (B.run pk).blind⟩ adv = icm fun E => adv (C.withE E) ⟨B.d, B.run⟩ :=
      congrArg icm (funext fun E => congrArg _ (congrArg (Ctx.QForger.mk B.d) (funext fun pk => given_blind _ E)))
    exact ⟨e, fun η => e fun D B => D.advQPrg η (D.qPrgAdv (D.famRand B) D.finEuf)⟩

theorem qIdealRowsSpelled : QIdealRowsSpelled := fun fin adv advDet advSecret h s T b hT A => by
  have num (q l : Nat) : ((2 ^ 14 * q * q + 2 ^ 22 * 2 ^ 64 : Nat) : Rat) / 2 ^ l = (2 ^ 14 * q * q + 2 ^ 86) / 2 ^ l := by
    congr 1; simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow]; grind
  have lq (r : QRow) (a b' c) (e : r.lq = (some a, b', c)) (l) :
      r.logQ l = some (if l = 128 then a else if l = 192 then b' else c) := by
    unfold QRow.logQ; rw [e]; split <;> rfl
  have z (l) : ofBits l [] = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [getLsbD_ofBits]
  refine ⟨fun hA => ?_, fun hA => ?_, fun hA h1 h2 => ?_⟩
  · have := h { game := .once, lq := (some 50, 81, 113) } (by simp [qRows]) rfl s T b hT _ (lq _ _ _ _ rfl _) A hA
    simp only [QRow.adv, QRow.target, ite_self, Rat.pow_one, num] at this
    exact this
  · have := h { game := .rand, lq := (some 40, 72, 104) } (by simp [qRows]) rfl s T b hT _ (lq _ _ _ _ rfl _) A hA
    simp only [QRow.adv, QRow.target, ite_self, Rat.pow_one, num] at this
    exact this
  · have := h { game := .det, lq := (some 29, 54, 76) } (by simp [qRows]) rfl s T b hT _ (lq _ _ _ _ rfl _) A hA
    simp only [QRow.adv, QRow.target, ite_self, Rat.pow_one, num] at this
    have := this h1 h2 []
    simp only [z] at this
    exact this

end Faest.QI.Pins
