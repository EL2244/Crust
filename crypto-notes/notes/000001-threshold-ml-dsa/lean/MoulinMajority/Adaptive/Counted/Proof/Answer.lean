import MoulinMajority.Adaptive.Counted.Proof.PlanTop
import MoulinMajority.Adaptive.Counted.Proof.AnswerLay
/-! # The answers to queries -/
noncomputable section
set_option exponentiation.threshold 10300
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8000
namespace MoulinMajority.Adaptive.Code
open Common Cost Cost.Val MoulinMajority.Counted.Answer
open Cost.Data (code)
open MoulinMajority.Counted (Prices)
open MoulinMajority.Counted.Forgery (Tolls)

theorem answers {G : Setup} {Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {y : Prices} [Flips E] [Tolls E y.g]
    {ρ e n ora rho A set v c} {hash : Bytes → Prog (Q' ⊕ Z) (Two R' V) Out} (mat : ∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25)
    (H : Holding e n ora) (h : Reads rho A set v) (below : ∀ x, Cost.Ex E 0 (Port.low E R' ρ e n) (pair (code x) (num 0)) (hash x) (sized (2 ^ 18)) c
      ((code x).size + 6 + y.g * ((code x).size / 1088 + 2))) : Answers (G := G) E y nums ρ e n (ansOf hash ora rho A set) (answerBy c) v := by
  obtain ⟨_, t, h, rfl⟩ := h
  intro z hz
  cases z with
  | h x => exact plays_h (t := pair _ (pair _ (pair _ t.snd))) h.2 x (below x)
  | a x => exact plays_a (kept_low H) rfl mat x
  | tie sid ω l => exact plays_tie (kept_low H) sid ω l
  | _ => cases hz
theorem queries : Answered nums := by
  refine ⟨⟨answerBy (.comp .ask (.comp .id .fst)), by decide +kernel, Cost.Plain.mono (m := anyCall) inferInstance (by decide), ?_⟩,
    answerBy (.comp .ask (.pair (.num 0) .fst)), by decide +kernel, ?_⟩
  · intro G Z V E y _ _ T e n ora rho A set v mat H h
    refine ⟨answers mat H h fun x => ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1, q.2.trans (by norm_num)⟩, ?_⟩⟩, fun j hj a _ g u => ?_⟩
    · have := T.hash (Cost.pack x)
      change 3 + (code x).size + 1 + (0 + E.toll (.inl (num (Cost.pack x)))) ≤ _ + y.g * ((num (Cost.pack x)).size / 1088 + 2); omega
    · obtain ⟨_, t, -, rfl⟩ := h
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      exacts [lay_h, lay_a, lay_tie]
  · intro G Z V E y _ _ T e n ora rho A set v mat toll H h
    refine answers mat H h fun x => ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1, q.2.trans (by norm_num)⟩, ?_⟩⟩
    have := (toll _).trans_le (T.hash (Cost.pack x))
    change 3 + (1 + (code x).size + 1) + 1 + (0 + E.toll (.inl (pair (num 0) (num (Cost.pack x))))) ≤ _ + y.g * ((num (Cost.pack x)).size / 1088 + 2); omega
end MoulinMajority.Adaptive.Code
