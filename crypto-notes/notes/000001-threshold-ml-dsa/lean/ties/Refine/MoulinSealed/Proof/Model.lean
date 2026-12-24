import Refine.MoulinSealed.Proof.Base
/-! # The model's steps around the inner step -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)

theorem value_ite {Q : Type} {A : Q → Type} {α : Type} (ans : (q : Q) → A q) (c : Prop) [Decidable c] (p q : Prog Q A α) :
    value ans (if c then p else q) = if c then value ans p else value ans q := by split <;> rfl
theorem value_want (ans : (x : Want G) → x.Ans) (x : Want G) : value ans (want x) = ans x := rfl
theorem asks_due (v s y) : R.asks i keys hedge (.due v s y) = decide (y = R.due i keys v s) := by
  simp only [Reading.asks, Want.real, value_map, value_mapM]; rfl
theorem value_pure {Q : Type} {A : Q → Type} {α : Type} (ans : (q : Q) → A q) (a : α) : value ans (pure a : Prog Q A α) = a := rfl
theorem value_first (a : Proc G) (sum : Option Mark) (d : a.depth = 1) : value (R.asks i keys hedge) (pure sum.isNone) = decide (sum = dueAt R i keys a) := by
  rw [dueAt, if_pos d]; rcases sum with _ | y <;> simp [value_pure]
theorem value_due (a : Proc G) (sum : Option Mark) (d : a.depth ≠ 1) : value (R.asks i keys hedge)
    (sum.elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y)) = decide (sum = dueAt R i keys a) := by
  rw [dueAt, if_neg d]; rcases sum with _ | y
  · simp [value_pure]
  · exact (asks_due ..).trans (by simp)
theorem model_claim {V : Type} (D : Sealed.Form G V) (l : Sessions.Shares G) (a : Proc G) : ModelClaim R i keys hedge D l a := by
  constructor
  · intro nonces list ask rid
    unfold Reading.runs Proc.begin
    rw [value_bind, value_want, value_ite]
    split
    · rfl
    · simp only [value_bind, value_want, value_pure]
      exact ⟨_, _, rfl, rfl, rfl, rfl, fun z => by split <;> nofun⟩
  · intro r handed tags sum list ask
    unfold Reading.runs Proc.reply
    dsimp only
    rw [value_bind, value_want, value_ite]
    by_cases c₁ : list i ≠ ask (.hash (.part handed tags sum))
    · rw [if_pos c₁, if_pos (.inl c₁)]; rfl
    rw [if_neg c₁]
    by_cases d : a.depth = 1 <;> [rw [if_pos d, value_bind, value_first R i keys hedge a sum d, value_ite]; rw [if_neg d, value_bind, value_due R i keys hedge a sum d, value_ite]]
    all_goals
      by_cases c₂ : sum ≠ dueAt R i keys a ∨ r.request.1 ≠ []
      · rw [if_pos (by simpa using c₂), if_pos (.inr c₂)]; rfl
      rw [if_neg (by simpa using c₂), if_neg (by tauto)]
      simp only [value_bind]
      generalize e : value (R.asks i keys hedge) (want (.hash (.view a.th r _))) = th
      rw [show ask (.hash (.view a.th r _)) = th from e]
      generalize value (R.asks i keys hedge) (a.inner ..) = y
      obtain ⟨⟨c, tg⟩, mem⟩ := y
      cases c <;> first | rfl | (dsimp only; rw [value_ite]; split <;> rfl)
  · intro ask
    unfold Reading.runs Proc.stop
    show value ask _ = _
    clear_value ask
    rw [value_ite]
    split
    · rfl
    · rw [value_bind, value_bind, value_bind, value_mapM]; rfl
end Refine.MoulinSealed
