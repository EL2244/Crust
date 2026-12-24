import MoulinMajority.Threshold.Proof.Top
import Common.Hops.Proof.SolverShape
/-! # How often one answer of the common game calls the oracles -/
noncomputable section
namespace MoulinMajority.Threshold
open Classical Function Common Common.Threshold
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type} {c : Ora → Bool} {I : GameState G → Prop}

theorem serve_spends (h : ∀ x z, I z → Law.Spends c (core x z) 1024 fun y _ => I y.2) {p : Moves G α} {m z}
    (u : Law.Calls Move.isOra p 0) (v : Law.Calls (!Move.isOra ·) p m) (i : I z) :
    Law.Spends c (p.serve core z) (1024 * m) fun y _ => I y.2 := by
  induction p generalizing m z with
  | ret a => exact i
  | draw q k ih => exact fun b n => ih b (u b n) (v b n) i
  | ask x k ih =>
    have e : x.isOra = false := by simpa using u.1
    obtain ⟨v₁, v₂⟩ := v
    simp only [e, Bool.not_false, Bool.toNat_true] at v₁ v₂
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le v₁
    rw [Nat.mul_add, Nat.mul_one]
    refine Law.spends_bind.2 (((h x z i).add _).imp fun r n ⟨j, a, b⟩ => Hop.spends_mono (ih r.1 ?_ ?_ a) (b ▸ Nat.le_add_left ..))
    exacts [by simpa using u.2 r.1, by simpa using v₂ r.1]
theorem answer_spends (c : Ora → Bool) : ∃ I : GameState G → Prop, I .init ∧ ∀ (x : Threshold.Move (scheme G)) (g : Config (scheme G)),
    ¬ x.isOracle → I g.shared → Law.Spends c ((model G).answer x g) 5120 fun y _ => I y.2.shared := by
  obtain ⟨I, i₀, h⟩ := host_real_spends (G := G) (c := c)
  refine ⟨I, i₀, fun x g n i => ?_⟩
  cases x with
  | oracle z => exact (n rfl).elim
  | corrupt j => rw [Model.answer, if_neg fun u => u.1]; exact i
  | ideal who x =>
    rw [Model.answer]
    split_ifs with u
    swap; · exact i
    have : who.filter (fun i => decide (¬ g.log.Corrupt i)) = none := by
      rcases who with _ | i
      exacts [rfl, by simp [Option.filter, u i rfl]]
    show Law.Spends c (_ <$> (x.serve (who.filter _)).serve core g.shared) _ _
    rw [this]
    cases x <;> exact i
  | step j run x =>
    rw [Model.answer]
    split_ifs with u
    swap; · exact i
    refine fun a _ => show Law.Spends c (Prog.bind (((scheme G).step j run x a (g.state j)).serve _ g.shared) _) 5120 _ from
      Law.spends_bind.2 ?_
    have : (fun (a : Ask G) z => (call (R := Two Ora.Ans Ask.Ans) (.inr a)).serve ((scheme G).link g.log.Corrupt j) z) =
        fun a z => (a.serve (some j)).serve core z := by
      funext a z; rw [serve_call]
      show (a.serve (Option.filter _ (some j))).serve core z = _
      rw [show Option.filter (fun k => decide (¬ g.log.Corrupt k)) (some j) = some j by simp [Option.filter, u.1]]
    show Law.Spends c (((step (g.state j) run x).via _).serve _ g.shared) _ _
    rw [via_serve', this, ← via_serve']
    exact (serve_spends h (few_step ..).1 (few_step ..).2 i).imp fun ⟨⟨_, _⟩, _⟩ _ v => v
end MoulinMajority.Threshold
