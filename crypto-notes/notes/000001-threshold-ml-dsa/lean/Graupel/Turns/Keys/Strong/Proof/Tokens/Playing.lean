import Graupel.Turns.Keys.Proof.Tokens.PrfCosts
import Graupel.Turns.Keys.Strong.Proof.Tokens.Beyond
import Graupel.Turns.Keys.Strong.Proof.Tokens.MsisCosts
/-! # After key generation, the strong forms with tokens: the counts of the reductions to the PRF and to the hash -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (sided costs_call costs_map costs_via)
open Graupel.Out.Mu (spends_more)
open Graupel.Turns.Whole (PairCall)
open Graupel.Turns.Whole.Priced (costs_routed rate_step)
open WithTokens (toPairPrf)
open WithTokens.Upper (costs_hosted)
export WithTokens.Upper (asks_pairs profile_toPairPrf pays_toCollision profile_toCollision)
attribute [local irreducible] Tamper.Short
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

/-- The reduction to the PRF makes at most 2 ^ 15 calls of its own oracles for each message. -/
theorem budget_toPairPrf (M : ℕ) : ∃ left, (toPairPrf F Z o C (beyond F Z)).Budget (isOracle o) (Solver.oracles fun _ => false)
    left M (2 ^ 15 * (M + 2)) := by
  have side (z : Whole.Oracle) : Proof.Whole.Costs (sided (fun _ : PairCall => 0) 1)
    (call (Sum.inr z) : Prog _ (Two PairCall.Ans Whole.Oracle.Ans) _) 1 := costs_call _ le_rfl
  have mark : ∀ y : PairCall ⊕ Whole.Oracle, (Solver.oracles (fun _ => false) y).toNat ≤ sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> simp
  unfold toPairPrf Whole.toPairPrf Whole.playing
  dsimp only
  rw [Dealt.playing_eq]
  refine ⟨fun (s : Staged (Dealt.Held (Whole.scheme F Z) Unit Whole.Pass.Entry)) m =>
      17922 * m + 8960 * steps F Z s.2.2.1.2.1.log + 2 * s.2.2.1.2.1.log.events.length + 4,
    fun _ => spends_more (k := 1 * 3) ((costs_map (WithTokens.Upper.costs_opening side)).calls mark) (begun_empty F Z C _ _) (by omega)
      fun y r h e => by obtain ⟨a, b⟩ := h; omega,
    fun x s m hx => spends_more (k := 8960) (Proof.Whole.Costs.calls ?_ mark) (hosted_grows F Z o C _ _ _ x s) (by omega)
      fun y r h e => by obtain ⟨a, b⟩ := h; omega, fun a s m => ?_⟩
  · refine (costs_hosted (d := 1) (n := 8960) (Whole.Priced.costs_hosting (fun z _ _ => costs_map (side z))
      fun _ _ _ _ _ => costs_map ?_) x s).mono (if_neg hx).le
    refine (costs_via (costs_routed (d := 1) (e := 0) (a := 0) _ side ?_ ?_) (rate_step ..)).mono (by omega)
    exacts [fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_map (costs_call _ le_rfl)]
  · obtain ⟨t, _ | b, s⟩ := s
    exacts [trivial, Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (calls_beyond F Z (c := fun _ => true) (j := 1)
      (fun _ _ _ _ => le_rfl) s.2 a s.1.2.1) fun _ => calls_one _) (by dsimp only; omega)))]
end Graupel.Turns.Keys.Strong.Tokens
