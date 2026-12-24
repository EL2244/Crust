import Graupel.Adaptive.Whole.Proof.BoxToss
import Graupel.Resets.Keys.Proof.Staged
import Graupel.Resets.Proof.HopToss
/-! # Graupel under copies, after influenced keys: coins that are due are fresh -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable)
open Graupel.Resets.Wide (Rates Waiting setting toss_counts toss_follows)
variable {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (B : Asker S E)

theorem toss_asks {k : ℕ} (h : ∀ i, Law.Calls (fun _ => true) (B i) k) :
    Law.Calls Toss.Call.isAsk ((tossing S F n N C rel).run B ()) k := by
  have := vault_costs S F n N C rel (ν := Table'.law) (s₀ := Waiting.start (.start : Book (Wide.Input E)) ())
    (ok := fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) _ _ (toss_counts (setting F n N C .some) .some).up toss_counts
    (fun k => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl⟩) (B := B) (K := 1 * k) fun i => Whole.costs_of_calls (h i) (by
      rintro ((x | _) | _)
      · show Rates.of _ x ≤ _
        unfold Rates.of; split_ifs <;> simp
      all_goals exact Nat.zero_le _)
  exact Law.calls_mono (this.calls fun _ => le_rfl) (by simp)
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def tossPart : Up.Part (realPads S F n N C rel) ((tossing S F n N C rel).comp (Toss.ideal Wide.coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
theorem toss_entry : (Toss.ideal Wide.coins).chance ((tossing S F n N C rel).run B) ≤ (realPads S F n N C rel).chance B := by
  have : ∀ z, Countable (((tossing S F n N C rel).comp (Toss.ideal Wide.coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (tossPart S F n N C rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  let gL (z : Table') : z.Ans := g (.inl z); let gR : (z : Table') → z.Ans := (tossPart S F n N C rel).pull g
  refine vault_follows S F n N C rel _ bottom gL gR rfl rfl (fun _ => rfl) (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins)
    (fun _ _ _ z => side_same (Falls.Wide.Table'.top z) rfl) (fun _ s s' t _ b p r => indB_le ?_)
    (toss_follows (gL := gL) (gR := gR) (fun z => g (.inr z)) (fun z h => by cases z <;> first | rfl | cases h)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ B
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show t = _ from r.2.2]; tauto
theorem tosses_le : Tosses := fun S _ F n N C rel B _ _ _ k h =>
  (Toss.bound Wide.coins _ k (toss_asks S F n N C rel B h)).trans (add_le_add (toss_entry S F n N C rel B) (le_of_eq (by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 71 * 2 ^ 441 from pow_add 2 71 441]; generalize (2 : ℝ) ^ 441 = x; push_cast; ring)))
end Graupel.Resets.After
