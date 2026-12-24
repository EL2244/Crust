import Graupel.Adaptive.Whole.Proof.HopToss
import Graupel.Resets.Proof.HopWait
/-! # Graupel under copies: coins that are due are fresh -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law side_free table_countable)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (B : Caller E)

/-- The code over the games on coins makes one call below for each oracle call or coin. -/
theorem toss_counts (P : Setting E) (κ : Dealt) :
    let c := waiting (π := Book (Input E)) P κ (Pad.realHost (pads P) fun z => table (.pad z))
      fun x (_ : Unit) => (·, ()) <$> call (R := Two (fun _ : Toss.Call coins => Digest) Table'.Ans) (Sum.inl x)
    Follows (countJudge (Whole.sided (fun x : Toss.Call coins => x.isAsk.toNat) 0)) c c (fun k _ s s' n => s.Same s' ∧ k ≤ n)
      ⟨0, 1, 1, 0, 0, 0, 0, 0⟩ :=
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  waiting_follows κ (j := countJudge _) (Low := fun k a a' n => k ≤ n) (fun _ _ _ _ _ => le_trans) (fun _ _ z _ => side_free _ z)
    (fun x k p _ _ _ w r => Judge.mono (countJudge _) (Still.padReal le (fun z => side_free _ (Falls.Wide.Table'.pad z)) x p k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩)
    (toss := fun x _ => (·, ()) <$> call (Sum.inl x)) (toss' := fun x _ => (·, ()) <$> call (Sum.inl x))
    fun x k _ _ _ _ (w : ℕ) r => have r : k + x.isAsk.toNat ≤ w := by cases e : x.isAsk <;> simpa [e] using r
      ⟨(Nat.le_add_left ..).trans r, fun v => ⟨(v, ()), rfl, Nat.le_sub_of_add_le r⟩⟩
theorem toss_asks {k : ℕ} (h : ∀ i, Law.Calls (fun _ => true) (B i) k) : Law.Calls Toss.Call.isAsk ((tossing F n N C rel).run B ()) k := by
  have := vault_costs F n N C rel (ν := Table'.law) (s₀ := Waiting.start (.start : Book (Input E)) ())
    (ok := fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) _ _ (toss_counts (setting F n N C .some) .some).up toss_counts
    (fun k => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl⟩) (B := B) (K := 1 * k)
    fun i => Whole.costs_of_calls (h i) fun x => by unfold Rates.of; split_ifs <;> simp
  exact Law.calls_mono (this.calls fun _ => le_rfl) (by simp)
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def tossPart : Up.Part (realPads F n N C rel) ((tossing F n N C rel).comp (Toss.ideal coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
/-- The code over the box follows the code with the routine of the box, at tables that agree. -/
theorem toss_follows (g₀ : coins.X ⊕ coins.K × Digest → Digest) {gL gR : (z : Table') → z.Ans} (same : ∀ z : Table', z.shared → gL z = gR z)
    (pad : ∀ z, gL (.pad z) = gR (.pad z)) (coin : ∀ z, gR (.coin z) = g₀ (.inl z)) (new : ∀ z, gR (.fresh z) = g₀ (.inr z))
    (P : Setting E) (κ : Dealt) : Follows
      (simJudge (Up.beside gL fun x t => fixed g₀ (Toss.host coins (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u))) x t))
        (Up.beside gR bottom.host))
      (waiting (π := Book (Input E)) P κ (Pad.realHost (pads P) fun z => table (.pad z)) fun x _ => (·, ()) <$> call (Sum.inl x))
      (waiting P κ (Pad.realHost (pads P) fun z => table (.pad z))
        (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
      (fun _ _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins) .zero := by
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.1 = a'.1 ∧ w.1 = a'.2) (o := 0)
    (fun _ _ _ _ _ _ r => r) (fun _ _ z h => side_same z (same z h)) ?_ ?_
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (Still.padReal (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = c') (fun _ _ _ _ r => r)
      (fun z => side_same (Falls.Wide.Table'.pad z) (pad z)) x p k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  · rintro x k p c _ c' ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.mapL _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.toss (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) (fun κ u => ?_) x t k _ trivial)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩)) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    · exact still_pure (g₀ (.inl z)) (fun _ => lawWith_call ..) fun t => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) (coin z))
    · exact still_pure (g₀ (.inr (κ, u))) (fun _ => lawWith_call ..) fun t =>
        (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) (new (κ, u)))
theorem toss_entry : (Toss.ideal coins).chance ((tossing F n N C rel).run B) ≤ (realPads F n N C rel).chance B := by
  have : ∀ z, Countable (((tossing F n N C rel).comp (Toss.ideal coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (tossPart F n N C rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  let gL (z : Table') : z.Ans := g (.inl z); let gR : (z : Table') → z.Ans := (tossPart F n N C rel).pull g
  refine vault_le F n N C rel _ bottom gL gR (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins)
    (fun _ _ _ z => side_same (Falls.Wide.Table'.top z) rfl) (fun _ s s' t _ b p r => indB_le ?_) rfl rfl
    (toss_follows (gL := gL) (gR := gR) (fun z => g (.inr z)) (fun z h => by cases z <;> first | rfl | cases h)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ B
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show t = _ from r.2.2]; tauto
theorem tosses (box : Toss.Bound) : Tosses := fun _ F n N C rel B _ _ _ k h =>
  (box coins _ k (toss_asks F n N C rel B h)).trans (add_le_add (toss_entry F n N C rel B) (le_of_eq (by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 71 * 2 ^ 441 from pow_add 2 71 441]; generalize (2 : ℝ) ^ 441 = x; push_cast; ring)))
end Graupel.Resets.Wide
