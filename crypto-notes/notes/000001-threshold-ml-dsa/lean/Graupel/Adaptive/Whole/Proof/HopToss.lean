import Graupel.Adaptive.Whole.Proof.HopWait
/-! # Coins that are due are fresh -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Caller E)

theorem side_free {Q Z : Type} {R : Q → Type} {V : Z → Type} (w : Q → ℕ) (z : Z) :
    (countJudge (Whole.sided w 0)).Still (· ≤ ·) 0 (call (Sum.inr z) : Prog _ (Two R V) _) (call (Sum.inr z)) := by
  simpa using still_count (φ := 0) (Whole.costs_call (R := Two R V) (w := Whole.sided w 0) (Sum.inr z) le_rfl)
theorem toss_asks {k : ℕ} (h : ∀ i, Law.Calls (fun _ => true) (B i) k) : Law.Calls Toss.Call.isAsk ((tossing F n N rel).run B ()) k := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have := vault_costs F n N rel (w := fun x : Toss.Call coins => x.isAsk.toNat) (ν := Table'.law) (s₀ := Waiting.start (.start : Book (Input E)) ())
    (ok := fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) ⟨0, 1, 1, 0, 0, 0, 0⟩ (fun k _ s s' n => s.Same s' ∧ k ≤ n)
    (fun _ _ _ z k n r => Judge.mono _ (side_free _ (Table'.top z) k n r.2) fun _ _ _ e => ⟨e.1, r.1, e.2⟩)
    (fun P κ => waiting_follows κ (Low := fun k a a' n => k ≤ n) (fun _ _ _ _ _ => le_trans) (fun _ _ z _ => side_free _ z)
      (pad := Pad.realHost (pads P) fun z => table (.pad z)) (pad' := Pad.realHost (pads P) fun z => table (.pad z))
      (fun x k p _ _ _ w r => Judge.mono (countJudge _) (Still.padReal le (fun z => side_free _ (Table'.pad z)) x p k w r)
        fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩)
      (toss := fun x _ => (·, ()) <$> call (Sum.inl x)) (toss' := fun x _ => (·, ()) <$> call (Sum.inl x))
      fun x k _ _ _ _ (w : ℕ) r => have r : k + x.isAsk.toNat ≤ w := by cases e : x.isAsk <;> simpa [e] using r
        ⟨(Nat.le_add_left ..).trans r, fun v => ⟨(v, ()), rfl, Nat.le_sub_of_add_le r⟩⟩)
    (fun k => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl⟩) (B := B) (K := 1 * k)
    fun i => Whole.costs_of_calls (h i) fun x => by unfold Rates.of; split_ifs <;> simp
  exact Law.calls_mono (this.calls fun _ => le_rfl) (by simp)
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def tossPart : Up.Part (realPads F n N rel) ((tossing F n N rel).comp (Toss.ideal coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
theorem toss_entry : (Toss.ideal coins).chance ((tossing F n N rel).run B) ≤ (realPads F n N rel).chance B := by
  have : ∀ z, Countable (((tossing F n N rel).comp (Toss.ideal coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (tossPart F n N rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  refine vault_le F n N rel _ bottom _ _ (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins) (fun _ _ _ z => ?_)
    (fun _ s s' t _ b p r => indB_le ?_) rfl rfl (fun P κ => ?_) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ B
  · exact still_pure (g (.inl (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show t = _ from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.1 = a'.1 ∧ w.1 = a'.2) (o := 0) (fun _ _ _ _ _ _ r => r) (fun _ _ z h => ?_) ?_ ?_
  · refine still_pure (g (.inl z)) (fun _ => lawWith_call ..) fun _ => (lawWith_call ..).trans ?_
    cases z <;> first | rfl | cases h
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (Still.padReal (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = c') (fun _ _ _ _ r => r) (fun z => still_pure (g (.inl (.pad z))) (fun _ => lawWith_call ..)
      fun _ => lawWith_call ..) x p k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  · rintro x k p c _ c' ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.mapL _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.toss (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) (fun κ u => ?_) x t k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    · exact still_pure (g (.inr (.inl z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
    · exact still_pure (g (.inr (.inr (κ, u)))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
theorem tosses (box : Toss.Bound) : Tosses := fun _ F n N rel B _ _ _ k h =>
  (box coins _ k (toss_asks F n N rel B h)).trans (add_le_add (toss_entry F n N rel B) (le_of_eq (by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 71 * 2 ^ 441 from pow_add 2 71 441]; generalize (2 : ℝ) ^ 441 = x; push_cast; ring)))
end Graupel.Falls.Wide
