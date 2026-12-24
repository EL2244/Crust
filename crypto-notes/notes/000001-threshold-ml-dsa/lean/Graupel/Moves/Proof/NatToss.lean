import Graupel.Adaptive.Whole.Proof.BoxToss
import Graupel.Adaptive.Whole.Proof.HopToss
import Graupel.Moves.Proof.NatVault
import Graupel.Moves.Proof.PadWait
/-! # Across resharing: coins that are due are fresh -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (side_free)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
variable {E : Evaluator} (L : Line) (S : Source) (F : Primitives E) (rel : Bool) (B : Asker L S E)

theorem toss_asks {k : ℕ} (h : ∀ i, Law.Calls (fun _ => true) (B i) k) : Law.Calls Toss.Call.isAsk ((tossing L S F rel).run B ()) k := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  let w (x : Toss.Call coins) : ℕ := x.isAsk.toNat
  have free (s s' : Waiting L ((L.Place → Book (Input E L)) × Given L) Unit) (z) :
      (countJudge (Whole.sided w 0)).Still (fun k n => s.Same s' ∧ k ≤ n) 0 (table (R := fun _ : Toss.Call coins => Digest) (L := L) z) (table z) :=
    fun k n r => Judge.mono _ (side_free _ z k n r.2) fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  refine Law.calls_mono (Whole.Costs.calls (w := w) (n := 11 * 0 + 1 * k) (vault_costs S F rel ⟨0, 1, 1, 0, 0, 0, 0⟩
    (fun k _ s s' n => s.Same s' ∧ k ≤ n) (fun _ s s' z => free s s' (.top z)) (fun _ s s' z => free s s' (.deal z))
    (fun κ => waiting_follows κ (j := countJudge (Whole.sided w 0)) (Low := fun k _ _ n => k ≤ n) (fun _ _ _ _ _ => le_trans)
      (fun _ _ z _ => side_free _ z) (fun x k p _ _ _ n r => ?_) fun x k _ _ _ _ (n : ℕ) r => ?_)
    (fun k => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl⟩) fun i => Whole.costs_of_calls (h i) ?_) fun _ => le_rfl) (by simp)
  · exact count_any (still_padReal le (fun c z => side_free _ (Table'.pad c z)) x p) r fun a _ l => ⟨a, rfl, l⟩
  · have r : k + x.isAsk.toNat ≤ n := by cases e : x.isAsk <;> simpa [e] using r
    exact ⟨(Nat.le_add_left ..).trans r, fun v => ⟨(v, ()), rfl, Nat.le_sub_of_add_le r⟩⟩
  · rintro (((x | _) | _) | _)
    · show Rates.of _ x ≤ _
      unfold Rates.of; split_ifs <;> simp
    all_goals exact Nat.zero_le _
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def tossPart : Up.Part (realPads L S F rel) ((tossing L S F rel).comp (Toss.ideal coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad .. | .place _ | .deal _ => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
theorem toss_entry : (Toss.ideal coins).chance ((tossing L S F rel).run B) ≤ (realPads L S F rel).chance B := by
  have : ∀ z, Countable (((tossing L S F rel).comp (Toss.ideal coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (tossPart L S F rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  refine vault_le S F rel _ bottom _ _ rfl rfl (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins)
    (fun _ _ _ z => ?_) (fun _ _ _ z => ?_) (fun _ s s' t _ b p r => indB_le ?_) (fun κ => ?_) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ B
  · exact still_pure (g (.inl (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · exact still_pure (g (.inl (.deal z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show t = _ from r.2.2]; tauto
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.1 = a'.1 ∧ w.1 = a'.2) (o := 0) (fun _ _ _ _ _ _ r => r)
    (fun _ _ z h => ?_) ?_ ?_
  · refine still_pure (g (.inl z)) (fun _ => lawWith_call ..) fun _ => (lawWith_call ..).trans ?_
    cases z <;> first | rfl | cases h
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (still_padReal (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = c') (fun _ _ _ _ r => r)
      (fun a z => still_pure (g (.inl (.pad a z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..) x p k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  · rintro x k p c _ c' ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.mapL _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.toss (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) (fun κ u => ?_) x t k _ trivial) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩))
      fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    · exact still_pure (g (.inr (.inl z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
    · exact still_pure (g (.inr (.inr (κ, u)))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
theorem tosses : Tosses := fun L S _ F rel B _ k h =>
  (Toss.bound coins _ k (toss_asks L S F rel B h)).trans (add_le_add (toss_entry L S F rel B) (le_of_eq (by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 71 * 2 ^ 441 from pow_add 2 71 441]; generalize (2 : ℝ) ^ 441 = x; push_cast; ring)))
end Graupel.Reshare.Moves.Wide
