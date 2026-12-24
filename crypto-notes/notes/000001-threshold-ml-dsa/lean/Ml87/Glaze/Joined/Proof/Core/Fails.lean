import Ml87.Glaze.Joined.Proof.Core.Close
import Ml87.Glaze.Joined.Proof.Core.BlockFail
import Ml87.Glaze.JointTest.Proof.FailsState
-- A copy of `Glaze.Joined.Proof.Core.Fails` at the constants of ML-DSA-87.
/-! # An honest signer rarely fails to prove its score at the pick -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Proof (state_le)
open JointTest.Units (routed_map)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {n : Figures} {N : Counts} {α : Type}
/-- On fresh values, some attempt fails at most `N.a` times as often as one attempt does. -/
theorem detached_le (meets : T.Meets good n) {κ k} (hk : good κ k) (o key ball) (mk : T.Marks) (E : T.Head → ℕ → T.Slot → Prop) {ε : ℝ≥0∞}
    (one : ∀ u : Prog T.Call (fun x => T.Full x.Reply) Unit, mean (lawWith (T.realUnit κ k ball mk) u none) (fun r => ind (∃ p z a, r.2 = some (p, z) ∧ E p a (z a))) ≤
      ε * mean (lawWith (T.realUnit κ k ball mk) u none) fun r => started r.2) {β : Type} (D : Prog T.Call (Shown (T.signer κ o N key)) β) :
    mean (lawWith (detached (T.signer κ o N key) (caps n N) ball k) D ({}, 0)) (fun r => ind (∃ b p z a, r.2.1.blocks b = some (p, z) ∧ E p a (z a))) ≤ N.a * ε := by
  have many := ends_size _ none _ started (fun s => ∃ p z a, s = some (p, z) ∧ E p a (z a)) one (router_sizes N κ k ball mk D)
  have e := congrArg (mean · fun r => ind (∃ b p z a, r.2.blocks b = some (p, z) ∧ E p a (z a))) (detached_eq N meets hk o key ball mk D)
  simp only [mean_map] at e
  rw [Ladder.lawWith_serve, mean_map] at many
  refine e.trans_le (le_trans ?_ many)
  have same := routed_map (ι := Fin N.a) (V := fun x : T.Call => Shows x.Reply) (T.router N k.pub) (fun _ => Prod.fst) (T.realUnit κ k ball mk)
  refine (congrArg (fun h => mean (lawWith h D _) _) same.symm).trans_le (mean_ind_mono _ ?_)
  rintro r - ⟨b, p, z, a, e, h⟩
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨i, p, z, a, hi, h⟩
/-- The mean over the matrix and the deal. -/
theorem reaches_le {deal : PMF (T.Known × Pair)} {E : T.Head → ℕ → T.Slot → Prop} {A : T.Player α} {b : ℝ} (hb : 0 ≤ b)
    (one : ∀ κ k, good κ k → law ((A (T.seen κ)).serve (hostAll (T.signer κ (T.seen κ) N (pure k)) ⟨N.a, 1024, 0⟩ k) ({}, []) >>=
      fun r => pure (∃ b p z a, r.2.1.blocks b = some (p, z) ∧ E p a (z a))) (fun _ => none) True ≤ .ofReal b) :
    T.reaches N deal E A ≤ JointTest.spoilt deal good + b := by
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_ind_le_one ..) hb ?_
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add_const]
  refine mean_mono deal fun d _ => ?_
  by_cases hk : good d.1 (a, d.2)
  · exact (congrArg (law · (fun _ => none) True) (Law.bind_assoc (Prog.serve _ (A _) _) ..)).trans_le ((one _ _ hk).trans le_add_self)
  · rw [ind_pos hk]; exact (PMF.coe_le_one ..).trans le_self_add
theorem failsAtPick : FailsAtPick := by
  intro T good n N deal α A q m ε meets small calls hε fails
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have pos : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  rw [add_assoc]
  refine reaches_le (by positivity) fun κ k h => ?_
  refine (state_le (F := T.signer κ (T.seen κ) N (pure k)) (C := caps n N) (fun s => ∃ b p z a, s.blocks b = some (p, z) ∧ T.FailedAtPick p a (z a)) k
    (fresh_caps N meets _ _ _) h (div_nonneg hk (by positivity)) (light N small _ _ _).step _ (calls _).1 (calls _).2 fun ball β D =>
      detached_le meets h _ _ ball (marks meets h) _ (real_pick meets h ball _ (fails κ k h)) D).trans ?_
  rw [ENNReal.ofReal_add pos (by positivity), add_comm, mul_assoc (N.a : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg N.a), ENNReal.ofReal_natCast]
  refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
  simp only [freshTerm, caps, mul_div_assoc]
  push_cast
  gcongr
  have : (0 : ℝ) ≤ N.L := Nat.cast_nonneg _
  linarith
end Glaze.Game.Joined.Test
