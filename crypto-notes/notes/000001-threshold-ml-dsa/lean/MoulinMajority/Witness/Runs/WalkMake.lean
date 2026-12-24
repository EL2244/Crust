import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.Findings.Run
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset MoulinMajority.Find
variable {G : Setup}

def plainSteps (P : Plan) (t : Task G) (i : Party G) : PreCommit G (PrepResult G) := do
  let _ ← exchange { body := fun o => { deal := fun b => P.entry t i o b } }
  if t.receivers = ∅ then P.engine t i else do
    let _ ← exchange { echo := t.parties ∪ t.receivers, step := .commit }
    pure ⟨fun _ => none, fun i o => fun
      | .checkCoin => cut (16, 32) (P.points t i o false) | .blind => skip (16, 32) (P.points t i o false) | .keyMask => P.points t i o true
      | .part => if i ∈ t.parties then P.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩

theorem member_plain {t : Task G} (hk : t.slots = 0) (P : Plan) (i : Party G) :
    P.party t i = (exchange {} >>= fun _ => plainSteps P t i) := by
  unfold Plan.party plainSteps
  simp only [if_neg (not_not.2 hk)]
  rfl

theorem walk_new (planned : Planned) {t : Task G} {o : Party G → PartyState G} {l : List (Broadcast G)} (hG : G.Ok)
    (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) (hR : Replies t o l) {i : Party G} (hi : i ∈ t.parties) (hb : ¬ Bad t (totals t o))
    (hgood : ∀ r : Broadcast G, (∀ n < t.plan.signs, (r.sum n).1 = totals t o false n ^ 2 ∧ totals t o false n ≠ 0) →
      Find.Sure (totals t o) (t.plan.program (fun n => (Moulin.Proof.sqrtLow (r.sum n).1)⁻¹ • cell false n) (candidateOf t r)))
    (hk : t.slots = 0 := by first | rfl | assumption) : Walks (fun _ _ => True) (t.plan.party t i) l := by
  match l with
  | [] => exact True.intro
  | [r0] =>
    rw [member_plain hk, walks_of_ends (ends_flight _ r0 _), List.drop_one, List.tail_cons]
    exact True.intro
  | [r0, r1] =>
    rw [member_plain hk, walks_of_ends (ends_flight _ r0 _), List.drop_one, List.tail_cons]
    unfold plainSteps
    rw [walks_of_ends (ends_flight _ r1 _), List.drop_one, List.tail_cons, if_pos hn]
    unfold Plan.engine
    exact True.intro
  | r0 :: r1 :: r2 :: l3 =>
    rw [member_plain hk, walks_of_ends (ends_flight _ r0 _), List.drop_one, List.tail_cons]
    unfold plainSteps
    rw [walks_of_ends (ends_flight _ r1 _), List.drop_one, List.tail_cons, if_pos hn]
    unfold Plan.engine
    rw [walks_of_ends (ends_flight _ r2 _), List.drop_one, List.tail_cons]
    have hT0 : TrueFor t o (fun j => plainSteps t.plan t j) (r1 :: r2 :: l3) := fun m r hm => by
      have h := (hR (m + 1) r (by omega) (by simpa using hm)).1
      simp only [Find.sentAt, member_plain hk] at h
      exact h
    have hT1 := trueFor_tail' (fun j => rfl) hT0
    have hT2 : TrueFor t o (fun j => t.plan.engine t j) (r2 :: l3) :=
      trueFor_congr (fun j => by simp only [PartySteps.bind]; exact if_pos hn) hT1
    have hsq := trueFor_head' (fun j => rfl) hT2
    have e2 (n : ℕ) (hn' : n < t.plan.signs) : (r2.sum n).1 = totals t o false n ^ 2 := by
      rw [hsq]; exact sum_squares hG ht hn hA n hn'
    have hz (n : ℕ) (hn' : n < t.plan.signs) : totals t o false n ≠ 0 :=
      fun h0 => hb (Or.inl ⟨n, hn', h0⟩)
    have hC : (∀ n < t.plan.signs, (r2.sum n).1 ≠ 0 ∧ IsSquare (r2.sum n).1) ∧
        #r2.audited = t.attempts ∧ r2.audited ⊆ range (2 * t.attempts) :=
      ⟨fun n hn' => ⟨by rw [e2 n hn']; exact pow_ne_zero 2 (hz n hn'), ⟨_, by rw [e2 n hn', sq]⟩⟩, (hR 2 r2 (by omega) rfl).2 rfl⟩
    have hT3 := trueFor_tail' (fun j => rfl) hT2
    dsimp only
    rw [walks_bind]
    refine walks_require hC ?_
    refine shows_walk _ _ hG ht hn hA _ i _ _ _ _ _ _ _
      ?hS
      ?_ (trueFor_congr (fun j => by dsimp only; exact require_bind hC _) hT3) ?_
    case hS =>
      have hsq' : ∀ n < t.plan.signs, ((r2, r2.list).1.sum n).1 = totals t o false n ^ 2 ∧
          totals t o false n ≠ 0 := fun n hn' => ⟨e2 n hn', hz n hn'⟩
      have h1 := hgood (r2, r2.list).1 hsq'
      exact h1
    · intro e he
      obtain ⟨n, hn', rfl⟩ := List.mem_map.1 he
      rw [List.mem_range] at hn'
      simp only [onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [e2 n hn', sq]; exact (add_zero _).trans rfl
    · intro k b seen' hE hM' hT'
      have hw := shows_within planned hG ht hk r2 i _ l3 k b seen' (4 + k) (hE i)
      dsimp only
      refine check_walks planned hG ht hn hk hA hb _ i hi seen' (4 + k) hM' hw.1 hw.2 (l3.drop k) _ hT' fun L' => ?_
      cases L' <;> trivial
end MoulinMajority.Witness
