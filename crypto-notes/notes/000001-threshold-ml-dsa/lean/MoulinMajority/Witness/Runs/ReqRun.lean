import MoulinMajority.Proof.Simulation.FrontOuts
import MoulinMajority.Witness.Runs.KeyAlgDone
import MoulinMajority.Witness.Runs.ReqPlan
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem shows_gives {β γ : Type} {t : Task G} {o : Party G → PartyState G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅)
    (hA : Find.Agree t o) (i : Party G) (c₀ : γ) : ∀ (p : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ)
      (x : Party G → PartyState G → Message G) (L : List (Broadcast G)) (g : Party G → β × List OpenedRelation × ℕ → PreCommit G γ),
      Met (Find.totals t o) seen → Find.TrueFor t o (fun j => t.plan.openings t j p at' seen n (x j) >>= g j) L →
      (t.plan.openings t i p at' seen n (x i) >>= g i).after (L.map fun r => (r, r.list)) = .done c₀ →
      ∃ b seen' L' n', walk p at' seen L = some (b, seen', L') ∧ Met (Find.totals t o) seen' ∧
        (g i (b, seen', n')).after (L'.map fun r => (r, r.list)) = .done c₀ := by
  intro p
  induction p with
  | done b => exact fun at' seen n x L g hm _ h => ⟨b, seen, L, n, by simp only [walk], hm, h⟩
  | fail =>
    intro at' seen n x L g _ _ h
    rw [show (t.plan.openings t i (.fail : Program Affine β) at' seen n (x i) >>= g i) = .fail from rfl, PartySteps.after_fail] at h
    cases h
  | step c k ih =>
    intro at' seen n x L g hm hT h
    cases L with
    | nil => cases h
    | cons r L =>
      let m := assign c at'
      let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c m.1
      let y := (List.range l.length).map fun idx => (r.sum idx).1
      have hlen : l.length = c.length := by simp [l, m, Find.assign_length]
      have hsum := Find.trueFor_head' (r := r) (L := L)
        (s := fun j => ({ body := fun o' => { x j o' with
          sum := o'.padded t j n l.length fun idx => l[idx]?.elim 0 (onPoints (t.plan.eval t j o')) } } : Outgoing G (PartyState G)))
        (k := fun j r' _ => t.plan.openings t j (k (List.zipWith (fun r y => (y, r + y • (1 : Affine))) m.1
          ((List.range l.length).map fun idx => (r'.sum idx).1))) m.2
          (seen ++ l.zip ((List.range l.length).map fun idx => (r'.sum idx).1)) (n + 1) (fun _ => {}) >>= g j)
        (fun j => rfl) hT
      have hy : ∀ idx (h : idx < c.length), y[idx]'(by simp [y, hlen]; exact h) =
          onPoints (read (Find.totals t o)) (l[idx]'(by omega)) := by
        intro idx h
        simp only [y, List.getElem_map, List.getElem_range]
        rw [hsum]
        exact Find.sum_padded t o hG ht hn hA n l idx (by omega)
      obtain ⟨-, -, hmet⟩ := Find.claims_met (Find.totals t o) c m.1 y (Find.assign_length c at') (by simp [y, hlen])
        (fun idx h hm => Find.assign_none c at' idx h hm) (fun idx h => by rw [hy idx h]; simp [l, List.getElem_zipWith])
      obtain ⟨b, seen', L', n', hw, hm', hend⟩ := ih _ m.2 (seen ++ l.zip y) (n + 1) (fun _ _ => {}) L g
        (fun e he => (List.mem_append.1 he).elim (hm e) (hmet e)) (Find.trueFor_tail' (fun j => rfl) hT) h
      refine ⟨b, seen', L', n', ?_, hm', hend⟩
      have ey : y = (List.range c.length).map fun idx => (r.sum idx).1 := by simp only [y, hlen]
      have hw' : walk (k (results c at' y)) m.2 (seen ++ l.zip y) L = some (b, seen', L') := hw
      rw [ey] at hw'
      exact hw'

theorem member_engine {t : Task G} (hn : t.receivers = ∅) (j : Party G) (a b : Got G) (γ : List (Got G))
    (hk : t.slots = 0 := by first | rfl | assumption) : (t.plan.party t j).after (a :: b :: γ) = (t.plan.engine t j).after γ := by
  unfold Plan.party
  show PartySteps.after (if t.slots ≠ 0 then _ else _) (b :: γ) = _
  rw [if_neg (not_not.2 hk)]
  show PartySteps.after (if t.receivers = ∅ then _ else _) γ = _
  rw [if_pos hn]

theorem pass_walk : PassWalk := by
  intro G t o l i κ hG ht hn hk hA hR hd
  unfold after at hd
  match l, hR, hd with
  | [], _, hd => cases hd
  | [_], _, hd => rw [member_plain hk] at hd; cases hd
  | [r0, r1], _, hd =>
    rw [List.map_cons, List.map_cons, member_engine hn] at hd
    cases hd
  | r0 :: r1 :: r2 :: l3, hR, hd =>
    rw [List.map_cons, List.map_cons, member_engine hn, List.map_cons] at hd
    have hT0 : Find.TrueFor t o (fun j => plainSteps t.plan t j) (r1 :: r2 :: l3) := fun m r hm => by
      have h := (hR (m + 1) r (by omega) (by simpa using hm)).1
      simp only [Find.sentAt, member_plain hk] at h
      exact h
    have hT1 := Find.trueFor_tail' (fun j => rfl) hT0
    have hT2 : Find.TrueFor t o (fun j => t.plan.engine t j) (r2 :: l3) :=
      Find.trueFor_congr (fun j => by simp only [PartySteps.bind]; exact if_pos hn) hT1
    have hsq := Find.trueFor_head' (fun j => rfl) hT2
    have e2 (n : ℕ) (hn' : n < t.plan.signs) : (r2.sum n).1 = Find.totals t o false n ^ 2 := by
      rw [hsq]; exact Find.sum_squares hG ht hn hA n hn'
    have hT3 := Find.trueFor_tail' (fun j => rfl) hT2
    unfold Plan.engine at hd
    by_cases hC : (∀ n < t.plan.signs, (r2.sum n).1 ≠ 0 ∧ IsSquare (r2.sum n).1) ∧
        #r2.audited = t.attempts ∧ r2.audited ⊆ range (2 * t.attempts)
    · have hd' : PartySteps.after (require _ >>= _) (l3.map fun r => (r, r.list)) = .done κ := hd
      rw [Find.require_bind hC] at hd'
      have hm0 : Met (Find.totals t o) (squares t.plan r2) := by
        intro e he
        obtain ⟨n, hn', rfl⟩ := List.mem_map.1 he
        rw [List.mem_range] at hn'
        simp only [onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [e2 n hn', sq]; exact (add_zero _).trans rfl
      obtain ⟨out, seen, L', n', hw, hm, hend⟩ := shows_gives hG ht hn hA i κ _ _ _ _ _ l3 _ hm0
        (Find.trueFor_congr (fun j => by dsimp only; exact Find.require_bind hC _) hT3) hd'
      refine ⟨r2, out, seen, L', rfl, ?_, fun n hn' => ⟨e2 n hn', fun h0 => (hC.1 n hn').1 ?_⟩, hw, hm⟩
      · exact AllDone.bind' (P := fun κ => κ = t.plan.ended t out r2) _
          (fun _ => AllDone.bind' _ fun _ => AllDone.pure' rfl) _ _ hend
      · rw [e2 n hn', h0]; simp
    · have hd' : PartySteps.after (require _ >>= _) (l3.map fun r => (r, r.list)) = .done κ := hd
      unfold require at hd'
      rw [if_neg hC, PartySteps.bind_eq, PartySteps.bind, PartySteps.after_fail] at hd'
      cases hd'

theorem pass_sem (planned : Planned) (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) {o : Party G → PartyState G}
    (hA : Find.Agree t o) {l : List (Broadcast G)} (hR : Find.Replies t o l) {i : Party G} {κ : PrepResult G}
    (hd : after t i l = .done κ) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ r₂ out, l[2]? = some r₂ ∧ κ = t.plan.ended t out r₂ ∧
      (∀ n < t.plan.signs, (r₂.sum n).1 = Find.totals t o false n ^ 2 ∧ Find.totals t o false n ≠ 0) ∧
      (∀ x k, Below (if · then t.plan.kept else 0) (out.shared x k)) ∧
      (∀ Q, (t.plan.program (signsOf r₂.sum) (candidateOf t r₂)).Gives Q → Q out) ∧
      ∀ last, (t.plan.program (signsOf r₂.sum) (candidateOf t r₂)).Sem (Find.totals t o) last → ∃ ys P, P ∧ last ys P out := by
  obtain ⟨r₂, out, seen, γ, h2, hκ, hsq, hw, hm⟩ := pass_walk G t o l i κ hG ht hn hk hA hR hd
  exact ⟨r₂, out, h2, hκ, hsq, (walk_last _ _ _ _ _ _ _ _ hw ((planned G hG t ht hk).within _ r₂)).1,
    fun Q hQ => walk_gives _ _ _ _ _ hw hQ, fun last hs => walk_sem hw hm hs⟩
end MoulinMajority.Witness
