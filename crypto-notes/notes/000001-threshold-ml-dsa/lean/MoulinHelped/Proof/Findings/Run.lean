import MoulinHelped.Proof.Findings.Good
import MoulinHelped.Proof.Findings.RunWalk
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
variable {G : Setup}

theorem require_bind {γ : Type} {P : Prop} (hP : P) (f : Unit → PreCommit G γ) : require P >>= f = f () := by
  unfold require; rw [if_pos hP]; rfl

theorem walk_member (planned : Planned) {t : Task G} {o : Party G → PartyState G} {l : List (Broadcast G)} (hG : G.Ok) (ht : t.Ok) (hK : 0 < t.attempts)
    (hk : t.slots = 0) (hA : Agree t o) (hR : Replies t o l) {i : Party G} (hi : i ∈ t.parties) (hb : ¬ Bad t (totals t o)) :
    Walks (fun _ _ => True) (t.plan.party t i) l := by
  obtain ⟨S, key, K, w, T, rfl⟩ : ∃ S key K w T, t = .batch S key ⟨K, 0, w, T⟩ := by
    cases t with
    | batch S key K => obtain ⟨K, k, w, T⟩ := K; obtain rfl : k = 0 := hk; exact ⟨S, key, K, w, T, rfl⟩
    | keygen => simp [Task.attempts] at hK
    | reshare => simp [Task.attempts] at hK
  match l with
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | r0 :: r1 :: r2 :: l3 =>
    unfold Plan.party
    rw [walks_of_ends (ends_flight _ r0 _), List.drop_one, List.tail_cons, if_neg (not_not.2 hk), walks_of_ends (ends_flight _ r1 _), List.drop_one,
      List.tail_cons, if_pos (show (Task.batch S key ⟨K, 0, w, T⟩).receivers = ∅ from rfl)]
    unfold Plan.engine
    rw [walks_of_ends (ends_flight _ r2 _), List.drop_one, List.tail_cons]
    have hn : (Task.batch S key ⟨K, 0, w, T⟩).receivers = ∅ := rfl
    have hT0 : TrueFor (Task.batch S key ⟨K, 0, w, T⟩) o
        (fun j => ((Task.batch S key ⟨K, 0, w, T⟩).plan.party (Task.batch S key ⟨K, 0, w, T⟩) j).after [(r0, r0.list)]) (r1 :: r2 :: l3) :=
      fun m r hm => (hR (m + 1) r (by omega) (by simpa using hm)).1
    have hT1 := trueFor_tail' (fun j => rfl) hT0
    have hT2 : TrueFor (Task.batch S key ⟨K, 0, w, T⟩) o (fun j => (Task.batch S key ⟨K, 0, w, T⟩).plan.engine (Task.batch S key ⟨K, 0, w, T⟩) j) (r2 :: l3) :=
      trueFor_congr (fun j => by simp only [PartySteps.bind]; exact if_pos hn) hT1
    have hsq := trueFor_head' (fun j => rfl) hT2
    have e2 (n : ℕ) (hn' : n < (Task.batch S key ⟨K, 0, w, T⟩).plan.signs) : (r2.sum n).1 = totals (Task.batch S key ⟨K, 0, w, T⟩) o false n ^ 2 := by
      rw [hsq]; exact sum_squares hG ht hn hA n hn'
    have hz (n : ℕ) (hn' : n < (Task.batch S key ⟨K, 0, w, T⟩).plan.signs) : totals (Task.batch S key ⟨K, 0, w, T⟩) o false n ≠ 0 :=
      fun h0 => hb (Or.inl ⟨n, hn', h0⟩)
    have hC : (∀ n < (Task.batch S key ⟨K, 0, w, T⟩).plan.signs, (r2.sum n).1 ≠ 0 ∧ IsSquare (r2.sum n).1) ∧
        #r2.audited = (Task.batch S key ⟨K, 0, w, T⟩).attempts ∧ r2.audited ⊆ range (2 * (Task.batch S key ⟨K, 0, w, T⟩).attempts) :=
      ⟨fun n hn' => ⟨by rw [e2 n hn']; exact pow_ne_zero 2 (hz n hn'), ⟨_, by rw [e2 n hn', sq]⟩⟩, (hR 2 r2 (by omega) rfl).2 rfl⟩
    have hT3 := trueFor_tail' (fun j => rfl) hT2
    dsimp only
    rw [walks_bind]
    refine walks_require hC ?_
    refine shows_walk _ _ hG ht hn hA _ i _ _ _ _ _ _ _
      (good G (Task.batch S key ⟨K, 0, w, T⟩) ht hK (totals (Task.batch S key ⟨K, 0, w, T⟩) o) r2.sum r2 fun n hn' => ⟨e2 n hn', hz n hn'⟩)
      ?_ (trueFor_congr (fun j => by dsimp only; exact require_bind hC _) hT3) ?_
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

theorem trueRun_of (planned : Planned) : TrueRun := by
  intro G t o l hG ht hK hk hA hR i hi hfail
  by_contra hb
  exact after_ne_fail _ _ (walk_member planned hG ht hK hk hA hR hi hb) hfail

end MoulinHelped.Find
