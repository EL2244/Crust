import MoulinMajority.Sealed.Adaptive.OnBytes.Wire
import MoulinMajority.Proof.BytePack
import MoulinMajority.Counters.AdaptiveFold
/-! # Sealed bodies are shorter than a stream, in the model for adaptive corruption

The statement of `Bodies.lean`, for the copy of the formats under the games with adaptive corruption. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Common MoulinMajority.Check MoulinMajority.Adaptive.OnBytes
open MoulinMajority.Sessions (Mac)
variable {G : Setup}

/-- A committee has at most 128 members. -/
theorem members_le (hG : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 :=
  (card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn).trans (by simp)
/-- A bound on the bytes of a party's part of a field that is no deal, where o bytes go to the coordinator alone. -/
def most (t : Task G) (o : ℕ) : Field G → ℕ
  | .deal _ => 2 ^ 25
  | .packed n => if n = 2 then 2 ^ 25 else 6 * Packed.openedIn t n
  | .sum _ x | .toCoordinator _ x | .list x => x.size
  | .octets _ => o
  | .batched _ x => MoulinMajority.Form.size [x] + 32 * #t.parties
  | .echo _ _ s f more => f.size + more.size + 32 * s.length
  | _ => 0
theorem tags_le (L : List (Party G)) (i : Party G) (tags : Party G → Mac) : ((L.erase i).flatMap fun j => List.ofFn (tags j)).length ≤ 32 * L.length := by
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 32 fun x m => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; simp
  · rw [List.length_map, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ List.length_erase_le
theorem body_le (l : Link G) (b : Message G) (o : Bytes) (tags : Party G → Mac) (h : (l.fields.map (most l.task o.length)).sum < 2 ^ 25) :
    (body l b o tags).length ≤ (l.fields.map (most l.task o.length)).sum := by
  rw [body, List.length_flatMap]
  refine le_trans (List.sum_le_sum fun g m => ?_) ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _)
  have small := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := most l.task o.length) (List.mem_filter.1 m).1)).trans_lt h
  cases g
  case deal => exact absurd small (lt_irrefl _)
  case packed n =>
    by_cases e : n = 2
    · simp [most, e] at small
    · simp only [packing, most, e, ne_eq, not_false_eq_true, if_true, if_false, List.flatMap_cons, List.flatMap_nil, List.append_nil, Byte.pack_length _ _]
      simp [MoulinMajority.Form.size, width]; omega
  case octets => rfl
  case batched =>
    rw [List.length_append, Byte.pack_length]
    exact Nat.add_le_add_left ((tags_le _ _ _).trans (by simp [Task.partyList])) _
  case echo =>
    rw [List.length_append, Byte.pack_length]
    refine Nat.add_le_add ?_ (tags_le _ _ _)
    simp only [Adaptive.OnBytes.Field.entry]
    split_ifs <;> simp [MoulinMajority.Form.size]
  all_goals exact (Byte.pack_length ..).le
theorem folds_le (P : Plan) (h : P.products ≤ 2 ^ 32) : P.k1 + P.k2 ≤ 2 ^ 17 := (P.k1_best h 16).trans (by simp only [ceilDiv]; omega)
/-- From round 3 on, the fields of a task with at most 128 parties on each side and 32 attempts take under 2^24 bytes. -/
theorem rounds_le (t : Task G) (hS : #t.parties ≤ 128) (hN : #t.receivers ≤ 128) (hK : t.attempts ≤ 32) {o : ℕ} (ho : o ≤ 2048) :
    ∀ F ∈ t.rounds.drop 2, (F.map (most t o)).sum ≤ 2 ^ 24 := by
  have g (n : ℕ) : t.groups n ≤ n := ceilDiv_le_self _ _
  have g1 := g 1536
  have g2 := g 2816
  have a : Packed.polysPerUnit t ≤ 256 := ceilDiv_le_self _ _
  have b : Packed.attemptGroups t ≤ 32 := (ceilDiv_le_self _ _).trans hK
  have c : Packed.polysPerVector t ≤ 11 * 256 * 32 := Nat.mul_le_mul (by omega) hK
  have d : t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split <;> omega
  have k := folds_le (Packed.plan t) (max_le (by omega) (by omega))
  have s : t.partyList.length ≤ 128 := by simpa [Task.partyList] using hS
  have r : t.receiverList.length ≤ 128 := by simpa [Task.receiverList] using hN
  have w : (Packed.holders t true).length ≤ 128 := by
    simp only [Packed.holders, if_true, length_sort]
    unfold Task.signers
    split
    · exact (List.toFinset_card_le _).trans ((List.length_take_le' ..).trans s)
    · exact hS
  have k' := folds_le t.plan (by
    rcases t with _ | ⟨S, key, K, k, w⟩ | _
    · show 44305 ≤ _; norm_num
    · show 72329 * K ≤ _; have : K ≤ 32 := hK; omega
    · show 44305 ≤ _; norm_num)
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  all_goals
    simp only [Task.attempts] at hK
    simp -implicitDefEqProofs only [Task.rounds, Adaptive.OnBytes.checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, most, MoulinMajority.Form.size, width, List.sum_cons, List.sum_nil,
      Packed.openedIn, Packed.ahead, Packed.zeroed, Packed.roots, List.length_append]
    simp
    omega
/-- **Sealed bodies.** For each task that passes its tests, from round 3 on, where bodies are sealed, the length of a body is under the cap
of 2^25 - 48 bytes. -/
theorem Setting.size_uncut {V : Type} (N : Setting G V) (hG : G.Fit) (t : Task G) (h : t.Ok) (i : Party G) (past : List (Broadcast G)) (hp : past ≠ []) :
    N.wire.size t i past = (body (linkAt t (past.length + 1) i) {} (List.replicate (64 * t.audits) 0) 0).length := by
  have pos := List.length_pos_iff.2 hp
  have hK : t.attempts ≤ 32 := by
    rcases t with _ | ⟨S, key, K, k, w⟩ | _
    exacts [Nat.zero_le _, h.2.2.2.2.1, Nat.zero_le _]
  have hS : #t.parties ≤ 128 := (card_le_card h.1).trans (members_le hG _)
  have hN : #t.receivers ≤ 128 := by
    rcases t with _ | _ | _
    exacts [Nat.zero_le _, Nat.zero_le _, members_le hG _]
  have ho : (List.replicate (64 * t.audits) (0 : Fin 256)).length ≤ 2048 := by
    rw [List.length_replicate]; unfold Task.audits; split <;> omega
  have at' (t : Task G) (hS : #t.parties ≤ 128) (hN : #t.receivers ≤ 128) (hK : t.attempts ≤ 32) (n : ℕ) (hn : 2 ≤ n) {o : ℕ} (ho : o ≤ 2048) :
      ((t.rounds.getD n []).map (most t o)).sum ≤ 2 ^ 24 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : t.rounds[n]? with
    | none => simp
    | some F => exact rounds_le t hS hN hK ho F (List.mem_of_getElem? (i := n - 2) (by rw [List.getElem?_drop, ← e]; congr 1; omega))
  have all : ((linkAt t (past.length + 1) i).fields.map (most (linkAt t (past.length + 1) i).task
      (List.replicate (64 * t.audits) (0 : Fin 256)).length)).sum ≤ 2 ^ 24 := by
    simp only [linkAt, Adaptive.OnBytes.Link.fields, if_true]
    split_ifs with late
    · refine at' _ ?_ ?_ ?_ _ (by omega) ho
      all_goals rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
      all_goals first | assumption | exact (List.toFinset_card_le _).trans ((List.length_take_le' ..).trans (by simpa [Task.parties] using hS))
    · exact at' _ hS hN hK _ (by omega) ho
  exact min_eq_left ((body_le _ _ _ _ (by omega)).trans (by omega))
end MoulinMajority.Adaptive.Sealed.OnBytes
