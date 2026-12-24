import Proof.Shrincs.Fips205
/-! The few-time key on lists of hash values. -/
open Classical
namespace Upgrade.Shrincs.Reference
open ManyKeys Scheme
variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (v : Pos → Word)

theorem getD_flatMap {α} (f : ℕ → List α) (c) (h : ∀ a, (f a).length = c) (x) {z} (hz : z < c) :
    ∀ m j, j < m → ((List.range m).flatMap f).getD (c * j + z) x = (f j).getD z x
  | m + 1, j, hj => by
    have l : ((List.range m).flatMap f).length = c * m := by simp [List.length_flatMap, h, mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with k | rfl
    · rw [List.getD_append _ _ _ _ (by rw [l]; nlinarith), getD_flatMap f c h x hz m j k]
    · rw [List.getD_append_right _ _ _ _ (by omega), l]; simp

theorem nodup_opens (d) : ((scheme n tries).opens d).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_cons.2 ⟨by simp, List.nodup_range.map_on fun a ha b hb e => ?_⟩,
    List.nodup_range.pairwise_of_forall_ne fun j hj j' hj' ne p a b => ne ?_⟩
  · simp [Fin.ext_iff] at e ha hb; omega
  · have := forsIndex_lt d j (by simpa using hj); have := forsIndex_lt d j' (by simpa using hj')
    rw [← forsIndex_div d j, ← forsIndex_div d j']
    simp only [List.mem_cons, List.mem_map, List.mem_range] at a b
    rcases a with rfl | ⟨z, hz, rfl⟩ <;> rcases b with b | ⟨z', hz', b⟩ <;> simp [Fin.ext_iff, xor_one] at b
    · omega
    · obtain rfl : z = z' := by omega
      have := Nat.div_le_self (forsIndex d j) (2 ^ z); have := Nat.div_le_self (forsIndex d j') (2 ^ z)
      have e : forsIndex d j / 2 ^ z = forsIndex d j' / 2 ^ z := by omega
      have k (x : ℕ) : x / 2 ^ 13 = x / 2 ^ z / 2 ^ (13 - z) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hz.le]
      rw [k, k, e]

theorem length_opens (d) : ((scheme n tries).opens d).length = 140 := by simp [List.length_flatMap]

theorem eval_few (d) : evalP H v ((scheme n tries).few d) = forsPubkeyFromSig H
    ((((scheme n tries).opens d).map v).getD · 0) d (fin _ (digestTree d)) (fin _ (digestPair d)) := by
  refine congrArg (fun x => H (.hash _ x)) (funext fun j : Fin 10 => (eval_forsPlan H v _ _ _ _).trans ?_)
  have k := fun z hz => getD_flatMap (fun j => List.map v (Pos.forsSk (fin _ (digestTree d)) (fin _ (digestPair d))
    (fin _ (forsIndex d j)) :: (List.range 13).map fun z => .forsNode (fin _ (digestTree d)) (fin _ (digestPair d)) (fin _ z)
      (fin _ (forsIndex d j / 2 ^ z ^^^ 1)))) 14 (by simp) 0 (z := z) hz 10 j j.2
  rw [← List.map_flatMap] at k
  refine (merkle_congr _ _ _ _ _ fun z hz => ?_).trans (congrArg (fun x => merkleRoot _ _ _ _ (H (.hash _ fun _ => x)) _)
    (k 0 (by omega)).symm)
  refine Eq.trans ?_ ((k (1 + z) (by omega)).symm.trans (congrArg (List.getD _ · 0) (add_assoc _ _ _).symm))
  simp [add_comm 1, hz]

/-- The stateless verifier of the family, on parts. -/
theorem stateless_iff (pk m r o ls) : verifyP H pk m (.stateless r o ls) = true ↔
    o.length = 140 ∧ ls.length = 5 ∧ (∀ L ∈ ls, L.1 = none ∧ L.2.length = 44) ∧
      slhDsaVerify H m (bytes (r :: o ++ ls.flatMap (·.2))) pk = true := by
  have := fun d => rootP_iff H (f := fun s => forsPubkeyFromSig H s d (fin _ (digestTree d)) (fin _ (digestPair d)))
    (nodup_opens d) (eval_few H · d) o
  simp only [length_opens (n := n) (tries := tries)] at this
  rw [slhDsaVerify_eq]
  unfold verifyWords
  rw [show word (bytes (r :: o ++ _)) 0 = r from word_zero _ _]
  simp only [verifyP, ite_true, decide_eq_true_eq, Option.bind_eq_some_iff, this, layers_iff, and_assoc,
    exists_and_left, exists_eq_left', word_bytes, Bool.decide_and, Bool.and_eq_true]
  refine and_congr_right fun a => and_congr_right fun b => and_congr_right fun c => ?_
  have : (ls.flatMap (·.2)).length = 220 := by
    rw [List.length_flatMap, List.map_congr_left fun L h => (c L h).2]; simp [b]
  rw [fors_congr H (s := fun j => (r :: o ++ _).getD (1 + j) 0) (s' := (o.getD · 0)) fun j hj => by
    simp [add_comm 1, List.getElem?_append_left (a ▸ hj)]]
  have e (j : ℕ) : (r :: o ++ ls.flatMap (·.2)).getD (141 + j) 0 = (ls.flatMap (·.2)).getD j 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp [a])]; simp [a]
  simp only [e]
  simp [a, this]
  rfl

end Upgrade.Shrincs.Reference
