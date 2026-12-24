import Aggregate.Unregistered.Statement.Key.Order

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Order

open Aggregate.Circuit.Unregistered Aggregate.Circuit.Rounds

theorem sortKey_inj {a b : List W} (ha : a.length = 252) (hb : b.length = 252) (h : sortKey a = sortKey b) : a = b := by
  have h1 : a.drop 244 ++ a.take 244 = b.drop 244 ++ b.take 244 :=
    List.map_injective_iff.2 (fun _ _ e => BitVec.eq_of_toNat_eq e) h
  obtain ⟨h2, h3⟩ := List.append_inj h1 (by simp [ha, hb])
  rw [← List.take_append_drop 244 a, ← List.take_append_drop 244 b, h2, h3]

theorem sorted_unique (R R' S S' : List (List W)) (hp : R.Perm R') (hS : SortedFrom R S) (hS' : SortedFrom R' S')
    (hl : ∀ r ∈ R, r.length = 252) : S = S' := by
  have hperm : S.Perm S' := hS.1.trans (hp.trans hS'.1.symm)
  refine List.Perm.eq_of_pairwise (fun a b ha hb h1 h2 => ?_) hS.2 hS'.2 hperm
  exact sortKey_inj (hl a (hS.1.mem_iff.1 ha)) (hl b (hS.1.mem_iff.1 (hperm.mem_iff.2 hb))) (le_antisymm h1 h2)

theorem mem_places {len : ℕ} {bm : ℕ → Bool} {i : ℕ} : i ∈ placesOf len bm ↔ i < len ∧ bm i = true := by
  simp [placesOf]

theorem listOf_length (S : List (List W)) (bm : ℕ → Bool) : (listOf S bm).length = (placesOf S.length bm).length := by
  simp [listOf]

theorem indexed : Indexed := by
  refine ⟨sorted_unique, fun n k R S bm hS hC => ⟨fun r hr => ?_, fun c _ r hr => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hS.1.mem_iff.2 hr)
    have hall : ∀ a ∈ List.range S.length, ((List.range k).any fun c => bm c a) = true :=
      List.length_filter_eq_length_iff.1 (by rw [List.length_range]; exact hC.2)
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.1 (hall i (List.mem_range.2 hi))
    have hck := List.mem_range.1 hc
    have hm : S[i] ∈ listOf S (bm c) :=
      List.mem_map.2 ⟨i, mem_places.2 ⟨hi, hb⟩, List.getD_eq_getElem _ _ hi⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    refine ⟨c, hck, j, hj, ?_, ?_⟩
    · have := (List.getElem?_eq_some_iff.1 hj).1
      omega
    · rw [listOf_length]; exact (hC.1 c hck).2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have hi' := (mem_places.1 hi).1
    rw [List.getD_eq_getElem _ _ hi']
    exact hS.1.mem_iff.1 (List.getElem_mem hi')

theorem bytes_ext {a b : List Octet} (hl : a.length = b.length)
    (h : ∀ p < a.length * 8, (bytesToBits a).getD p false = (bytesToBits b).getD p false) : a = b := by
  rw [← bitsToBytes_bytesToBits a, ← bitsToBytes_bytesToBits b]
  congr 1
  exact Shake.list_ext_getD false (by rw [bytesToBits_length, bytesToBits_length, hl])
    (fun p hp => h p (by rwa [bytesToBits_length] at hp))

theorem lane_bit (a : List Octet) (p : ℕ) :
    (Shake.laneOf a (p / 64)).getLsbD (p % 64) = (bytesToBits a).getD p false := by
  rw [Shake.laneOf_getLsbD _ _ _ (Nat.mod_lt _ (by norm_num)), Shake.bytesToBits_getD,
    show 8 * (p / 64) + p % 64 / 8 = p / 8 by omega, show p % 64 % 8 = p % 8 by omega]

theorem plane_bit (a : List Octet) (p : ℕ) (hp : 256 ≤ p) :
    (keyWord a (4 + 10 * ((p - 256) / 10 / 64) + (p - 256) % 10)).getLsbD ((p - 256) / 10 % 64) =
      (bytesToBits a).getD p false := by
  rw [keyWord, if_neg (by omega), BitVec.getLsbD_ofFnLE, dif_pos (Nat.mod_lt _ (by norm_num))]
  refine congrArg (fun i => (bytesToBits a).getD i false) ?_
  show 256 + 10 * (64 * ((4 + 10 * ((p - 256) / 10 / 64) + (p - 256) % 10 - 4) / 10) + (p - 256) / 10 % 64) +
    (4 + 10 * ((p - 256) / 10 / 64) + (p - 256) % 10 - 4) % 10 = p
  omega

theorem key_ext {pk pk' : List Octet} (h1 : pk.length = 1952) (h2 : pk'.length = 1952)
    (h : ∀ x < 244, keyWord pk x = keyWord pk' x) : pk = pk' := by
  refine bytes_ext (h1.trans h2.symm) fun p hp => ?_
  rw [h1] at hp
  by_cases h256 : p < 256
  · have := h (p / 64) (by omega)
    rw [keyWord, keyWord, if_pos (by omega), if_pos (by omega)] at this
    rw [← lane_bit, ← lane_bit, this]
  · rw [← plane_bit pk p (by omega), ← plane_bit pk' p (by omega), h _ (by omega)]

theorem map_range_ext {α : Type} {n : ℕ} {f g : ℕ → α} (h : (List.range n).map f = (List.range n).map g) :
    ∀ x < n, f x = g x := fun x hx => List.map_inj_left.1 h x (List.mem_range.2 hx)

theorem take_row (pk mu : List Octet) : (rowWords pk mu).take 244 = keyWords pk := by
  rw [rowWords, keyWords, ← List.map_take, List.take_range, show min 244 252 = 244 from rfl]
  exact List.map_congr_left fun x hx => by rw [rowOf, if_pos (List.mem_range.1 hx)]

theorem row_ext {pk pk' mu mu' : List Octet} (h1 : pk.length = 1952) (h2 : pk'.length = 1952) (h3 : mu.length = 64)
    (h4 : mu'.length = 64) (h : rowWords pk mu = rowWords pk' mu') : pk = pk' ∧ mu = mu' := by
  have hx := map_range_ext h
  refine ⟨key_ext h1 h2 fun x hx' => ?_, bytes_ext (h3.trans h4.symm) fun p hp => ?_⟩
  · have := hx x (by omega)
    rwa [rowOf, rowOf, if_pos hx', if_pos hx'] at this
  · rw [h3] at hp
    have := hx (244 + p / 64) (by omega)
    rw [rowOf, rowOf, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this
    rw [← lane_bit, ← lane_bit, this]

section
variable (h : ℕ → List W → List W) (h7 : ∀ d x, (h d x).length = 7)
include h7

theorem dgInput_length (L : List (List W)) (hl : ∀ r ∈ L, r.length = 252) : (dgInput h L).length = 15 * L.length := by
  rw [dgInput, flatMap_length_const _ _ 15 (fun r hr => by simp [kd, h7, hl r hr]), Nat.mul_comm]

theorem dgInput_inj : ∀ L L' : List (List W), (∀ r ∈ L, r.length = 252) → (∀ r ∈ L', r.length = 252) →
    dgInput h L = dgInput h L' → L = L' ∨ ∃ r ∈ L, ∃ r' ∈ L', r.take 244 ≠ r'.take 244 ∧ kd h r = kd h r'
  | [], [], _, _, _ => Or.inl rfl
  | [], b :: L', h1, h2, e => by
    have := congrArg List.length e
    rw [dgInput_length h h7 _ h1, dgInput_length h h7 _ h2] at this
    simp at this
  | a :: L, [], h1, h2, e => by
    have := congrArg List.length e
    rw [dgInput_length h h7 _ h1, dgInput_length h h7 _ h2] at this
    simp at this
  | a :: L, b :: L', h1, h2, e => by
    have la := h1 a List.mem_cons_self
    have lb := h2 b List.mem_cons_self
    have e' : (kd h a ++ a.drop 244) ++ dgInput h L = (kd h b ++ b.drop 244) ++ dgInput h L' := e
    obtain ⟨e1, e2⟩ := List.append_inj e' (by simp [kd, h7, la, lb])
    obtain ⟨e3, e4⟩ := List.append_inj e1 (by simp [kd, h7])
    by_cases ht : a.take 244 = b.take 244
    · rcases dgInput_inj L L' (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
        (fun r hr => h2 r (List.mem_cons_of_mem _ hr)) e2 with rfl | ⟨r, hr, r', hr', hc⟩
      · left
        rw [← List.take_append_drop 244 a, ← List.take_append_drop 244 b, ht, e4]
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, r', List.mem_cons_of_mem _ hr', hc⟩
    · exact Or.inr ⟨a, List.mem_cons_self, b, List.mem_cons_self, ht, e3⟩

end

theorem coded : Coded := by
  refine ⟨fun pk pk' h1 h2 e => key_ext h1 h2 (map_range_ext e),
    fun pk pk' mu mu' h1 h2 h3 h4 => ⟨take_row pk mu, row_ext h1 h2 h3 h4⟩, fun h L L' h7 hl => ?_⟩
  have l1 : ∀ r ∈ L, r.length = 252 := fun r hr => hl r (List.mem_append_left _ hr)
  have l2 : ∀ r ∈ L', r.length = 252 := fun r hr => hl r (List.mem_append_right _ hr)
  refine ⟨dgInput_length h h7 L l1, fun _ => ?_⟩
  by_cases e : dgInput h L = dgInput h L'
  · exact (dgInput_inj h h7 L L' l1 l2 e).imp_right Or.inr
  · exact Or.inr (Or.inl e)

end Aggregate.Circuit.Unregistered.Order

namespace Aggregate.Circuit.Unregistered

theorem order_all : OrderStmt := ⟨Order.indexed, Order.coded⟩

end Aggregate.Circuit.Unregistered
