import Refine.Yedoma.Statement.Count
/-! # The count on lists is the model's -/
namespace Refine.Yedoma.Proof
open Classical Finset
open _root_.ExactSeeds (G Hints Shut Decided BandPasses lift lowEnd highEnd sure doubt)
open Common (Vec Fq)

theorem hinted_iff (u : ℕ) (e : ℤ) (w : ZMod 16) (h : 0 < e → (u : ℤ) < G + e) (h0 : e = 0 → 0 < u ∧ (u : ℤ) < G) :
    hinted u e w.val = true ↔ Hints w e u := by
  simp only [hinted, Hints, ZMod.val_eq_zero]
  split
  · simp only [decide_eq_true_eq]; split <;> omega
  · simp only [decide_eq_true_eq]; split <;> omega

/-- The places with p, rising, are the members of the set s. -/
theorem filter_range {n : ℕ} (p : ℕ → Bool) (s : Finset (Fin n)) (h : ∀ k : Fin n, p k.val = true ↔ k ∈ s) :
    (List.range n).filter p = (s.sort (· ≤ ·)).map (·.val) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    (List.pairwise_map.2 (s.sortedLT_sort.pairwise.imp fun x => x)) fun a => ?_
  simp only [List.mem_filter, List.mem_range, List.mem_map, mem_sort]
  constructor
  · rintro ⟨x, y⟩; exact ⟨⟨a, x⟩, (h ⟨a, x⟩).1 y, rfl⟩
  · rintro ⟨k, x, rfl⟩; exact ⟨k.2, (h k).2 x⟩
theorem ofFn_at {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (k : Fin n) : (List.ofFn f)[k.val]! = f k := by
  rw [getElem!_pos _ _ (by simp)]; simp
theorem countP_range {α : Type} (l : List α) (p : α → Bool) (q : ℕ → Bool) (h : ∀ k (hk : k < l.length), q k = p l[k]) :
    (List.range l.length).countP q = l.countP p := by
  have : (List.range l.length).map q = l.map p := List.ext_getElem (by simp) fun k a b => by
    simpa using h k (by simpa using a)
  have e {β : Type} (m : List β) (f : β → Bool) : m.countP f = (m.map f).countP id := by rw [List.countP_map]; rfl
  rw [e _ q, e _ p, this]

section
variable (R : ℕ) (w1 : Vec 6 (ZMod 16)) (e : Vec 6 ℤ) (V : Vec 6 Fq)
/-- All opened values lie in their range. -/
def InRange : Prop := ∀ k, 197 ≤ (V k).val ∧ (V k).val ≤ 523579 + R
theorem inRange_iff : InRange R V ↔ ¬ ∃ k, ¬ (197 ≤ lift V k ∧ lift V k ≤ G - 197 + R) := by
  simp only [InRange, lift, G, not_exists, not_not]
  exact forall_congr' fun k => by omega

theorem ends_model (h : InRange R V) (k : Fin (6 * 256)) :
    let x := ends (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) R k.val
    (x.1 = true ↔ Hints (w1 k) (e k) (lowEnd R (lift V k))) ∧ (x.2 = true ↔ Hints (w1 k) (e k) (highEnd (lift V k))) := by
  have := h k
  simp only [ends, ofFn_at]
  rw [hinted_iff _ _ _ (by simp only [G]; omega) (by simp only [G]; omega),
    hinted_iff _ _ _ (by simp only [G]; omega) (by simp only [G]; omega)]
  have a : ((max ((V k).val - R) 197 : ℕ) : ℤ) = lowEnd R (lift V k) := by simp only [lowEnd, lift]; omega
  have b : ((min (V k).val 523579 : ℕ) : ℤ) = highEnd (lift V k) := by simp only [highEnd, lift, G]; omega
  rw [a, b]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem tally_model : tally (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) R 55 =
    if Shut R w1 e (lift V) then .closed else if Decided R w1 e (lift V) then .decided
    else .band #(sure R w1 e (lift V)) ((doubtList R w1 e V).map (·.val)) := by
  have o : (∃ x ∈ List.ofFn fun k => (V k).val, x < 197 ∨ 523579 + R < x) ↔ ¬ InRange R V := by
    simp only [List.mem_ofFn, InRange, not_forall]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, p⟩; exact ⟨k, by omega⟩
    · rintro ⟨k, p⟩; exact ⟨_, ⟨k, rfl⟩, by omega⟩
  by_cases h : InRange R V
  · have a := filter_range (fun i => (ends (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) R i).1 &&
      (ends (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) R i).2) (sure R w1 e (lift V)) fun k => by
        obtain ⟨x, y⟩ := ends_model R w1 e V h k
        simp only [sure, mem_filter, mem_univ, true_and, Bool.and_eq_true, x, y]
    have b := filter_range (fun i => (ends (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) R i).1 !=
      (ends (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) R i).2) (doubt R w1 e (lift V)) fun k => by
        obtain ⟨x, y⟩ := ends_model R w1 e V h k
        simp only [doubt, mem_filter, mem_univ, true_and, ← x, ← y]
        generalize (ends _ _ _ _ _) = z
        obtain ⟨p, q⟩ := z
        cases p <;> cases q <;> simp [Xor]
    have h' := (inRange_iff R V).1 h
    simp only [tally, List.length_ofFn, List.countP_eq_length_filter, a, b, o, h, Shut, Decided, h', List.length_map, length_sort,
      doubtList, not_true, false_or]
    by_cases p : 55 < #(sure R w1 e (lift V))
    · simp only [p, if_true]
    · by_cases q : #(sure R w1 e (lift V)) + #(doubt R w1 e (lift V)) ≤ 55 <;> simp only [p, q, if_true, if_false]
  · rw [if_pos (.inl (by simpa [inRange_iff] using h))]
    simp only [tally, o, h, not_false_eq_true, true_or, if_true]

theorem banded_model (hR : R ≤ 523776) (hs : ¬ Shut R w1 e (lift V)) (m : Vec 6 Fq) :
    Banded (List.ofFn fun k => (V k).val) (List.ofFn e) (List.ofFn fun k => (w1 k).val) #(sure R w1 e (lift V))
      ((doubtList R w1 e V).map (·.val)) ((doubtList R w1 e V).map fun k => (m k).val) R 55 ↔
    BandPasses R w1 e (lift V) (lift m) ∧ ∀ k ∈ doubtList R w1 e V, (m k).val ≤ (V k).val := by
  have h : InRange R V := (inRange_iff R V).2 fun x => hs (.inl x)
  have mem (k) : k ∈ doubtList R w1 e V ↔ k ∈ doubt R w1 e (lift V) := by simp [doubtList]
  have nd : (doubtList R w1 e V).Nodup := sort_nodup _ _
  generalize doubtList R w1 e V = D at mem nd
  have at1 (k) (hk : k < D.length) : (D.map (·.val))[k]! = D[k].val := by rw [getElem!_pos _ _ (by simpa using hk)]; simp
  have at2 (k) (hk : k < D.length) : (D.map fun k => (m k).val)[k]! = (m D[k]).val := by
    rw [getElem!_pos _ _ (by simpa using hk)]; simp
  have fits : (∀ k < D.length, (D.map fun k => (m k).val)[k]! ≤ R ∧ (D.map fun k => (m k).val)[k]! ≤
      (List.ofFn fun k => (V k).val)[(D.map (·.val))[k]!]!) ↔ ∀ k ∈ D, (m k).val ≤ R ∧ (m k).val ≤ (V k).val := by
    rw [List.forall_mem_iff_forall_getElem]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [at1 k hk, at2 k hk, ofFn_at]
  have counts (hf : ∀ k ∈ D, (m k).val ≤ R ∧ (m k).val ≤ (V k).val) :
      D.countP (fun k => hinted ((V k).val - (m k).val) (e k) (w1 k).val) =
        #{k ∈ doubt R w1 e (lift V) | Hints (w1 k) (e k) (lift V k - lift m k)} := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
    refine congrArg Finset.card (Finset.ext fun k => ?_)
    simp only [List.mem_toFinset, List.mem_filter, mem_filter, ← mem]
    refine and_congr_right fun hk => ?_
    have a := hf k hk
    have b := h k
    have c := (mem k).1 hk
    unfold doubt at c
    replace c := (mem_filter.1 c).2
    simp only [Xor, Hints, lowEnd, highEnd, lift, G] at c
    rw [hinted_iff _ _ _ (by simp only [G]; split at c <;> omega) (by simp only [G]; split at c <;> omega)]
    simp only [lift, Nat.cast_sub a.2]
  simp only [Banded, List.length_map, fits, BandPasses]
  rw [countP_range D (fun k => hinted ((V k).val - (m k).val) (e k) (w1 k).val) _ fun k hk => by
    rw [at1 k hk, at2 k hk, ofFn_at, ofFn_at, ofFn_at]]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨fun k hk => by have := a k ((mem k).2 hk); simp only [lift]; omega, by rwa [counts a] at b⟩, fun k hk => (a k hk).2⟩
  · rintro ⟨⟨a, b⟩, c⟩
    have f : ∀ k ∈ D, (m k).val ≤ R ∧ (m k).val ≤ (V k).val := fun k hk => by
      have := a k ((mem k).1 hk); simp only [lift] at this; exact ⟨by omega, c k hk⟩
    exact ⟨f, by rwa [counts f]⟩
end
end Refine.Yedoma.Proof
