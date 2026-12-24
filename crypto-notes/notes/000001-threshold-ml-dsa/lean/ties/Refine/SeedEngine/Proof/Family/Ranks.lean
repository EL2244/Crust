import Refine.SeedEngine.Statement.Family
import Refine.SeedEngine.Proof.Keys.Misses
/-! # The family for signers, by ranks -/
noncomputable section
namespace Refine.SeedEngine.Proof.Kin
open Aeneas Aeneas.Std Rust seed_engine Classical Finset SeedEngine.Kin

theorem add_ofMembers (l : List ℕ) (nd : l.Nodup) (A : ℕ) (h : ∀ j ∈ l, A.testBit j = false) (j : ℕ) :
    (A + ofMembers l).testBit j = true ↔ A.testBit j = true ∨ j ∈ l := by
  induction l generalizing A with
  | nil => simp [ofMembers]
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [show A + ofMembers (a :: l) = A + 2 ^ a + ofMembers l by simp [ofMembers, Nat.add_assoc], add_two_pow (h a (by simp)),
      ih nd.2 _ fun i hi => by
        have : a ≠ i := fun e => nd.1 (e ▸ hi)
        simp [h i (by simp [hi]), this]]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((c | c) | c)
      exacts [.inl c, .inr (.inl c.symm), .inr (.inr c)]
    · rintro (c | c | c)
      exacts [.inl (.inl c), .inl (.inr c.symm), .inr c]
theorem ofMembers_bit (l : List ℕ) (nd : l.Nodup) (j : ℕ) : (ofMembers l).testBit j = true ↔ j ∈ l := by
  simpa using add_ofMembers l nd 0 (by simp) j
theorem lt_of_bits {n A : ℕ} (h : ∀ j, A.testBit j = true → j < n) : A < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_contra c
    have := h i (by simpa using c)
    omega
theorem bit_lt {n A j : ℕ} (h : A < 2 ^ n) (b : A.testBit j = true) : j < n := by
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at b
  exact absurd b (by simp)
theorem bits_ext {A B : ℕ} (h : ∀ j, A.testBit j = true ↔ B.testBit j = true) : A = B :=
  Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 (h j)

/-- The holders that lowest takes. -/
def low (n c : ℕ) (p : ℕ → Bool) : List ℕ := ((List.range n).filter p).take c
theorem low_nodup (n c p) : (low n c p).Nodup := (List.nodup_range.filter _).sublist (List.take_sublist ..)
theorem mem_low {n c p j} (h : j ∈ low n c p) : j < n ∧ p j = true := by simpa using List.mem_of_mem_take h
theorem low_length (n c p) : (low n c p).length = min c ((List.range n).filter p).length := List.length_take
theorem grow_bit {A n c : ℕ} {p : ℕ → Bool} (h : ∀ j < n, p j = true → A.testBit j = false) (j : ℕ) :
    (A + lowest n c p).testBit j = true ↔ A.testBit j = true ∨ j ∈ low n c p :=
  add_ofMembers _ (low_nodup n c p) A (fun i hi => h i (mem_low hi).1 (mem_low hi).2) j
theorem grow_members {A n c : ℕ} {p : ℕ → Bool} (hn : n ≤ 32) (h : ∀ j < n, p j = true → A.testBit j = false) :
    members (A + lowest n c p) = members A ∪ (low n c p).toFinset ∧ #(members (A + lowest n c p)) = #(members A) + (low n c p).length := by
  have e : members (A + lowest n c p) = members A ∪ (low n c p).toFinset := by
    ext j
    simp only [mem_members, grow_bit h, mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨a, b | b⟩
      exacts [.inl ⟨a, b⟩, .inr b]
    · rintro (⟨a, b⟩ | b)
      exacts [⟨a, .inl b⟩, ⟨by have := (mem_low b).1; omega, .inr b⟩]
  refine ⟨e, ?_⟩
  rw [e, card_union_of_disjoint, List.toFinset_card_of_nodup (low_nodup ..)]
  rw [disjoint_left]
  intro j hj hj'
  have m := mem_low (List.mem_toFinset.1 hj')
  have := h j m.1 m.2
  simp [(mem_members.1 hj).2] at this
theorem grow_lt {A n c N : ℕ} {p : ℕ → Bool} (h : ∀ j < n, p j = true → A.testBit j = false) (hA : A < 2 ^ N) (hn : n ≤ N) :
    A + lowest n c p < 2 ^ N := lt_of_bits fun j b => by
  rcases (grow_bit h j).1 b with c | c
  exacts [bit_lt hA c, (mem_low c).1.trans_le hn]
theorem signersIn_bit (t V j : ℕ) : (signersIn t V).testBit j = true ↔ j < t ∧ V.testBit j = true := by
  simp [signersIn, Nat.testBit_mod_two_pow]
theorem signersIn_members (t V : ℕ) : members (signersIn t V) = (members V).filter (· < t) := by
  ext j; simp only [mem_members, signersIn_bit, mem_filter]; tauto

/-- A member among n holders, of at most the size, with at most f signers. -/
def Good (n t size f V : ℕ) : Prop := V < 2 ^ n ∧ #(members V) ≤ size ∧ #(members (signersIn t V)) ≤ f

/-- U with more helpers. -/
def helped (n t size f U : ℕ) : ℕ := U + lowest n (size - f) fun j => t ≤ j && !U.testBit j
theorem helped_facts {n t size f U : ℕ} (hn : n ≤ 26) (hf : f ≤ size) (hU : U < 2 ^ n) (hc : #(members U) = f) :
    Good n t size f (helped n t size f U) ∧ members U ⊆ members (helped n t size f U) := by
  have h : ∀ j < n, (decide (t ≤ j) && !U.testBit j) = true → U.testBit j = false := fun j _ b => by simp at b; exact b.2
  obtain ⟨e, c⟩ := grow_members (c := size - f) (by omega) h
  have := low_length n (size - f) fun j => decide (t ≤ j) && !U.testBit j
  refine ⟨⟨grow_lt h hU le_rfl, by unfold helped; omega, ?_⟩, by unfold helped; rw [e]; exact subset_union_left⟩
  rw [signersIn_members]
  refine le_trans (card_le_card fun j hj => ?_) hc.le
  obtain ⟨a, b⟩ := mem_filter.1 hj
  unfold helped at a
  rcases mem_union.1 (e ▸ a) with a | a
  · exact a
  · have := (mem_low (List.mem_toFinset.1 a)).2
    simp at this
    omega
theorem grown_facts {n t size f U : ℕ} (hn : n ≤ 26) (ht : t ≤ n) (hf : f ≤ size) (hU : U < 2 ^ n) (hc : #(members U) = f) :
    Good n t size f (grown n t size f U) ∧ members U ⊆ members (grown n t size f U) := by
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := helped_facts (t := t) hn hf hU hc
  set V := helped n t size f U with hV
  set c := min (size - #(members V)) (f - #(members (signersIn t V))) with hc'
  have h : ∀ j < t, (!V.testBit j) = true → V.testBit j = false := fun j _ b => by simpa using b
  obtain ⟨e, k⟩ := grow_members (c := c) (by omega) h
  have l := low_length t c fun j => !V.testBit j
  change Good n t size f (V + lowest t c fun j => !V.testBit j) ∧ members U ⊆ members (V + lowest t c fun j => !V.testBit j)
  refine ⟨⟨grow_lt h g1 ht, by omega, ?_⟩, g4.trans (by rw [e]; exact subset_union_left)⟩
  rw [signersIn_members, e, filter_union]
  refine (card_union_le ..).trans ?_
  have := (card_filter_le (low t c fun j => !V.testBit j).toFinset (· < t)).trans (List.toFinset_card_le _)
  rw [← signersIn_members]
  omega

/-- A with the helpers h above it. -/
theorem pick_facts {n t size f A h : ℕ} (hn : n ≤ 26) (ht : t ≤ n) (hf : f ≤ size) (hA : A ∈ sets t f 0)
    (hh : h ∈ sets (n - t) (min (size - f) (n - t)) 0) : Good n t size f (A + 2 ^ t * h) ∧ signersIn t (A + 2 ^ t * h) = A := by
  obtain ⟨a1, a2, -⟩ := mem_sets.1 hA
  obtain ⟨h1, h2, -⟩ := mem_sets.1 hh
  have e : signersIn t (A + 2 ^ t * h) = A := by rw [signersIn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a1]
  have bit : ∀ j, (A + 2 ^ t * h).testBit j = if j < t then A.testBit j else h.testBit (j - t) := fun j => by
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ a1]
  refine ⟨⟨lt_of_bits fun j b => ?_, ?_, by rw [e, a2]⟩, e⟩
  · rw [bit] at b
    split at b
    · omega
    · have := bit_lt h1 b; omega
  · have : members (A + 2 ^ t * h) ⊆ members A ∪ (members h).image (· + t) := fun j hj => by
      obtain ⟨j32, b⟩ := mem_members.1 hj
      rw [bit] at b
      split at b
      · exact mem_union_left _ (mem_members.2 ⟨j32, b⟩)
      · exact mem_union_right _ (mem_image.2 ⟨j - t, mem_members.2 ⟨by omega, b⟩, by omega⟩)
    have := (card_le_card this).trans (card_union_le ..)
    have := card_image_le (s := members h) (f := (· + t))
    omega
theorem helpers_pos {n t size f : ℕ} (hn : n ≤ 26) : 0 < (sets (n - t) (min (size - f) (n - t)) 0).length := by
  rw [sets_length_all _ _ (by omega)]
  exact Nat.choose_pos (min_le_right ..)
theorem picked_facts {n t size f : ℕ} (hn : n ≤ 26) (ht : t ≤ n) (hf : f ≤ size) :
    (∀ V ∈ picked n t size f, Good n t size f V) ∧ (picked n t size f).Nodup := by
  have pos := helpers_pos (t := t) (size := size) (f := f) hn
  have mem : ∀ y, (sets (n - t) (min (size - f) (n - t)) 0)[y % (sets (n - t) (min (size - f) (n - t)) 0).length]! ∈
      sets (n - t) (min (size - f) (n - t)) 0 := fun y => by
    rw [getElem!_pos (sets (n - t) (min (size - f) (n - t)) 0) _ (Nat.mod_lt _ pos)]; exact List.getElem_mem _
  refine ⟨fun V hV => ?_, List.Nodup.map_on (fun A hA B hB e => ?_) ((sets_sorted ..).imp ne_of_lt)⟩
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hV
    exact (pick_facts hn ht hf hA (mem _)).1
  · rw [← (pick_facts hn ht hf hA (mem _)).2, ← (pick_facts hn ht hf hB (mem _)).2]
    exact congrArg _ e

/-- One step of the fill. -/
def next (n t size f : ℕ) (all : List ℕ) (U : ℕ) : List ℕ :=
  if ∃ V ∈ all, members U ⊆ members V then all else all ++ [grown n t size f U]
theorem filled_facts {n t size f : ℕ} (hn : n ≤ 26) (ht : t ≤ n) (hf : f ≤ size) (l all : List ℕ) (hl : ∀ U ∈ l, U ∈ sets n f 0)
    (g : ∀ V ∈ all, Good n t size f V) (nd : all.Nodup) : let r := l.foldl (next n t size f) all
    (∀ V ∈ r, Good n t size f V) ∧ r.Nodup ∧ (∀ V ∈ all, V ∈ r) ∧ ∀ U ∈ l, ∃ V ∈ r, members U ⊆ members V := by
  induction l generalizing all with
  | nil => exact ⟨g, nd, fun _ h => h, by simp⟩
  | cons U l ih =>
    obtain ⟨u1, u2, -⟩ := mem_sets.1 (hl U (by simp))
    obtain ⟨a, b⟩ := grown_facts hn ht hf u1 u2
    have step : (∀ V ∈ next n t size f all U, Good n t size f V) ∧ (next n t size f all U).Nodup ∧
        (∀ V ∈ all, V ∈ next n t size f all U) ∧ ∃ V ∈ next n t size f all U, members U ⊆ members V := by
      unfold next
      split
      · exact ⟨g, nd, fun _ h => h, ‹_›⟩
      · rename_i c
        refine ⟨fun V hV => ?_, ?_, fun V hV => by simp [hV], _, by simp, b⟩
        · rcases List.mem_append.1 hV with h | h
          exacts [g V h, List.mem_singleton.1 h ▸ a]
        · exact List.nodup_append.2 ⟨nd, by simp, fun x hx y hy e => c ⟨x, hx, by rw [e, List.mem_singleton.1 hy]; exact b⟩⟩
    obtain ⟨i1, i2, i3, i4⟩ := ih _ (fun V h => hl V (by simp [h])) step.1 step.2.1
    refine ⟨i1, i2, fun V h => i3 V (step.2.2.1 V h), fun W hW => ?_⟩
    rcases List.mem_cons.1 hW with rfl | h
    · obtain ⟨V, hV, s⟩ := step.2.2.2
      exact ⟨V, i3 V hV, s⟩
    · exact i4 W h
theorem byRank_eq (n t size f : ℕ) : byRank n t size f = (sets n f 0).foldl (next n t size f) (picked n t size f) := rfl
theorem byRank_facts {n t size f : ℕ} (hn : n ≤ 26) (ht : t ≤ n) (hf : f ≤ size) : (∀ V ∈ byRank n t size f, Good n t size f V) ∧
    (byRank n t size f).Nodup ∧ ∀ U < 2 ^ n, #(members U) = f → ∃ V ∈ byRank n t size f, members U ⊆ members V := by
  obtain ⟨a, b⟩ := picked_facts hn ht hf
  obtain ⟨c, d, -, e⟩ := filled_facts hn ht hf _ _ (fun _ h => h) a b
  exact ⟨c, d, fun U h1 h2 => e U (mem_sets.2 ⟨h1, h2, by simp⟩)⟩
theorem nodup_le {n : ℕ} {l : List ℕ} (nd : l.Nodup) (h : ∀ V ∈ l, V < 2 ^ n) : l.length ≤ 2 ^ n := by
  rw [← List.toFinset_card_of_nodup nd]
  exact (card_le_card fun V hV => mem_range.2 (h V (List.mem_toFinset.1 hV))).trans (by simp)

theorem count_bits {t V : ℕ} (ht : t ≤ 32) : ((List.range t).filter V.testBit).length = #(members (signersIn t V)) := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_members, signersIn_bit]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
theorem signedBy_facts {t f V : ℕ} (ht : t ≤ 32) (hf : f ≤ t) (h : #(members (signersIn t V)) ≤ f) :
    signedBy t f V < 2 ^ t ∧ #(members (signedBy t f V)) = f ∧ members (signersIn t V) ⊆ members (signedBy t f V) := by
  have p : ∀ j < t, (!V.testBit j) = true → (signersIn t V).testBit j = false := fun j _ b => by
    cases c : (signersIn t V).testBit j
    · rfl
    · simp [((signersIn_bit ..).1 c).2] at b
  obtain ⟨e, k⟩ := grow_members (c := f - #(members (signersIn t V))) ht p
  have l := low_length t (f - #(members (signersIn t V))) fun j => !V.testBit j
  have s := List.length_eq_length_filter_add (l := List.range t) V.testBit
  rw [count_bits ht, List.length_range] at s
  refine ⟨grow_lt p (Nat.mod_lt _ (by positivity)) le_rfl, by unfold signedBy; omega, by unfold signedBy; rw [e]; exact subset_union_left⟩

/-- The holder at each rank. -/
def order (n S : ℕ) : List ℕ := (List.range n).filter S.testBit ++ (List.range n).filter fun j => !S.testBit j
theorem order_perm (n S : ℕ) : (order n S).Perm (List.range n) := List.filter_append_perm _ _
theorem order_length (n S : ℕ) : (order n S).length = n := (order_perm n S).length_eq.trans List.length_range
theorem order_lt {n S i : ℕ} (h : i < n) : (order n S)[i]! < n := by
  rw [getElem!_pos _ _ (by rw [order_length]; exact h)]
  exact List.mem_range.1 ((order_perm n S).subset (List.getElem_mem _))
theorem order_inj {n S i j : ℕ} (hi : i < n) (hj : j < n) (e : (order n S)[i]! = (order n S)[j]!) : i = j := by
  rw [getElem!_pos _ _ (by rw [order_length]; exact hi), getElem!_pos _ _ (by rw [order_length]; exact hj)] at e
  exact ((order_perm n S).nodup_iff.2 List.nodup_range).getElem_inj_iff.1 e
theorem order_onto {n S j : ℕ} (h : j < n) : ∃ i < n, (order n S)[i]! = j := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((order_perm n S).symm.subset (List.mem_range.2 h))
  exact ⟨i, by rwa [order_length] at hi, by rw [getElem!_pos (order n S) i hi, e]⟩
theorem order_signer {n S i : ℕ} (hn : n ≤ 32) (hS : S < 2 ^ n) (h : i < n) : S.testBit (order n S)[i]! = true ↔ i < #(members S) := by
  have c := count_bits (V := S) hn
  rw [signersIn, Nat.mod_eq_of_lt hS] at c
  rw [getElem!_pos _ _ (by rw [order_length]; exact h), ← c]
  simp only [order, List.getElem_append]
  split
  · exact ⟨fun _ => ‹_›, fun _ => (List.mem_filter.1 (List.getElem_mem _)).2⟩
  · refine ⟨fun b => ?_, fun b => absurd b ‹_›⟩
    have := (List.mem_filter.1 (List.getElem_mem (l := (List.range n).filter fun j => !S.testBit j)
      (by have := order_length n S; simp only [order, List.length_append] at this; omega : i - ((List.range n).filter S.testBit).length < _))).2
    simp [b] at this
theorem unranked_bit (n S V j : ℕ) : (unranked n S V).testBit j = true ↔ ∃ i < n, V.testBit i = true ∧ (order n S)[i]! = j := by
  show (ofMembers (((List.range n).filter V.testBit).map ((order n S)[·]!))).testBit j = true ↔ _
  rw [ofMembers_bit _ (List.Nodup.map_on (fun a ha b hb e => order_inj (by simp at ha; exact ha.1) (by simp at hb; exact hb.1) e)
    (List.nodup_range.filter _))]
  simp only [List.mem_map, List.mem_filter, List.mem_range, and_assoc]
theorem unranked_lt (n S V : ℕ) : unranked n S V < 2 ^ n := lt_of_bits fun j b => by
  obtain ⟨i, hi, -, rfl⟩ := (unranked_bit ..).1 b
  exact order_lt hi
theorem unranked_members {n S V : ℕ} (hn : n ≤ 32) (h : V < 2 ^ n) : members (unranked n S V) = (members V).image ((order n S)[·]!) := by
  ext j
  simp only [mem_members, unranked_bit, mem_image]
  constructor
  · rintro ⟨-, i, hi, b, e⟩
    exact ⟨i, ⟨by omega, b⟩, e⟩
  · rintro ⟨i, ⟨-, b⟩, rfl⟩
    have hi := bit_lt h b
    exact ⟨by have := order_lt (S := S) hi; omega, i, hi, b, rfl⟩
theorem unranked_card {n S V : ℕ} (hn : n ≤ 32) (h : V < 2 ^ n) : #(members (unranked n S V)) = #(members V) := by
  rw [unranked_members hn h]
  exact card_image_of_injOn fun a ha b hb e => order_inj (bit_lt h (mem_members.1 ha).2) (bit_lt h (mem_members.1 hb).2) e
theorem unranked_inj {n S V W : ℕ} (hV : V < 2 ^ n) (hW : W < 2 ^ n) (e : unranked n S V = unranked n S W) : V = W := by
  have one : ∀ {A B : ℕ}, A < 2 ^ n → unranked n S A = unranked n S B → ∀ j, A.testBit j = true → B.testBit j = true := fun hA e j b => by
    have hj := bit_lt hA b
    obtain ⟨i, hi, c, k⟩ := (unranked_bit ..).1 (e ▸ (unranked_bit n S _ _).2 ⟨j, hj, b, rfl⟩)
    exact order_inj hi hj k ▸ c
  exact bits_ext fun j => ⟨one hV e j, one hW e.symm j⟩
theorem unranked_onto {n S U : ℕ} (hn : n ≤ 32) (h : U < 2 ^ n) : ∃ W < 2 ^ n, unranked n S W = U := by
  obtain ⟨W, hW, e⟩ := exists_members hn (s := (range n).filter fun i => U.testBit (order n S)[i]!) (filter_subset ..)
  refine ⟨W, hW, bits_ext fun j => (unranked_bit ..).trans ⟨?_, fun b => ?_⟩⟩
  · rintro ⟨i, hi, b, rfl⟩
    have m : i ∈ members W := mem_members.2 ⟨by omega, b⟩
    rw [e] at m
    exact (mem_filter.1 m).2
  · obtain ⟨i, hi, rfl⟩ := order_onto (S := S) (bit_lt h b)
    exact ⟨i, hi, (mem_members.1 (e ▸ mem_filter.2 ⟨mem_range.2 hi, b⟩ : i ∈ members W)).2, rfl⟩
theorem unranked_signed {n S f V : ℕ} (hn : n ≤ 32) (hS : S < 2 ^ n) (hf : f ≤ #(members S)) (hV : V < 2 ^ n)
    (h : #(members (signersIn (members S).card V)) ≤ f) : let B := unranked n S (signedBy (members S).card f V)
    (members B).card = f ∧ members (unranked n S V) ∩ members S ⊆ members B ∧ members B ⊆ members S := by
  have tn : #(members S) ≤ n := (card_le_card (members_subset hS)).trans (by simp)
  obtain ⟨a, b, c⟩ := signedBy_facts (by omega) hf h
  have a' := a.trans_le (Nat.pow_le_pow_right (by norm_num) tn)
  refine ⟨(unranked_card hn a').trans b, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_inter.1 hj
    rw [unranked_members hn hV] at h1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    rw [unranked_members hn a']
    refine mem_image_of_mem _ (c ?_)
    rw [signersIn_members]
    exact mem_filter.2 ⟨hi, (order_signer hn hS (bit_lt hV (mem_members.1 hi).2)).1 (mem_members.1 h2).2⟩
  · rw [unranked_members hn a'] at hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    have it := bit_lt a (mem_members.1 hi).2
    exact mem_members.2 ⟨by have := order_lt (S := S) (it.trans_le tn); omega, (order_signer hn hS (by omega)).2 it⟩

end Refine.SeedEngine.Proof.Kin
