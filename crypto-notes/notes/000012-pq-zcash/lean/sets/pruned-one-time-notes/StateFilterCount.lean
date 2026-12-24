import Mathlib
open Finset
namespace StorageCounting
variable {K St : Type*} [Fintype K] [DecidableEq K]

/-- number of coordinates of k that the state s accepts -/
def hits {n : ℕ} (Acc : St → Finset K) (s : St) (k : Fin n → K) : ℕ :=
  (univ.filter (fun i => k i ∈ Acc s)).card

/-- Encoding form, with cap and truncation: S0 = states that are short and accept at most a keys. -/
theorem filter_count {n m a : ℕ} (Acc : St → Finset K) (S0 : Finset St)
    (st : (Fin n → K) → St) (G : Finset (Fin n → K))
    (ha : ∀ s ∈ S0, (Acc s).card ≤ a)
    (hG : ∀ k ∈ G, st k ∈ S0 ∧ m ≤ hits Acc (st k) k) :
    G.card ≤ S0.card * (n.choose m * (a ^ m * Fintype.card K ^ (n - m))) := by
  classical
  let box : St → Finset (Fin n) → Finset (Fin n → K) :=
    fun s I => Fintype.piFinset (fun i => if i ∈ I then Acc s else univ)
  have hsub : G ⊆ S0.biUnion (fun s => (powersetCard m univ).biUnion (fun I => box s I)) := by
    intro k hk
    obtain ⟨h0, hm⟩ := hG k hk
    obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hm
    refine mem_biUnion.2 ⟨st k, h0, mem_biUnion.2 ⟨I, mem_powersetCard.2 ⟨subset_univ _, hc⟩, ?_⟩⟩
    refine Fintype.mem_piFinset.2 (fun i => ?_)
    by_cases hi : i ∈ I
    · simpa [hi] using (mem_filter.1 (hI hi)).2
    · simp [hi]
  have hbox : ∀ s ∈ S0, ∀ I ∈ powersetCard m (univ : Finset (Fin n)),
      (box s I).card ≤ a ^ m * Fintype.card K ^ (n - m) := by
    intro s hs I hI
    have hc := (mem_powersetCard.1 hI).2
    have h1 : (univ.filter (fun i : Fin n => i ∈ I)).card = m := by simpa using hc
    have h2 : (univ.filter (fun i : Fin n => ¬ i ∈ I)).card = n - m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i ∈ I)
      simp only [card_univ, Fintype.card_fin] at this
      omega
    simp only [box, Fintype.card_piFinset, apply_ite card, card_univ]
    rw [prod_ite, prod_const, prod_const, h1, h2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ha s hs) _)
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun s hs => ?_))
  refine (card_biUnion_le_card_mul _ _ _ (hbox s hs)).trans ?_
  simp [card_powersetCard]

/-- the bit strings of length at most S -/
def shortBits (S : ℕ) : Finset (List Bool) :=
  (range (S + 1)).biUnion (fun l => (univ : Finset (Fin l → Bool)).image (fun f => List.ofFn f))

theorem mem_shortBits {S : ℕ} {s : List Bool} : s ∈ shortBits S ↔ s.length ≤ S := by
  constructor
  · intro h
    obtain ⟨l, hl, h2⟩ := mem_biUnion.1 h
    obtain ⟨f, -, rfl⟩ := mem_image.1 h2
    simp only [List.length_ofFn]
    have := mem_range.1 hl
    omega
  · intro h
    exact mem_biUnion.2 ⟨s.length, mem_range.2 (by omega), mem_image.2 ⟨s.get, mem_univ _, by simp⟩⟩

theorem geom_two (n : ℕ) : ∑ l ∈ range n, 2 ^ l + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

/-- there are at most 2^(S+1) bit strings of length at most S -/
theorem card_shortBits (S : ℕ) : (shortBits S).card ≤ 2 ^ (S + 1) := by
  calc (shortBits S).card ≤ ∑ l ∈ range (S + 1),
        ((univ : Finset (Fin l → Bool)).image (fun f => List.ofFn f)).card := by
          rw [shortBits]; exact card_biUnion_le
    _ ≤ ∑ l ∈ range (S + 1), 2 ^ l := sum_le_sum (fun l _ => card_image_le.trans (by simp))
    _ ≤ 2 ^ (S + 1) := by have := geom_two (S + 1); omega

/-- filter_count for bit-string states: the state of each tuple has at most S bits and accepts at most a keys. Other strings may accept any keys. -/
theorem filter_bits {n m a S : ℕ} (Acc : List Bool → Finset K)
    (st : (Fin n → K) → List Bool) (G : Finset (Fin n → K))
    (hG : ∀ k ∈ G, (st k).length ≤ S ∧ (Acc (st k)).card ≤ a ∧ m ≤ hits Acc (st k) k) :
    G.card ≤ 2 ^ (S + 1) * (n.choose m * (a ^ m * Fintype.card K ^ (n - m))) :=
  (filter_count Acc ((shortBits S).filter fun s => (Acc s).card ≤ a) st G (fun _ hs => (mem_filter.1 hs).2)
    (fun k hk => ⟨mem_filter.2 ⟨mem_shortBits.2 (hG k hk).1, (hG k hk).2.1⟩, (hG k hk).2.2⟩)).trans
    (Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (card_shortBits S)))

/-- at most a keys have a nonempty list and each list holds at most z payloads: at most a*z accepted pairs. -/
theorem pairs_count {X : Type*} [Fintype X] [DecidableEq X] (L : K → Finset X) {a z : ℕ}
    (ha : (univ.filter (fun k => (L k).Nonempty)).card ≤ a) (hz : ∀ k, (L k).card ≤ z) :
    (univ.filter (fun p : K × X => p.2 ∈ L p.1)).card ≤ a * z := by
  classical
  have hsub : univ.filter (fun p : K × X => p.2 ∈ L p.1) ⊆
      (univ.filter (fun k => (L k).Nonempty)).biUnion (fun k => (L k).image (fun x => (k, x))) := by
    rintro ⟨k, x⟩ hp
    have hx : x ∈ L k := (mem_filter.1 hp).2
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, ⟨x, hx⟩⟩, mem_image.2 ⟨x, hx, rfl⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ z
    (fun k _ => card_image_le.trans (hz k))).trans (Nat.mul_le_mul_right _ ha))

open Classical in
/-- Swap theorem as a finite game. Uniform keys and coins. World A: all n tokens used. World B i: token i
stays idle. live: in B i key i is refused on at most e points. priv: in A it is refused on at most d more.
c bounds the points of A outside S0. -/
theorem swap_count {n m a e d c : ℕ} {Om : Type*} [Fintype Om] (hmn : m ≤ n)
    (Acc : St → Finset K) (S0 : Finset St)
    (A : (Fin n → K) × Om → St) (B : Fin n → (Fin n → K) × Om → St)
    (ha : ∀ s ∈ S0, (Acc s).card ≤ a)
    (live : ∀ i, (univ.filter (fun p => p.1 i ∉ Acc (B i p))).card ≤ e)
    (priv : ∀ i, (univ.filter (fun p => p.1 i ∉ Acc (A p))).card ≤
      (univ.filter (fun p => p.1 i ∉ Acc (B i p))).card + d)
    (out : (univ.filter (fun p => A p ∉ S0)).card ≤ c) :
    (n - m + 1) * (Fintype.card K ^ n * Fintype.card Om) ≤ n * (e + d) + (n - m + 1) * (c +
      Fintype.card Om * (S0.card * (n.choose m * (a ^ m * Fintype.card K ^ (n - m))))) := by
  let good : (Fin n → K) × Om → Prop := fun p => A p ∈ S0 ∧ m ≤ hits Acc (A p) p.1
  let few : (Fin n → K) × Om → Prop := fun p => hits Acc (A p) p.1 < m
  have htot : Fintype.card K ^ n * Fintype.card Om ≤
      (univ.filter few).card + ((univ.filter (fun p => A p ∉ S0)).card + (univ.filter good).card) := by
    have hs : (univ : Finset ((Fin n → K) × Om)) ⊆
        univ.filter few ∪ (univ.filter (fun p => A p ∉ S0) ∪ univ.filter good) := by
      intro p _
      by_cases h0 : A p ∈ S0 <;> by_cases h1 : hits Acc (A p) p.1 < m
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h0, not_lt.1 h1⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h0⟩))
    have := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    simpa using this
  have hgood : (univ.filter good).card ≤
      Fintype.card Om * (S0.card * (n.choose m * (a ^ m * Fintype.card K ^ (n - m)))) := by
    have hsub : univ.filter good ⊆ (univ : Finset Om).biUnion
        (fun w => (univ.filter (fun k => good (k, w))).image (fun k => (k, w))) := by
      rintro ⟨k, w⟩ hp
      exact mem_biUnion.2 ⟨w, mem_univ _, mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩, rfl⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ (fun w _ => card_image_le.trans
      (filter_count Acc S0 (fun k => A (k, w)) _ ha (fun k hk => (mem_filter.1 hk).2)))).trans (by simp))
  have hbad : (n - m + 1) * (univ.filter few).card ≤ n * (e + d) := by
    have h1 : ∀ p, few p → n - m + 1 ≤ (univ.filter (fun i => p.1 i ∉ Acc (A p))).card := by
      intro p hp
      have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => p.1 i ∈ Acc (A p))
      simp only [card_univ, Fintype.card_fin] at hs
      have : (univ.filter (fun i => p.1 i ∈ Acc (A p))).card < m := hp
      omega
    calc (n - m + 1) * (univ.filter few).card
        = ∑ _p ∈ univ.filter few, (n - m + 1) := by simp [mul_comm]
      _ ≤ ∑ p ∈ univ.filter few, (univ.filter (fun i => p.1 i ∉ Acc (A p))).card :=
          sum_le_sum (fun p hp => h1 p (mem_filter.1 hp).2)
      _ ≤ ∑ p : (Fin n → K) × Om, (univ.filter (fun i => p.1 i ∉ Acc (A p))).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ i, (univ.filter (fun p : (Fin n → K) × Om => p.1 i ∉ Acc (A p))).card := by
          simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _i : Fin n, (e + d) := sum_le_sum (fun i _ => (priv i).trans (Nat.add_le_add_right (live i) d))
      _ = n * (e + d) := by simp
  refine (Nat.mul_le_mul_left _ htot).trans ?_
  rw [mul_add]
  exact Nat.add_le_add hbad (Nat.mul_le_mul_left _ (Nat.add_le_add out hgood))

open Classical in
/-- Markov: few points have a state that accepts more than a keys -/
theorem markov_out {P : Type*} [Fintype P] (f : P → ℕ) (a : ℕ) :
    (a + 1) * (univ.filter (fun p => a < f p)).card ≤ ∑ p, f p := by
  calc (a + 1) * (univ.filter (fun p => a < f p)).card
      = ∑ _p ∈ univ.filter (fun p => a < f p), (a + 1) := by simp [mul_comm]
    _ ≤ ∑ p ∈ univ.filter (fun p => a < f p), f p := sum_le_sum (fun p hp => (mem_filter.1 hp).2)
    _ ≤ ∑ p, f p := sum_le_sum_of_subset (filter_subset _ _)

#print axioms filter_count
#print axioms pairs_count
open Classical in
/-- Swap count with the rate: at most g points have a state longer than S bits,
and all points together accept at most H keys. -/
theorem swap_count_rate {n m a e d g H S : ℕ} {Om : Type*} [Fintype Om] (hmn : m ≤ n)
    (Acc : List Bool → Finset K)
    (A : (Fin n → K) × Om → List Bool) (B : Fin n → (Fin n → K) × Om → List Bool)
    (live : ∀ i, (univ.filter (fun p => p.1 i ∉ Acc (B i p))).card ≤ e)
    (priv : ∀ i, (univ.filter (fun p => p.1 i ∉ Acc (A p))).card ≤
      (univ.filter (fun p => p.1 i ∉ Acc (B i p))).card + d)
    (long : (univ.filter (fun p => S < (A p).length)).card ≤ g)
    (rate : ∑ p, (Acc (A p)).card ≤ H) :
    (n - m + 1) * (Fintype.card K ^ n * Fintype.card Om) ≤ n * (e + d) +
      (n - m + 1) * (g + H / (a + 1) + Fintype.card Om * (2 ^ (S + 1) *
        (n.choose m * (a ^ m * Fintype.card K ^ (n - m))))) := by
  have hS0 := card_le_card (filter_subset (fun s => (Acc s).card ≤ a) (shortBits S))
  have ha : ∀ s ∈ (shortBits S).filter (fun s => (Acc s).card ≤ a), (Acc s).card ≤ a :=
    fun s hs => (mem_filter.1 hs).2
  have hmk := markov_out (fun p => (Acc (A p)).card) a
  have hq : (univ.filter (fun p => a < (Acc (A p)).card)).card ≤ H / (a + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < a + 1), mul_comm]
    exact hmk.trans rate
  have hout : (univ.filter (fun p => A p ∉ (shortBits S).filter (fun s => (Acc s).card ≤ a))).card
      ≤ g + H / (a + 1) := by
    have hs : univ.filter (fun p => A p ∉ (shortBits S).filter (fun s => (Acc s).card ≤ a)) ⊆
        univ.filter (fun p => S < (A p).length) ∪ univ.filter (fun p => a < (Acc (A p)).card) := by
      intro p hp
      have h := (mem_filter.1 hp).2
      rw [mem_filter, mem_shortBits, not_and_or] at h
      rcases h with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by omega⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add long hq))
  have key := swap_count (c := g + H / (a + 1)) hmn Acc
    ((shortBits S).filter (fun s => (Acc s).card ≤ a)) A B ha live priv (by convert hout)
  exact key.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (hS0.trans (card_shortBits S)))) _)) _)

open Classical in
/-- The count in bits. There are 2^(b+1) u keys and T points, the rate is η = 2^-(b+1), g ≤ 1/8 and
n (ε + δ) ≤ (n - m + 1)/8. Then S + 3 ≥ b m - log₂ C(n, m). -/
theorem swap_count_bits {n m e d g S b u T : ℕ} {Om : Type*} [Fintype Om] [Nonempty Om] (hmn : m ≤ n)
    (hu : 0 < u) (hK : Fintype.card K = 2 ^ (b + 1) * u) (hT : T = Fintype.card K ^ n * Fintype.card Om)
    (Acc : List Bool → Finset K)
    (A : (Fin n → K) × Om → List Bool) (B : Fin n → (Fin n → K) × Om → List Bool)
    (live : ∀ i, (univ.filter (fun p => p.1 i ∉ Acc (B i p))).card ≤ e)
    (priv : ∀ i, (univ.filter (fun p => p.1 i ∉ Acc (A p))).card ≤
      (univ.filter (fun p => p.1 i ∉ Acc (B i p))).card + d)
    (long : (univ.filter (fun p => S < (A p).length)).card ≤ g)
    (rate : ∑ p, (Acc (A p)).card ≤ u * T)
    (hed : 8 * (n * (e + d)) ≤ (n - m + 1) * T) (hg : 8 * g ≤ T) :
    2 ^ (b * m) ≤ 2 ^ (S + 3) * n.choose m := by
  have key := swap_count_rate (a := 2 * u - 1) hmn Acc A B live priv long rate
  rw [← hT, show 2 * u - 1 + 1 = u * 2 by omega, Nat.mul_div_mul_left _ _ hu] at key
  generalize hX : Fintype.card Om * (2 ^ (S + 1) *
    (n.choose m * ((2 * u - 1) ^ m * Fintype.card K ^ (n - m)))) = X at key
  have h4 : T ≤ 4 * X := by
    have h1 : (n - m + 1) * (8 * (g + T / 2 + X)) ≤ (n - m + 1) * (5 * T + 8 * X) :=
      Nat.mul_le_mul_left _ (by omega)
    refine Nat.le_of_mul_le_mul_left (?_ : (n - m + 1) * T ≤ (n - m + 1) * (4 * X)) (by omega)
    generalize n - m + 1 = J at *
    nlinarith
  have hKp : 0 < Fintype.card K := by rw [hK]; positivity
  have hp : (2 * u - 1) ^ m ≤ (2 * u) ^ m := Nat.pow_le_pow_left (by omega) _
  have e1 : T = 2 ^ (b * m) * ((2 * u) ^ m * (Fintype.card K ^ (n - m) * Fintype.card Om)) := by
    have : Fintype.card K ^ n = Fintype.card K ^ m * Fintype.card K ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    rw [hT, this, show Fintype.card K ^ m = 2 ^ (b * m) * (2 * u) ^ m by
      rw [hK, pow_mul, ← mul_pow]; congr 1; ring]
    ring
  refine Nat.le_of_mul_le_mul_right
    (c := (2 * u) ^ m * (Fintype.card K ^ (n - m) * Fintype.card Om)) ?_
    (by have := Fintype.card_pos (α := Om); positivity)
  rw [← e1]
  calc T ≤ 4 * X := h4
    _ = 2 ^ (S + 3) * n.choose m * ((2 * u - 1) ^ m * (Fintype.card K ^ (n - m) * Fintype.card Om)) := by
        rw [← hX]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)

/-- the state lists the n keys of w bits each -/
def listState {n w : ℕ} (k : Fin n → Fin w → Bool) : List Bool :=
  List.ofFn fun t : Fin (n * w) => k (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- the reader accepts the n keys that the state lists -/
def listAcc (n w : ℕ) (s : List Bool) : Finset (Fin w → Bool) :=
  univ.image fun i : Fin n => fun j => s.getD (finProdFinEquiv (i, j) : Fin (n * w)) false

open Classical in
/-- For any n keys of w bits, the state that lists them, the same in all worlds, meets the hypotheses of
swap_count_rate with e = d = g = 0, S = n w and the rate n / 2^w. -/
theorem swap_count_instance (n w : ℕ) :
    (∀ i : Fin n, (univ.filter (fun p : (Fin n → Fin w → Bool) × Unit =>
      p.1 i ∉ listAcc n w (listState p.1))).card ≤ 0) ∧
    (univ.filter (fun p : (Fin n → Fin w → Bool) × Unit => n * w < (listState p.1).length)).card ≤ 0 ∧
    ∑ p : (Fin n → Fin w → Bool) × Unit, (listAcc n w (listState p.1)).card ≤
      n * (Fintype.card (Fin w → Bool) ^ n * Fintype.card Unit) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    refine fun p _ h => h (mem_image.2 ⟨i, mem_univ _, funext fun j => ?_⟩)
    rw [listState, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (Fin.isLt _)]
    simp only [Fin.eta, Equiv.symm_apply_apply, Option.getD_some]
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro p _ h
    simp [listState] at h
  · calc ∑ p : (Fin n → Fin w → Bool) × Unit, (listAcc n w (listState p.1)).card
        ≤ ∑ _p : (Fin n → Fin w → Bool) × Unit, n :=
          sum_le_sum (fun p _ => card_image_le.trans (by simp))
      _ = _ := by simp [mul_comm]

open Classical in
/-- The instance meets swap_count_bits with m = n at the rate η = 2^-(b+1), for n = 2^l keys of b + 1 + l bits.
The page's η = 2^-40 is b = 39. -/
example (b l : ℕ) :
    2 ^ (b * 2 ^ l) ≤ 2 ^ (2 ^ l * (b + 1 + l) + 3) * (2 ^ l).choose (2 ^ l) :=
  have h := swap_count_instance (2 ^ l) (b + 1 + l)
  swap_count_bits (K := Fin (b + 1 + l) → Bool) (Om := Unit) (e := 0) (d := 0) (g := 0) (u := 2 ^ l) le_rfl
    (by positivity) (by simp [pow_add]) rfl (listAcc _ _) (fun p => listState p.1) (fun _ p => listState p.1)
    (fun i => by convert h.1 i) (fun _ => Nat.le_add_right _ _) (by convert h.2.1) h.2.2 (by simp) (by simp)

#print axioms filter_bits
#print axioms swap_count
#print axioms markov_out
#print axioms swap_count_rate
#print axioms swap_count_bits
#print axioms swap_count_instance
end StorageCounting
