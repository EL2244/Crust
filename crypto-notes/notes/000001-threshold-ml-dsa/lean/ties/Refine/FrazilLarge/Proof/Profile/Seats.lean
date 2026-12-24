import Refine.FrazilLarge.Proof.Profile.Rows
/-! Sizes, ranks, pieces, panels, sets and folds of a seated profile. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Members and ranks, for any profile -/
section
variable {p : Profile}
@[simp] theorem length_membersOf (p : Profile) : (membersOf p).length = p.terms.n.val := by simp [membersOf]
theorem getElem_membersOf {i : ℕ} (h : i < (membersOf p).length) : (membersOf p)[i] = numberAt p.terms i := by simp [membersOf]
theorem getD_membersOf {i : ℕ} (h : i < p.terms.n.val) : (membersOf p).getD i 0 = numberAt p.terms i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), getElem_membersOf]
theorem mem_membersOf {j : ℕ} : j ∈ membersOf p ↔ ∃ i < p.terms.n.val, numberAt p.terms i = j := by simp [membersOf]
theorem rankOf_none {j : ℕ} : rankOf p j = none ↔ j ∉ membersOf p := by
  simp only [rankOf, List.findIdx?_eq_none_iff, decide_eq_false_iff_not]
  exact ⟨fun h c => h j c rfl, fun h x hx e => h (e ▸ hx)⟩
theorem rankOf_isSome {j : ℕ} : (rankOf p j).isSome ↔ j ∈ membersOf p := by
  rw [← not_iff_not, ← rankOf_none]; simp
theorem rankOf_some {j i : ℕ} (h : rankOf p j = some i) : i < p.terms.n.val ∧ numberAt p.terms i = j := by
  obtain ⟨hi, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨by simpa using hi, by simpa [getElem_membersOf] using e⟩
theorem places_le (a : ℕ) : 1280 ≤ places a ∧ places a ≤ 1536 := by unfold places; split <;> omega
@[simp] theorem cut_zero (p : Profile) (a : ℕ) : cut p a 0 = 0 := by simp [cut]
theorem cut_mono (p : Profile) (a : ℕ) {i j : ℕ} (h : i ≤ j) : cut p a i ≤ cut p a j := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
theorem cut_le (p : Profile) (a : ℕ) {i : ℕ} (h : i ≤ p.terms.n.val) : cut p a i ≤ places a :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h)
@[simp] theorem length_panel (p : Profile) (a first : ℕ) : (panel p a first).length = panelSize p a := by simp [panel]
theorem foldOf_pow (p : Profile) (o : Order) : ∃ s ≤ 4, foldOf p o = 2 ^ s := by
  unfold foldOf
  split
  · exact ⟨_, Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega)), rfl⟩
  · exact ⟨0, by omega, rfl⟩
theorem foldOf_cases (p : Profile) (o : Order) : foldOf p o = 1 ∨ foldOf p o = 2 ∨ foldOf p o = 4 ∨ foldOf p o = 8 ∨ foldOf p o = 16 := by
  obtain ⟨s, hs, e⟩ := foldOf_pow p o
  interval_cases s <;> simp [e]
/-- A fold above 1 leaves room for all attempts in one set. -/
theorem foldOf_room (p : Profile) (o : Order) (h : foldOf p o ≠ 1) : Attempts o ∧ foldOf p o * o.count.val ≤ valuesOf p := by
  unfold foldOf at h ⊢
  split at h
  · rename_i c
    rw [if_pos c]
    have l := Nat.pow_log_le_self 2 (show max 1 (min 16 (valuesOf p / o.count.val)) ≠ 0 by omega)
    have : 0 < 2 ^ Nat.log 2 (max 1 (min 16 (valuesOf p / o.count.val))) := by positivity
    exact ⟨c, (Nat.le_div_iff_mul_le c.2).1 (by omega)⟩
  · exact absurd rfl h
theorem mem_setOf {b : Bytes} {j : ℕ} : j ∈ setOf b ↔ j < 8 * b.length ∧ (number b).testBit j := by simp [setOf]
theorem setOf_rising (b : Bytes) : Rising (8 * b.length) (setOf b) :=
  ⟨List.pairwise_lt_range.filter _, fun _ h => (mem_setOf.1 h).1⟩
theorem signersOf_some {b : Bytes} {S : List ℕ} (h : signersOf p b = some S) :
    S = setOf b ∧ b.length = setLength p ∧ S.length = p.t.val ∧ Rising p.terms.n.val S := by
  unfold signersOf at h
  split at h
  · rename_i c
    obtain rfl := Option.some.inj h
    exact ⟨rfl, c.1, c.2.1, (setOf_rising b).1, c.2.2⟩
  · cases h
@[simp] theorem length_setBytes (p : Profile) (m : List ℕ) : (setBytes p m).length = setLength p := by simp [setBytes]
@[simp] theorem length_profileBytes (p : Profile) : (profileBytes p).length = 5 := by simp [profileBytes]
@[simp] theorem length_orderBytes (o : Order) : (orderBytes o).length = 4 := by simp [orderBytes]
theorem Bounded.count_le {o : Order} (h : Bounded o) : o.count.val ≤ 576 ∧ (o.kits = false → o.count.val ≤ 144) := by
  have := h.2.1
  cases c : o.kits <;> simp only [c] at this <;> simp at this ⊢ <;> omega
theorem Bounded.cases {o : Order} (h : Bounded o) : Attempts o ∨ Loads o ∨ o.kits = true ∧ 1 ≤ o.count.val ∧ o.short = false := by
  obtain ⟨h1, -, h3⟩ := h
  cases c : o.kits
  · rcases h1 with h1 | h1
    exacts [.inl ⟨c, h1⟩, .inr (.inl h1)]
  · rcases h1 with h1 | h1
    · exact .inr (.inr ⟨rfl, h1, by simpa [c] using h3⟩)
    · simp [Loads, c] at h1
end

namespace Seated
variable {p : Profile} (h : Seated p)
include h
theorem valid : Valid p.terms := let ⟨_, hk, hp⟩ := h; hp.valid hk
/-- All sizes at once, for omega. -/
theorem sizes : 5 ≤ p.terms.n.val ∧ p.terms.n.val ≤ 100 ∧ 2 ≤ p.terms.f.val ∧ p.terms.f.val ≤ 33 ∧ 1 ≤ p.terms.slots.val ∧
    p.terms.slots.val ≤ p.terms.base.val ∧ p.terms.base.val ≤ 17 ∧ 2 * (p.terms.f.val + p.terms.slots.val - 1) < p.terms.n.val ∧
    p.terms.f.val < p.t.val ∧ p.t.val ≤ 100 := by
  obtain ⟨k, hk, hp⟩ := h
  have s := hk.sizes
  have t := hk.signers
  have v := (hp.valid hk).majority
  have := hp.n_le hk
  have := hp.slots_le hk
  have := congrArg UScalar.val hk.base
  obtain ⟨e1, -, -, -, -, -, e2, e3⟩ := hp.same
  simp only [deg, e1, e2, e3] at v ⊢
  omega
theorem digits : p.digits.val = 12 ∨ p.digits.val = 13 := let ⟨_, hk, hp⟩ := h; hp.same.2.1 ▸ hk.digits
theorem few (c : p.few = true) : p.absent = true := by
  obtain ⟨k, hk, hp⟩ := h
  rw [hp.same.2.2.2.2.1]
  exact (hk.few (hp.same.2.2.2.2.2.1 ▸ c)).1
theorem signers (c : p.few = false) : deg p.terms < p.t.val ∧ 2 * p.terms.f.val < p.t.val ∧ p.t.val ≤ p.terms.n.val := by
  obtain ⟨k, hk, hp⟩ := h
  obtain ⟨e1, -, -, -, -, e, e2, -⟩ := hp.same
  have := hk.signers.2.2 (e ▸ c)
  have := hp.signers hk (e ▸ c)
  have := hp.slots_le hk
  simp only [deg, e1, e2] at *
  omega
theorem panels {a : ℕ} (ha : a < 2) : p.terms.f.val < panelSize p a ∧ panelSize p a ≤ p.terms.n.val ∧ deg p.terms < panelSize p a := by
  have s := h.sizes
  obtain ⟨k, hk, hp⟩ := h
  have := hk.panels ha
  have := hp.slots_le hk
  rw [hp.panel hk ha]
  simp only [deg, hp.same.2.2.2.2.2.2.1] at *
  omega
theorem deg_lt : 2 * deg p.terms < p.terms.n.val := h.valid.majority
theorem values : 4 ≤ valuesOf p ∧ valuesOf p ≤ 68 := by have := h.sizes; unfold valuesOf; omega
theorem turns_pow : ∃ s ≤ 4, turnsOf p = 2 ^ s :=
  ⟨_, Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by have := h.sizes; omega) (by have := h.sizes; omega)), rfl⟩
theorem turns_cases : turnsOf p = 1 ∨ turnsOf p = 2 ∨ turnsOf p = 4 ∨ turnsOf p = 8 ∨ turnsOf p = 16 := by
  obtain ⟨s, hs, e⟩ := h.turns_pow
  interval_cases s <;> simp [e]
theorem turns_le : 1 ≤ turnsOf p ∧ turnsOf p ≤ p.terms.slots.val ∧ p.terms.slots.val < 2 * turnsOf p ∧ turnsOf p ≤ 16 := by
  have s := h.sizes
  have := Nat.lt_pow_succ_log_self (b := 2) (by omega) p.terms.slots.val
  have := h.turns_cases
  refine ⟨by omega, Nat.pow_log_le_self 2 (by omega), by unfold turnsOf; omega, by omega⟩
theorem turns_dvd : turnsOf p ∣ 256 := by rcases h.turns_cases with e | e | e | e | e <;> rw [e] <;> norm_num
theorem bundles_cases : turnsOf p = 1 ∧ bundles p = 1280 ∨ turnsOf p = 2 ∧ bundles p = 640 ∨ turnsOf p = 4 ∧ bundles p = 320 ∨
    turnsOf p = 8 ∧ bundles p = 160 ∨ turnsOf p = 16 ∧ bundles p = 80 := by
  rcases h.turns_cases with e | e | e | e | e <;> simp [bundles, e]
theorem bundles_mul : bundles p * turnsOf p = 1280 := by rcases h.bundles_cases with e | e | e | e | e <;> rw [e.1, e.2]
theorem bundles_le : 80 ≤ bundles p ∧ bundles p ≤ 1280 ∧ 8 ∣ bundles p := by have := h.bundles_cases; omega
theorem setLength_le : 1 ≤ setLength p ∧ setLength p ≤ 13 ∧ p.terms.n.val ≤ 8 * setLength p := by
  have := h.sizes; unfold setLength upTo; omega
theorem rising : Rising 100 (membersOf p) :=
  let ⟨_, hk, hp⟩ := h; ⟨(hp.rising hk).1, fun _ hj => (hp.member_lt hk hj).trans_le hk.sizes.2.1⟩
theorem nodup : (membersOf p).Nodup := h.rising.1.imp Nat.ne_of_lt
theorem number_lt {i : ℕ} (hi : i < p.terms.n.val) : numberAt p.terms i < 100 := h.rising.2 _ (mem_membersOf.2 ⟨i, hi, rfl⟩)
theorem number_mono {i j : ℕ} (hi : i < j) (hj : j < p.terms.n.val) : numberAt p.terms i < numberAt p.terms j := by
  rw [← getD_membersOf hj, ← getD_membersOf (hi.trans hj)]
  exact rising_getD h.rising hi (by simpa using hj)
theorem number_inj {i j : ℕ} (hi : i < p.terms.n.val) (hj : j < p.terms.n.val) (e : numberAt p.terms i = numberAt p.terms j) : i = j := by
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := h.number_mono c hj; omega
  · exact c
  · have := h.number_mono c hi; omega
/-- The premise of Terms.point. -/
theorem point_lt {i : ℕ} (hi : i < p.terms.n.val) : p.terms.base.val + numberAt p.terms i < 256 := by
  have := h.number_lt hi; have := h.sizes; omega
theorem rankOf_iff {j i : ℕ} : rankOf p j = some i ↔ i < p.terms.n.val ∧ numberAt p.terms i = j := by
  refine ⟨rankOf_some, fun ⟨hi, e⟩ => ?_⟩
  obtain ⟨i', e'⟩ := Option.isSome_iff_exists.1 (rankOf_isSome.2 (mem_membersOf.2 ⟨i, hi, e⟩))
  rw [e', h.number_inj (rankOf_some e').1 hi ((rankOf_some e').2.trans e.symm)]
theorem rankOf_number {i : ℕ} (hi : i < p.terms.n.val) : rankOf p (numberAt p.terms i) = some i := h.rankOf_iff.2 ⟨hi, rfl⟩
theorem cut_last (a : ℕ) : cut p a p.terms.n.val = places a := Nat.mul_div_cancel _ (by have := h.sizes; omega)
theorem panel_lt {a first j : ℕ} (hj : j ∈ panel p a first) : j < p.terms.n.val := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
  exact Nat.mod_lt _ (by have := h.sizes; omega)
theorem mem_panel {a first j : ℕ} (ha : a < 2) (hj : j < p.terms.n.val) :
    j ∈ panel p a first ↔ (j + p.terms.n.val - first % p.terms.n.val) % p.terms.n.val < panelSize p a := by
  have s := (h.panels ha).2.1
  simp only [panel, List.mem_map, List.mem_range]
  generalize p.terms.n.val = n at *
  have l : first % n < n := Nat.mod_lt _ (by omega)
  have key : ∀ i < n, ((first + i) % n = j ↔ (j + n - first % n) % n = i) := fun i hi => by
    rw [← Nat.mod_add_mod]
    generalize first % n = r at *
    have m : ∀ x < 2 * n, x % n = if x < n then x else x - n := fun x hx => by
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [m _ (by omega), m _ (by omega)]
    split <;> split <;> omega
  exact ⟨fun ⟨i, hi, e⟩ => (key i (by omega)).1 e ▸ hi, fun c => ⟨_, c, (key _ (by omega)).2 rfl⟩⟩
theorem panel_nodup {a : ℕ} (ha : a < 2) (first : ℕ) : (panel p a first).Nodup := by
  have s := (h.panels ha).2.1
  refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  exact (Nat.ModEq.add_left_cancel' first e).eq_of_lt_of_lt (by omega) (by omega)
theorem sets_room (o : Order) : o.count.val ≤ setsOf p o * valuesOf p ∧ setsOf p o * valuesOf p < o.count.val + valuesOf p := by
  have v := h.values
  unfold setsOf upTo
  have := Nat.div_add_mod (o.count.val + valuesOf p - 1) (valuesOf p)
  have := Nat.mod_lt (o.count.val + valuesOf p - 1) (show 0 < valuesOf p by omega)
  rw [Nat.mul_comm]
  omega
theorem sets_le {o : Order} (ho : Bounded o) : setsOf p o ≤ 144 := by
  have v := h.values
  have := h.sets_room o
  have := ho.count_le.1
  by_contra c
  have := Nat.mul_le_mul_right (valuesOf p) (show 145 ≤ setsOf p o by omega)
  omega
theorem sets_one {o : Order} (c : foldOf p o ≠ 1) : setsOf p o = 1 := by
  obtain ⟨a, r⟩ := foldOf_room p o c
  have := h.sets_room o
  have := foldOf_cases p o
  have := a.2
  have : o.count.val ≤ valuesOf p := le_trans (Nat.le_mul_of_pos_left _ (by omega)) r
  by_contra d
  rcases Nat.lt_or_gt_of_ne d with d | d
  · obtain e : setsOf p o = 0 := by omega
    simp [e] at *; omega
  · have := Nat.mul_le_mul_right (valuesOf p) (show 2 ≤ setsOf p o by omega)
    omega
end Seated

theorem Listed.rankOf {k : Profile} (h : Listed k) (j : ℕ) : rankOf k j = if j < k.terms.n.val then some j else none := by
  split
  · exact h.seated.rankOf_iff.2 ⟨‹_›, h.number (by have := h.sizes; omega)⟩
  · exact rankOf_none.2 (by rw [h.members, List.mem_range]; assumption)
section
variable (k : Profile) (slots : ℕ)
theorem onSlots_same : (onSlots k slots).t = k.t ∧ (onSlots k slots).panels = k.panels ∧ (onSlots k slots).terms.f = k.terms.f :=
  ⟨rfl, rfl, among_f _⟩
variable {k slots} (h : Listed k) (h1 : 1 ≤ slots) (h2 : slots ≤ k.terms.slots.val)
include h h1 h2
theorem onSlots_n : (onSlots k slots).terms.n.val = k.terms.n.val := by rw [← h.partOf_all, (h.admitted h1 h2).n_eq h, List.length_range]
theorem onSlots_slots : (onSlots k slots).terms.slots.val = slots := by rw [← h.partOf_all, (h.admitted h1 h2).slots_eq h]
theorem onSlots_members : membersOf (onSlots k slots) = List.range k.terms.n.val := by rw [← h.partOf_all, (h.admitted h1 h2).members h]
theorem onSlots_number {j : ℕ} (hj : j < k.terms.n.val) : numberAt (onSlots k slots).terms j = j := by
  rw [← getD_membersOf (onSlots_n h h1 h2 ▸ hj), onSlots_members h h1 h2, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_range]
end

end Refine.FrazilLarge
