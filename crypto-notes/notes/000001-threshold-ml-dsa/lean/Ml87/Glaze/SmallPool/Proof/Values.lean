import Ml87.Glaze.SmallPool.Proof.Wired
-- At the constants of ML-DSA-87.
/-! # Lemma S1: the wires hold products of bits -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)
attribute [local irreducible] combIntegers shortComb

open Classical in
/-- The product of the bits of `z` in the set `A`. -/
def ind (z : ℕ → Bool) (A : ℕ) : Fp := if ∀ i, A.testBit i → z i then 1 else 0
theorem ind_or (z A B) : ind z (A ||| B) = ind z A * ind z B := by
  have : (∀ i, (A ||| B).testBit i → z i) ↔ (∀ i, A.testBit i → z i) ∧ ∀ i, B.testBit i → z i := by simp only [Nat.testBit_or, Bool.or_eq_true, or_imp, forall_and]
  unfold ind
  by_cases a : ∀ i, A.testBit i → z i
  swap; · rw [if_neg fun q => a (this.1 q).1, if_neg a, zero_mul]
  by_cases b : ∀ i, B.testBit i → z i
  · rw [if_pos (this.2 ⟨a, b⟩), if_pos a, if_pos b, mul_one]
  · rw [if_neg fun q => b (this.1 q).2, if_neg b, mul_zero]
theorem ind_iff {z A} {p : Prop} [Decidable p] (h : (∀ i, A.testBit i → z i) ↔ p) : ind z A = if p then 1 else 0 := by
  unfold ind; split_ifs <;> simp_all
theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem ind_sq (z A) : ind z A * ind z A = ind z A := by rw [← ind_or, Nat.or_self]
theorem ind_zero (z) : ind z 0 = 1 := if_pos (by simp)
theorem ind_pow (z i) : ind z (2 ^ i) = if z i then 1 else 0 := by
  simp only [ind, Nat.testBit_two_pow, decide_eq_true_eq, forall_eq']
theorem served_lt {n w x s j} (hs : s < depth n x) (hj : j < (gates n w x (s + 1)).length) : served n w x s + j < masks n w x :=
  (Nat.add_lt_add_left hj _).trans_le ((sum_range_succ ..).symm.trans_le (sum_le_sum_of_subset (range_mono hs)))
theorem mem_zipIdx {α : Type} {l : List α} {g j} (h : (g, j) ∈ l.zipIdx) : j < l.length ∧ l[j]? = some g := by
  have := List.mem_zipIdx_iff_getElem?.1 h
  exact ⟨(List.getElem?_eq_some_iff.1 this).1, this⟩
theorem two_inv : (2⁻¹ : Fp) * 2 = 1 := inv_mul_cancel₀ (by decide)
theorem four_inv : (4⁻¹ : Fp) = 2⁻¹ * 2⁻¹ := by rw [← mul_inv]; norm_num
variable {v : Atoms Fp} {r : Request} {x : Shape} {z : ℕ → Bool}
/-- On a true opening and an exact square a gate gives half of the squared sum less the squares. -/
theorem gate_value (ex : v.Exact r x) (op : v.Opened r x) {s u g j} (hs : s < depth r.n x) (h : (gates r.n r.w x (s + 1)).zipIdx.find? (·.1.out = u) = some (g, j)) :
    v.wires r x (s + 1) u = 2⁻¹ * (g.sum r (v.wires r x s) 1 ^ 2 - g.sum r (v.wires r x s) 2) := by
  obtain ⟨lt, e⟩ := mem_zipIdx (List.mem_of_find?_eq_some h)
  have t := congrArg (·[j]?) (op s hs)
  simp only [Atoms.opens, List.getElem?_map, List.getElem?_zipIdx, e, List.getElem?_range lt, Option.map_some, zero_add, Option.some.injEq] at t
  simp only [Atoms.wires, h, ex _ _ (.inl ⟨_, served_lt hs lt, rfl, rfl⟩), ← t, smul_eq_mul]
  ring
theorem bit_value (sg : v.Signs r z) {i} (hi : i < sources r.n r.w) : 2⁻¹ * (1 + v.sign i) = ind z (2 ^ i) := by
  rw [sg i hi, ind_pow]; split_ifs
  · rw [one_add_one_eq_two, two_inv]
  · simp
theorem known_value (born' : ∀ y ∈ born r.n r.w x, ∀ i ∈ y.2, i < sources r.n r.w) (ex : v.Exact r x) (sg : v.Signs r z) (op : v.Opened r x) :
    ∀ s ≤ depth r.n x, ∀ u A, known r.n r.w x s u = some A → v.wires r x s u = ind z A
  | 0, _, u, A, h => by
    unfold known knownOn at h; unfold Atoms.wires
    split at h <;> rename_i e <;> first | cases h | skip
    · rw [e, ind_zero]
    · rw [e]; exact bit_value sg (born' _ (mem_of_lookup e) _ (by simp))
    · rename_i i j
      have m := mem_of_lookup e
      rw [e, ind_or, ← bit_value sg (born' _ m i (by simp)), ← bit_value sg (born' _ m j (by simp))]
      simp only [ex _ _ (.inr ⟨u, i, j, m, rfl, rfl⟩), four_inv, Atoms.sign, smul_eq_mul]
      ring
  | s + 1, hs, u, A, h => by
    unfold known knownOn at h
    split at h <;> rename_i e
    · rename_i a b _ _
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      rw [gate_value ex op hs e, ind_or]
      simp only [Gate.sum, known_value born' ex sg op s (by omega) _ _ hB, known_value born' ex sg op s (by omega) _ _ hC]
      linear_combination 2⁻¹ * ind_sq z B + 2⁻¹ * ind_sq z C + ind z B * ind z C * two_inv
    · cases h
    · rw [Atoms.wires, e]; exact known_value born' ex sg op s (by omega) _ _ h
theorem wires_stay {M : Type} [AddCommGroup M] [Module Fp M] [One M] (v : Atoms M) {u s} : ∀ k, (∀ i < k, ∀ g ∈ gates r.n r.w x (s + i + 1), g.out ≠ u) → v.wires r x (s + k) u = v.wires r x s u
  | 0, _ => rfl
  | k + 1, h => by
    rw [← wires_stay v k fun i hi => h i (by omega), ← add_assoc, Atoms.wires, List.find?_eq_none.2 fun y hy => by simpa using h k (by omega) y.1 (List.fst_mem_of_mem_zipIdx hy)]

/-! ## The chain -/
/-- The leading ones of `len` bits from `a` on. -/
def lead (z : ℕ → Bool) (a len : ℕ) : ℕ := ((List.range len).takeWhile fun i => z (a + i)).length
theorem lt_lead (z a) : ∀ len i, i < lead z a len ↔ i < len ∧ ∀ j ≤ i, z (a + j) := by
  intro len
  induction len generalizing a with
  | zero => simp [lead]
  | succ len ih =>
    intro i
    rw [lead, List.range_succ_eq_map, List.takeWhile_cons]
    split_ifs with h
    · rw [List.length_cons, List.takeWhile_map, List.length_map]
      cases i with
      | zero => simpa using h
      | succ i =>
        have := ih (a + 1) i
        simp only [lead, add_assoc, add_comm 1] at this
        rw [Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff]
        refine this.trans (and_congr_right fun _ => ⟨fun q j hj => ?_, fun q j hj => q (j + 1) (by omega)⟩)
        cases j; exacts [h, q _ (by omega)]
    · simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_and]
      exact fun _ q => h (q 0 (Nat.zero_le _))
theorem lead_le (z a len) : lead z a len ≤ len := by
  by_contra! h; exact lt_irrefl _ ((lt_lead z a len len).1 h).1
theorem ind_prefix (z a) {len i} (hi : i < len) : ind z ((2 ^ (i + 1) - 1) <<< a) = if i < lead z a len then 1 else 0 := by
  refine ind_iff ?_
  simp only [lt_lead, hi, true_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  exact ⟨fun q j hj => q _ ⟨by omega, by omega⟩, fun q j hj => by have := q (j - a) (by omega); rwa [Nat.add_sub_cancel' hj.1] at this⟩
theorem sum_lead {len K : ℕ} (hK : K ≤ len) (f : ℕ → Fp) : ∑ i ∈ range len, f i * (if i < K then 1 else 0) = ∑ i ∈ range K, f i := by
  rw [← sum_subset (range_mono hK) fun i _ hi => by rw [if_neg (by simpa using hi), mul_zero]]
  exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi), mul_one]
theorem upper_value {c : Wire → Fp} (hn : 2 ≤ r.n) (h : ∀ i < r.n - half r.n, c (entry (half r.n + i)) = ind z ((2 ^ (i + 1) - 1) <<< half r.n)) (e : ℕ) :
    upper r c (e + 1) = gamma r (lead z (half r.n) (r.n - half r.n)) ^ (e + 1) := by
  rw [upper, sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi), ind_prefix z _ (mem_range.1 hi), smul_eq_mul], sum_lead (lead_le ..), sum_range_sub fun i => gamma r i ^ (e + 1),
    show gamma r 0 = 0 by rw [gamma, if_neg (by unfold half; omega)]; simp]
  simp

/-! ## The comb -/
/-- The number with `m` bits from `a` on. -/
def digits (z : ℕ → Bool) (a m : ℕ) : ℕ := ∑ e ∈ range m, if z (a + e) then 2 ^ e else 0
theorem digits_lt (z a m) : digits z a m < 2 ^ m := by
  induction m with
  | zero => simp [digits]
  | succ m ih => rw [digits, sum_range_succ, pow_succ]; unfold digits at ih; split_ifs <;> omega
theorem testBit_digits (z a m i) : (digits z a m).testBit i = (decide (i < m) && z (a + i)) := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    rw [digits, sum_range_succ, ← digits]
    have lt := digits_lt z a m
    rcases lt_trichotomy i m with h | rfl | h
    · split_ifs
      · rw [add_comm, Nat.testBit_two_pow_add_gt h, ih]; simp [h, h.le, Nat.lt_succ_iff]
      · rw [add_zero, ih]; simp [h, h.le, Nat.lt_succ_iff]
    · split_ifs with q
      · rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt lt]; simp [q]
      · rw [add_zero, Nat.testBit_eq_false_of_lt lt]; simp [q]
    · have : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right two_pos h
      rw [Nat.testBit_eq_false_of_lt (by rw [pow_succ] at this; split_ifs <;> omega)]; simp; omega
theorem ind_shift (z a) {m S} (hS : S < 2 ^ m) : ind z (S <<< a) = if S &&& digits z a m = S then 1 else 0 := by
  refine ind_iff ?_
  have low {i} (h : S.testBit i) : i < m := by
    by_contra! q; rw [Nat.testBit_eq_false_of_lt (hS.trans_le (Nat.pow_le_pow_right two_pos q))] at h; cases h
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  refine ⟨fun q => Nat.eq_of_testBit_eq fun i => ?_, fun q j hj => ?_⟩
  · rw [Nat.testBit_and, testBit_digits]
    cases e : S.testBit i
    · rfl
    · simp [low e, q (a + i) ⟨by omega, by simpa using e⟩]
  · have := congrArg (·.testBit (j - a)) q
    simp only [Nat.testBit_and, testBit_digits, hj.2, Bool.true_and, Bool.and_eq_true, Nat.add_sub_cancel' hj.1] at this
    exact this.2
/-- Möbius inversion on three and four bits. -/
theorem moebius {m} (hm : m ∈ [3, 4]) (f : ℕ → Fp) {y} (hy : y < 2 ^ m) : ∑ S ∈ range (2 ^ m), hat m f S * (if S &&& y = S then 1 else 0) = f y := by
  have key : ∀ m ∈ [3, 4], ∀ y ∈ range (2 ^ m), ∀ T ∈ range (2 ^ m), (∑ S ∈ range (2 ^ m), if T &&& S = T ∧ S &&& y = S then
      (-1 : ℤ) ^ #{i ∈ range m | S.testBit i ∧ ¬ T.testBit i} else 0) = if T = y then 1 else 0 := by decide +kernel
  simp only [hat, sum_filter, sum_mul]
  rw [sum_comm, sum_congr rfl fun T hT => show _ = (if T = y then 1 else 0) * f T from ?_]
  · simp [hy]
  have := congrArg (Int.cast : ℤ → Fp) (key m hm y (mem_range.2 hy) T hT)
  push_cast at this
  rw [← this, sum_mul]
  exact sum_congr rfl fun S _ => by split_ifs <;> simp_all
theorem form_value {c : Wire → Fp} (h : ∀ S < 2 ^ (3 + r.w.toNat), c (high S) = ind z (S <<< (r.n + 3))) (I e : ℕ) :
    form r c I e = hat 3 (fun l => comb r.w (l + 8 * digits z (r.n + 3) (3 + r.w.toNat))) I ^ e := by
  rw [form, sum_congr rfl fun S hS => by rw [h S (mem_range.1 hS), ind_shift z _ (mem_range.1 hS), smul_eq_mul]]
  exact moebius (by cases r.w <;> simp) _ (digits_lt ..)

/-- **Lemma S1.** -/
theorem values : Values := fun r x v z h₁ h₂ h ex sg op => by
  obtain ⟨born', ha, hb, lower, last, up, hi, lo, once, join, term⟩ := wired r.w h₁ h₂ h
  have kn := known_value born' ex sg op
  set a := joinRound r.n x - 1; set b := 2 - (x.l && x.h).toNat; set R := depth r.n x; set H := half r.n
  have stay (u s) (hs : s < R) (q : ∀ s' < R, ∀ g ∈ gates r.n r.w x (s' + 1), g.out = u → s' = s) : v.wires r x R u = v.wires r x (s + 1) u := by
    rw [← wires_stay v (s := s + 1) (R - (s + 1)) fun i hi g hg e => by have := q (s + 1 + i) (by omega) g hg e; omega, Nat.add_sub_cancel' hs]
  have found {s u} (q : (placeIn r.n r.w x (s + 1) u).isSome) : ∃ g j, (gates r.n r.w x (s + 1)).zipIdx.find? (·.1.out = u) = some (g, j) ∧ g ∈ gates r.n r.w x (s + 1) ∧ g.out = u := by
    obtain ⟨⟨g, j⟩, e⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans q)
    exact ⟨g, j, e, List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some e), by simpa using List.find?_some e⟩
  have H0 : 0 < H ∧ H < r.n := by simp only [H, half]; omega
  have pre {i} (hi : i < r.n) : ind z (2 ^ (i + 1) - 1) = if i < lead z 0 r.n then 1 else 0 := ind_prefix z 0 hi
  have ej : v.wires r x R .join = (if H - 1 < lead z 0 r.n then 1 else 0) * gamma r (lead z H (r.n - H)) := by
    obtain ⟨g, j, e, m, o⟩ := found join
    obtain rfl : g = .join := by have := ((once a ha g m).1 o).2; cases g <;> first | rfl | cases this
    have u := upper_value (c := v.wires r x a) (z := z) (by omega) fun i hi => kn a ha.le _ _ (up i hi)
    rw [stay _ a ha fun s hs g hg o => ((once s hs g hg).1 o).1, gate_value ex op ha e]
    rw [Gate.sum, Gate.sum, show upper _ _ 1 = _ from u 0, show upper _ _ 2 = _ from u 1, kn a ha.le _ _ last]
    simp only [← pre (show H - 1 < r.n by omega), show H - 1 + 1 = H by omega]
    linear_combination 2⁻¹ * ind_sq z (2 ^ H - 1) + ind z (2 ^ H - 1) * gamma r (lead z H (r.n - H)) * two_inv
  have et (I) (hI : I ∈ Icc 1 7) : v.wires r x R (.term I) = hat 3 (fun l => comb r.w (l + 8 * digits z (r.n + 3) (3 + r.w.toNat))) I * if I &&& digits z r.n 3 = I then 1 else 0 := by
    have I8 : I < 8 := by have := (mem_Icc.1 hI).2; omega
    obtain ⟨g, j, e, m, o⟩ := found (term I hI)
    obtain rfl : g = .term I := by have := ((once b hb g m).2 I I8 o).2; cases g <;> first | (cases this; done) | (cases o; rfl)
    have f := form_value (c := v.wires r x b) (z := z) (fun S hS => kn b hb.le _ _ (hi S hS).2) I
    rw [stay _ b hb fun s hs g hg o => ((once s hs g hg).2 I I8 o).1, gate_value ex op hb e, ← ind_shift z _ (m := 3) I8]
    simp only [Gate.sum, f, kn b hb.le _ _ (lo I I8)]
    linear_combination 2⁻¹ * ind_sq z (I <<< r.n) + ind z (I <<< r.n) * hat 3 (fun l => comb r.w (l + 8 * digits z (r.n + 3) (3 + r.w.toNat))) I * two_inv
  have cb := moebius (m := 3) (by simp) (fun l => comb r.w (l + 8 * digits z (r.n + 3) (3 + r.w.toNat))) (digits_lt z r.n 3)
  rw [show range (2 ^ 3) = insert 0 (Icc 1 7) by decide, sum_insert (by decide), Nat.zero_and, if_pos rfl, mul_one] at cb
  have J : ∑ e ∈ range (6 + r.w.toNat), (if z (r.n + e) then 2 ^ e else 0) = digits z r.n 3 + 8 * digits z (r.n + 3) (3 + r.w.toNat) := by
    rw [show 6 + r.w.toNat = 3 + (3 + r.w.toNat) by omega, sum_range_add, digits, digits, mul_sum]
    exact congrArg _ (sum_congr rfl fun e _ => by rw [add_assoc, pow_add]; split_ifs <;> simp)
  have K : lead z 0 r.n = ((List.range r.n).takeWhile z).length := by simp only [lead, zero_add]
  have chain : ln2 * ∑ i ∈ range H, (if i < lead z 0 r.n then (1 : Fp) else 0) + (if H - 1 < lead z 0 r.n then 1 else 0) * gamma r (lead z H (r.n - H)) =
      if lead z 0 r.n < r.n then lead z 0 r.n * ln2 else r.far := by
    have le := lead_le z 0 r.n
    by_cases c : H - 1 < lead z 0 r.n
    · have split : lead z H (r.n - H) = lead z 0 r.n - H := by
        refine eq_of_forall_lt_iff fun i => ?_
        have all := ((lt_lead ..).1 c).2
        rw [lt_lead, Nat.lt_sub_iff_add_lt', Nat.lt_sub_iff_add_lt', lt_lead]
        refine and_congr_right fun _ => ⟨fun q j hj => ?_, fun q j hj => by simpa using q (H + j) (by omega)⟩
        by_cases d : j < H
        · exact all j (by omega)
        · have := q (j - H) (by omega); rwa [Nat.add_sub_cancel' (by omega), ← zero_add j] at this
      rw [sum_congr rfl fun i hi => if_pos (by have := mem_range.1 hi; omega), if_pos c, split, gamma]
      split_ifs with p q q <;> first | omega | skip
      · simp; ring
      · rw [Nat.cast_sub (by omega)]; simp; ring
    · have := sum_lead (len := H) (K := lead z 0 r.n) (by omega) fun _ => 1
      simp only [one_mul] at this
      rw [this, if_neg c, if_pos (by omega)]; simp; ring
  simp only [Atoms.E, coin, smul_eq_mul, ← K, J, ← cb, ← chain]
  rw [ej, form_value (z := z) (fun S hS => kn R le_rfl _ _ (hi S hS).1), sum_congr rfl et, pow_one, add_assoc,
    sum_congr rfl fun i hi => (kn R le_rfl _ _ (lower i (mem_range.1 hi))).trans (pre (by have := mem_range.1 hi; omega))]

end Glaze.Game.Joined.OnEngine.Squares
