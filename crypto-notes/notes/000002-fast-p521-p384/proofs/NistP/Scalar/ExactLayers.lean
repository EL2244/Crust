import NistP.Scalar.ExactList
import NistP.Scalar.CoinsThm

/-!
# Layers: the test for numbers with given high bits is exact
-/
namespace NistP.Sched

theorem and_eq_zero_iff {a b : ℕ} :
    a &&& b = 0 ↔ ∀ v, a.testBit v = true → b.testBit v = true → False := by
  constructor
  · intro h v h1 h2
    have := congrArg (·.testBit v) h
    simp [h1, h2] at this
  · intro h
    apply Nat.eq_of_testBit_eq; intro v
    have := h v
    rw [Nat.testBit_and, Nat.zero_testBit]
    revert this
    cases a.testBit v <;> cases b.testBit v <;> simp

theorem xor_and_eq_sub (m y : ℕ) : m ^^^ (y &&& m) = m - (y &&& m) := by
  have h : (m ^^^ (y &&& m)) &&& (y &&& m) = 0 := by
    rw [and_eq_zero_iff]; intro v
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases m.testBit v <;> cases y.testBit v <;> simp
  have := xor_eq_add_of_and_eq_zero h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  omega

/-- The bits of `x` that the layers read. -/
def bitsL : List Layer → ℕ
  | [] => 0
  | l :: ls => l.m <<< l.s ||| bitsL ls

/-- The factors are powers of two, and no bit of `x` is read twice. -/
def Good : List Layer → Prop
  | [] => True
  | l :: ls => (∃ t, l.a = 2 ^ t) ∧ l.m <<< l.s &&& bitsL ls = 0 ∧ Good ls

def parts (x : ℕ) (ls : List Layer) : ℕ := (ls.map (·.part x)).sum
def coins (ls : List Layer) : List ℕ := ls.map fun l => l.a * l.m

@[simp] theorem parts_nil (x) : parts x [] = 0 := rfl
@[simp] theorem parts_cons (x l ls) : parts x (l :: ls) = l.part x + parts x ls := by simp [parts]
@[simp] theorem coins_nil : coins [] = [] := rfl
@[simp] theorem coins_cons (l ls) : coins (l :: ls) = l.a * l.m :: coins ls := rfl

theorem Layer.part_eq (l : Layer) (x : ℕ) : l.part x =
    l.a * if l.neg then l.m ^^^ (x >>> l.s &&& l.m) else x >>> l.s &&& l.m := by
  simp [Layer.part]

theorem shift_and_congr {x y s m : ℕ}
    (h : ∀ v, (m <<< s).testBit v = true → x.testBit v = y.testBit v) : x >>> s &&& m = y >>> s &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  have := h (s + i)
  simp only [Nat.testBit_shiftLeft, ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and,
    Nat.add_sub_cancel_left] at this
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases hm : m.testBit i
  · simp
  · simp [this hm]

theorem parts_congr {x y : ℕ} {ls : List Layer}
    (h : ∀ v, (bitsL ls).testBit v = true → x.testBit v = y.testBit v) : parts x ls = parts y ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [bitsL, Nat.testBit_or, Bool.or_eq_true] at h
    rw [parts_cons, parts_cons, ih fun v hv => h v (.inr hv), l.part_eq, l.part_eq,
      shift_and_congr fun v hv => h v (.inl hv)]

theorem pow_mul_and (t a b : ℕ) : 2 ^ t * a &&& 2 ^ t * b = 2 ^ t * (a &&& b) := by
  rw [and_pow_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]

theorem sumOfParts_parts {ls : List Layer} (h : Good ls) (x : ℕ) : SumOfParts (coins ls) (parts x ls) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨⟨t, ht⟩, -, h⟩ := h
    refine ⟨l.part x, _, ?_, ih h, parts_cons ..⟩
    change _ &&& l.a * l.m = _
    rw [l.part_eq, ht, pow_mul_and]
    congr 1
    rw [and_eq_left_iff]; intro v
    split <;> simp only [Nat.testBit_xor, Nat.testBit_and] <;> cases l.m.testBit v <;> simp

theorem exists_of_sumOfParts {ls : List Layer} (h : Good ls) {N : ℕ} (hN : SumOfParts (coins ls) N) :
    ∃ z, z &&& bitsL ls = z ∧ parts z ls = N := by
  induction ls generalizing N with
  | nil => exact ⟨0, rfl, hN.symm⟩
  | cons l ls ih =>
    obtain ⟨⟨t, ht⟩, hd, h⟩ := h
    obtain ⟨X, M, h1, h2, rfl⟩ := hN
    obtain ⟨z, h3, rfl⟩ := ih h h2
    change _ &&& l.a * l.m = _ at h1
    rw [ht, and_pow_mul] at h1
    generalize X >>> t = Y at h1
    subst h1
    rw [and_eq_left_iff] at h3
    rw [and_eq_zero_iff] at hd
    obtain ⟨W, hW, hW'⟩ : ∃ W, W &&& l.m = W ∧
        (if l.neg then l.m ^^^ W else W) = Y &&& l.m := by
      cases l.neg
      · exact ⟨Y &&& l.m, by rw [Nat.and_assoc, Nat.and_self], rfl⟩
      · refine ⟨l.m ^^^ (Y &&& l.m), ?_, by simp⟩
        rw [Nat.and_xor_distrib_right, Nat.and_assoc, Nat.and_self]
    have hW2 := and_eq_left_iff.1 hW
    have sub : ∀ v, (W <<< l.s).testBit v = true → (l.m <<< l.s).testBit v = true := fun v => by
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true]
      exact fun h => ⟨h.1, hW2 _ h.2⟩
    refine ⟨W <<< l.s ||| z, ?_, ?_⟩
    · rw [and_eq_left_iff]; intro v
      simp only [bitsL, Nat.testBit_or, Bool.or_eq_true]
      exact Or.imp (sub v) (h3 v)
    · rw [parts_cons, parts_congr (y := z), l.part_eq, shift_and_congr (y := W <<< l.s),
        Nat.shiftLeft_shiftRight, hW, hW', ht]
      · intro v hv
        have : z.testBit v = false := by
          by_contra hz; exact hd v hv (h3 v (by simpa using hz))
        simp [Nat.testBit_or, this]
      · intro v hv
        have : (W <<< l.s).testBit v = false := by
          by_contra hz; exact hd v (sub v (by simpa using hz)) hv
        rw [Nat.testBit_or, this, Bool.false_or]

/-! ## The bits below `j` and those from `j` on -/

def lowL (j : ℕ) (l : Layer) : Layer := ⟨l.neg, l.a, l.s, l.low j⟩
def highL (j : ℕ) (l : Layer) : Layer := ⟨l.neg, l.a, l.s, l.m - l.low j⟩

theorem Layer.low_eq (l : Layer) (j : ℕ) : l.low j = l.m % 2 ^ (j - l.s) := by
  rw [← Nat.one_shiftLeft]; rfl

theorem cut_eq {α : Type} (y j : ℕ) (ls : List Layer) (k : ℕ → ℕ → ℕ → α) :
    cut y j ls k = k (parts y (ls.map (highL j))) (coins (ls.map (lowL j))).sum
      (carriesAll (coins (ls.map (lowL j)))) := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih => rw [cut, ih]; rfl

theorem sub_mod_pow (m e : ℕ) : m - m % 2 ^ e = 2 ^ e * (m / 2 ^ e) := by
  have := Nat.div_add_mod m (2 ^ e); omega

theorem parts_split (x j : ℕ) (ls : List Layer) :
    parts x ls = parts x (ls.map (highL j)) + parts x (ls.map (lowL j)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hd : (l.m - l.low j) &&& l.low j = 0 := by
      rw [l.low_eq, sub_mod_pow, Nat.and_comm]
      exact and_mul_pow_eq_zero (Nat.mod_lt _ (by positivity)) _
    have hle : l.low j ≤ l.m := l.low_eq j ▸ Nat.mod_le _ _
    have h1 := and_add (x >>> l.s) _ _ hd
    rw [Nat.sub_add_cancel hle] at h1
    have h2 : x >>> l.s &&& (l.m - l.low j) ≤ l.m - l.low j := Nat.and_le_right
    have h3 : x >>> l.s &&& l.low j ≤ l.low j := Nat.and_le_right
    simp only [List.map_cons, parts_cons, ih, Layer.part_eq, highL, lowL, xor_and_eq_sub]
    rw [add_add_add_comm, ← mul_add]
    congr 2
    split <;> omega

theorem bitsL_high {j v : ℕ} {ls : List Layer} (h : (bitsL (ls.map (highL j))).testBit v = true) :
    j ≤ v := by
  induction ls with
  | nil => simp [bitsL] at h
  | cons l ls ih =>
    simp only [List.map_cons, bitsL, Nat.testBit_or, Bool.or_eq_true, highL, l.low_eq, sub_mod_pow,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · exact ih h

theorem bitsL_low {j v : ℕ} {ls : List Layer} (h : (bitsL (ls.map (lowL j))).testBit v = true) :
    v < j ∧ (bitsL ls).testBit v = true := by
  induction ls with
  | nil => simp [bitsL] at h
  | cons l ls ih =>
    simp only [List.map_cons, bitsL, Nat.testBit_or, Bool.or_eq_true, lowL, l.low_eq,
      Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | h
    · exact ⟨by omega, .inl ⟨h.1, h.2.2⟩⟩
    · exact ⟨(ih h).1, .inr (ih h).2⟩

theorem Good.low {ls : List Layer} (h : Good ls) (j : ℕ) : Good (ls.map (lowL j)) := by
  induction ls with
  | nil => trivial
  | cons l ls ih =>
    refine ⟨h.1, ?_, ih h.2.2⟩
    have := and_eq_zero_iff.1 h.2.1
    rw [and_eq_zero_iff]
    intro v h1 h2
    refine this v ?_ (bitsL_low h2).2
    simp only [lowL, l.low_eq, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, h1.2.2⟩

theorem fits_eq {α : Type} (T C N : ℕ) (yes no : Unit → α) :
    fits T C N yes no = if fitsPurse T C N = true then yes () else no () := by
  simp only [fits, fitsPurse, test_eq, forceNat_eq, Bool.and_eq_true, ite_and]; rfl

theorem anyFits_iff (sp q j v T C : ℕ) (live : List (ℕ × ℕ)) :
    anyFits sp q j v T C live = true ↔
      ∃ p ∈ live, q &&& sp >>> j = p.1 >>> j ∧ v ≤ p.2 ∧ fitsPurse T C (p.2 - v) = true := by
  induction live with
  | nil => simp [anyFits]
  | cons p l ih =>
    obtain ⟨σ, N⟩ := p
    simp only [anyFits, fits_eq, test_eq, forceNat_eq, Nat.beq_eq, Nat.ble_eq, Nat.land_eq,
      Nat.shiftRight_eq, Nat.sub_eq, List.mem_cons, exists_eq_or_imp, ← ih]
    split_ifs with h1 h2 h3 <;> simp [*]

theorem meets_decides {sp : ℕ} {ls : List Layer} {live : List (ℕ × ℕ)} (hg : Good ls)
    (hd : sp &&& bitsL ls = 0) (hl : ∀ p ∈ live, p.1 &&& sp = p.1) :
    Decides (meets sp ls live) fun x => ∃ p ∈ live, x &&& sp = p.1 ∧ parts x ls = p.2 := by
  intro q j
  have high : ∀ x, x >>> j = q → parts x (ls.map (highL j)) = parts (q <<< j) (ls.map (highL j)) :=
    fun x hx => parts_congr fun v hv => by
      have := bitsL_high hv
      simp [← hx, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, this]
  simp only [meets, forceNat_eq, cut_eq, anyFits_iff, Nat.shiftLeft_eq']
  constructor
  · rintro ⟨⟨σ, N⟩, hp, h1, h2, h3⟩
    obtain ⟨z, h4, h5⟩ := exists_of_sumOfParts (hg.low j) ((payable_iff _ _).1 h3)
    have hσ := and_eq_left_iff.1 (hl _ hp)
    rw [and_eq_left_iff] at h4
    rw [and_eq_zero_iff] at hd
    have hz : ∀ v, j ≤ v → z.testBit v = false := fun v hv => by
      by_contra h; have := (bitsL_low (h4 v (by simpa using h))).1; omega
    have e1 : (q <<< j ||| (σ % 2 ^ j ||| z)) >>> j = q := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, hz]
    refine ⟨_, e1, _, hp, ?_, ?_⟩
    · apply Nat.eq_of_testBit_eq; intro v
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases hv : v < j
      · have h6 := hσ v
        have h7 : z.testBit v = true → sp.testBit v = true → False := fun h h' =>
          hd v h' (bitsL_low (h4 v h)).2
        simp only [hv, show ¬ v ≥ j by omega, decide_true, decide_false, Bool.false_and,
          Bool.true_and, Bool.false_or]
        revert h6 h7
        cases σ.testBit v <;> cases z.testBit v <;> cases sp.testBit v <;> simp
      · have := congrArg (·.testBit (v - j)) h1
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, show j + (v - j) = v by omega] at this
        simp [hv, show v ≥ j by omega, hz v (by omega), this]
    · rw [parts_split _ j, high _ e1, parts_congr (ls := ls.map (lowL j)) (y := z), h5]
      · simp only at h2 ⊢; omega
      · intro v hv
        have h6 := bitsL_low hv
        have h7 : σ.testBit v = false := by
          by_contra h; exact hd v (hσ v (by simpa using h)) h6.2
        simp [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, h7, show ¬ j ≤ v by omega]
  · rintro ⟨x, hx, p, hp, h1, h2⟩
    have h3 := parts_split x j ls
    rw [high x hx] at h3
    refine ⟨p, hp, by rw [← h1, ← hx, Nat.shiftRight_and_distrib], by omega, ?_⟩
    rw [show p.2 - parts (q <<< j) (ls.map (highL j)) = parts x (ls.map (lowL j)) by omega]
    exact (payable_iff _ _).2 (sumOfParts_parts (hg.low j) x)

end NistP.Sched
