import OnLists.DsaEq
import Fips.Set
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Sig.Encode
export OnLists (w1Encode sigEncode sigC sigZ sigH)

theorem bitUnpack_pack_iff (w : Nat → Int) (i : Nat) (hi : i < 256) :
    bitUnpack 20 524288 (bitPack 20 524288 w) i = w i ↔ (-524288 < w i ∧ w i ≤ 524288) := by
  unfold bitUnpack bitPack
  rw [simpleBitUnpack_pack _ _ _ hi]
  omega

theorem bitUnpack_range (v : Bytes) (i : Nat) :
    -524288 < bitUnpack 20 524288 v i ∧ bitUnpack 20 524288 v i ≤ 524288 := by
  have := simpleBitUnpack_lt 20 v i
  unfold bitUnpack; omega

theorem w1Encode_rows (w : Nat → Nat → Int) :
    w1Encode w = (List.range 6).flatMap fun i => simpleBitPack 4 fun j => (w i j).toNat % 16 := OnLists.w1Encode_eq w

theorem length_w1Encode (w) : (w1Encode w).length = 768 := by
  unfold OnLists.w1Encode; rw [OnLists.length_nats, Vector.length_toList]; rfl
theorem w1Encode_lt (w) : ∀ b ∈ w1Encode w, b < 256 := by unfold OnLists.w1Encode; exact OnLists.nats_lt _
theorem intToBits_mod (x c : Nat) : intToBits (x % 2 ^ c) c = intToBits x c := by
  rw [OnLists.intToBits_eq, OnLists.intToBits_eq]
  exact congrArg _ (List.map_congr_left fun i m => by rw [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.1 m), Bool.true_and])

theorem flatMap_congr' {α : Type} {L : List Nat} {f g : Nat → List α} (h : ∀ i ∈ L, f i = g i) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem w1Encode_congr {a b : Nat → Nat → Int} (h : ∀ i j, i < 6 → j < 256 → a i j = b i j) :
    w1Encode a = w1Encode b := OnLists.w1Encode_congr h

theorem w1Encode_inj {a b : Nat → Nat → Int} (ha : ∀ i j, 0 ≤ a i j ∧ a i j < 16) (hb : ∀ i j, 0 ≤ b i j ∧ b i j < 16)
    (h : w1Encode a = w1Encode b) : ∀ i j, i < 6 → j < 256 → a i j = b i j := by
  intro i j hi hj
  have rd : ∀ a : Nat → Nat → Int, simpleBitUnpack 4 (((w1Encode a ++ []).drop (i * 128)).take 128) j
      = (a i j).toNat % 16 % 2 ^ 4 := by
    intro a
    rw [w1Encode_rows, block_of_flatMap (List.range 6) _ 128 (fun _ => length_simpleBitPack 4 _) [] i (by simpa using hi),
      List.getElem_range, simpleBitUnpack_pack _ _ _ hj]
  have e1 := rd a
  have e2 := rd b
  rw [h, e2] at e1
  have := ha i j; have := hb i j
  omega

/-- y[p], with 0 outside the string. -/
def byte (y : Bytes) (p : Nat) : Nat := y.getD p 0

/-- Algorithm 20, outer loop over the first n rows: after each row, y[ω + i] ← Index. -/
def packRows (h : Nat → Nat → Bool) : Nat → Bytes × Nat
  | 0 => (List.replicate 61 0, 0)
  | i + 1 => let st := packRow (h i) (packRows h i); (st.1.set (55 + i) st.2, st.2)

/-- Algorithm 20, HintBitPack. -/
def hintBitPack (h : Nat → Nat → Bool) : Bytes := (packRows h 6).1

/-- Algorithm 21, the while loop, which runs n = y[ω + i] − Index times. -/
def unpackLoop (y : Bytes) (first : Nat) : Nat → Nat → (Nat → Bool) → Option (Nat → Bool)
  | 0, _, hi => some hi
  | n + 1, idx, hi =>
    if idx > first ∧ byte y (idx - 1) ≥ byte y idx then none
    else unpackLoop y first n (idx + 1) (fun j => if j = byte y idx then true else hi j)

/-- Algorithm 21, the loop over the first n rows.  It returns h and Index. -/
def unpackRows (y : Bytes) : Nat → Option ((Nat → Nat → Bool) × Nat)
  | 0 => some (fun _ _ => false, 0)
  | i + 1 =>
    match unpackRows y i with
    | none => none
    | some (h, idx) =>
      if byte y (55 + i) < idx ∨ byte y (55 + i) > 55 then none
      else match unpackLoop y idx (byte y (55 + i) - idx) idx (h i) with
        | none => none
        | some hi => some (fun r => if r = i then hi else h r, byte y (55 + i))

/-- Algorithm 21, HintBitUnpack, with its three tests for a malformed input. -/
def hintBitUnpack (y : Bytes) : Option (Nat → Nat → Bool) :=
  match unpackRows y 6 with
  | none => none
  | some (h, idx) => if (List.range 55).all (fun p => p < idx || byte y p == 0) then some h else none

/-- The places of the ones of a row, rising. -/
def ones (hi : Nat → Bool) : List Nat := (List.range 256).filter hi

/-- The number of ones in the first n rows. -/
def weightTo (h : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => weightTo h i + (ones (h i)).length

/-- The number of ones of h. -/
def weight (h : Nat → Nat → Bool) : Nat := Standards.Fips204.ones (OnLists.rows Standards.Fips204.k h)
theorem weight_to (h : Nat → Nat → Bool) : weight h = weightTo h 6 := by
  rw [weight, OnLists.ones_rows]
  show ((List.range 6).map _).sum = weightTo h 6
  generalize 6 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ (n := n), List.map_append, List.sum_append, ih]; rfl

theorem weightTo_mono (h : Nat → Nat → Bool) {i n : Nat} (hi : i ≤ n) : weightTo h i ≤ weightTo h n := by
  induction n with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i = n + 1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [weightTo]; omega

theorem weightTo_congr {h h' : Nat → Nat → Bool} (n : Nat) (e : ∀ i j, i < n → j < 256 → h i j = h' i j) :
    weightTo h n = weightTo h' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weightTo]
    rw [ih (fun i j hi hj => e i j (by omega) hj)]
    congr 2
    exact List.filter_congr (fun j hj => e n j (by omega) (by simpa using hj))

def setAll : Bytes → Nat → List Nat → Bytes
  | y, _, [] => y
  | y, idx, a :: l => setAll (y.set idx a) (idx + 1) l

theorem fold_eq (hi : Nat → Bool) (js : List Nat) (y : Bytes) (idx : Nat) :
    js.foldl (fun st j => if hi j then (st.1.set st.2 j, st.2 + 1) else st) (y, idx)
      = (setAll y idx (js.filter hi), idx + (js.filter hi).length) := by
  induction js generalizing y idx with
  | nil => rfl
  | cons a js ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases h : hi a
    · simp only [h, if_true, ih, setAll, List.length_cons]; congr 1; omega
    · simp only [h, Bool.false_eq_true, if_false, ih]

theorem byte_set (y : Bytes) (i a p : Nat) : byte (y.set i a) p = if i = p ∧ p < y.length then a else byte y p := by
  unfold byte
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i = p
  · subst e
    by_cases l : i < y.length
    · simp [l]
    · simp [l]
  · simp [e]

theorem length_setAll (y : Bytes) (idx : Nat) (l : List Nat) : (setAll y idx l).length = y.length := by
  induction l generalizing y idx with
  | nil => rfl
  | cons a l ih => simp [setAll, ih]

theorem byte_setAll (y : Bytes) (idx : Nat) (l : List Nat) (p : Nat) (hp : p < y.length) :
    byte (setAll y idx l) p = if idx ≤ p ∧ p < idx + l.length then byte l (p - idx) else byte y p := by
  induction l generalizing y idx with
  | nil => simp only [setAll, List.length_nil]; rw [if_neg (by omega)]
  | cons a l ih =>
    simp only [setAll, List.length_cons]
    rw [ih _ _ (by simpa using hp), byte_set]
    by_cases e : idx = p
    · subst e
      rw [if_neg (by omega), if_pos ⟨rfl, hp⟩, if_pos (by omega)]; simp [byte]
    · by_cases c : idx + 1 ≤ p ∧ p < idx + 1 + l.length
      · rw [if_pos c, if_pos (by omega), show p - idx = (p - (idx + 1)) + 1 by omega]; simp [byte]
      · rw [if_neg c, if_neg (by omega), if_neg (by omega)]

theorem packRows_inv (h : Nat → Nat → Bool) (n : Nat) (hn : n ≤ 6) (hw : weightTo h n ≤ 55) :
    (packRows h n).1.length = 61 ∧ (packRows h n).2 = weightTo h n ∧
    (∀ r t, r < n → t < (ones (h r)).length → byte (packRows h n).1 (weightTo h r + t) = byte (ones (h r)) t) ∧
    (∀ p, weightTo h n ≤ p → p < 55 → byte (packRows h n).1 p = 0) ∧
    (∀ r, r < n → byte (packRows h n).1 (55 + r) = weightTo h (r + 1)) := by
  induction n with
  | zero =>
    refine ⟨by simp [packRows], rfl, fun _ _ h => by omega, fun p _ hp => ?_, fun _ h => by omega⟩
    simp only [packRows, byte, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | succ n ih =>
    have hw' : weightTo h (n + 1) = weightTo h n + (ones (h n)).length := rfl
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (by omega) (by omega)
    have e : packRow (h n) (packRows h n)
        = (setAll (packRows h n).1 (weightTo h n) (ones (h n)), weightTo h (n + 1)) := by
      unfold packRow
      rw [show packRows h n = ((packRows h n).1, weightTo h n) by rw [← a2], fold_eq]; rfl
    have len := length_setAll (packRows h n).1 (weightTo h n) (ones (h n))
    simp only [packRows, e]
    refine ⟨by rw [List.length_set]; omega, trivial, fun r t hr ht => ?_, fun p h1 h2 => ?_, fun r hr => ?_⟩
    · have m1 := weightTo_mono h (show r + 1 ≤ n + 1 by omega)
      have m2 : weightTo h (r + 1) = weightTo h r + (ones (h r)).length := rfl
      rw [byte_set, if_neg (by omega), byte_setAll _ _ _ _ (by omega)]
      by_cases c : r = n
      · subst c
        rw [if_pos (by omega), show weightTo h r + t - weightTo h r = t by omega]
      · have m3 := weightTo_mono h (show r + 1 ≤ n by omega)
        rw [if_neg (by omega)]
        exact a3 r t (by omega) ht
    · rw [byte_set, if_neg (by omega), byte_setAll _ _ _ _ (by omega), if_neg (by omega)]
      exact a4 p (by omega) h2
    · rw [byte_set]
      by_cases c : r = n
      · subst c; rw [if_pos ⟨rfl, by omega⟩]
      · rw [if_neg (by omega), byte_setAll _ _ _ _ (by omega), if_neg (by omega)]
        exact a5 r (by omega)

theorem length_hintBitPack (h : Nat → Nat → Bool) (hw : weight h ≤ 55) : (hintBitPack h).length = 61 :=
  (packRows_inv h 6 (by omega) (weight_to h ▸ hw)).1

theorem unpackLoop_some (y : Bytes) (first n idx : Nat) (hi : Nat → Bool)
    (inc : ∀ p, first < p → idx ≤ p → p < idx + n → byte y (p - 1) < byte y p) :
    ∃ hi', unpackLoop y first n idx hi = some hi' ∧
      ∀ j, hi' j = true ↔ (hi j = true ∨ ∃ p, idx ≤ p ∧ p < idx + n ∧ byte y p = j) := by
  induction n generalizing idx hi with
  | zero => exact ⟨hi, rfl, fun j => ⟨Or.inl, fun h => h.elim id (fun ⟨p, _, _, _⟩ => by omega)⟩⟩
  | succ n ih =>
    have c : ¬ (idx > first ∧ byte y (idx - 1) ≥ byte y idx) := by
      intro ⟨c1, c2⟩
      have := inc idx c1 (by omega) (by omega)
      omega
    obtain ⟨hi', e, sp⟩ := ih (idx + 1) (fun j => if j = byte y idx then true else hi j)
      (fun p h1 h2 h3 => inc p h1 (by omega) (by omega))
    refine ⟨hi', by rw [unpackLoop, if_neg c, e], fun j => ?_⟩
    rw [sp j]
    constructor
    · rintro (h1 | ⟨p, h1, h2, h3⟩)
      · by_cases d : j = byte y idx
        · exact Or.inr ⟨idx, by omega, by omega, d.symm⟩
        · left; simpa [d] using h1
      · exact Or.inr ⟨p, by omega, by omega, h3⟩
    · rintro (h1 | ⟨p, h1, h2, h3⟩)
      · left; split <;> simp [h1]
      · by_cases d : p = idx
        · left; subst d; simp [h3]
        · exact Or.inr ⟨p, by omega, by omega, h3⟩

theorem byte_eq (y : Bytes) (p : Nat) (hp : p < y.length) : byte y p = y[p] := by
  unfold byte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl

theorem ones_rising (hi : Nat → Bool) (t : Nat) (ht : t + 1 < (ones hi).length) :
    byte (ones hi) t < byte (ones hi) (t + 1) := by
  have pw : (ones hi).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have := List.pairwise_iff_getElem.1 pw t (t + 1) (by omega) ht (by omega)
  rw [byte_eq _ _ (by omega), byte_eq _ _ ht]
  exact this

theorem mem_ones (hi : Nat → Bool) (j : Nat) :
    (∃ t, t < (ones hi).length ∧ byte (ones hi) t = j) ↔ (j < 256 ∧ hi j = true) := by
  have : j ∈ ones hi ↔ (j < 256 ∧ hi j = true) := by simp [ones]
  rw [← this, List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, by rw [← e, byte_eq _ _ ht]⟩
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, by rw [← e, byte_eq _ _ ht]⟩

theorem hint_roundtrip (h : Nat → Nat → Bool) (hw : weight h ≤ 55) :
    ∃ h', hintBitUnpack (hintBitPack h) = some h' ∧ ∀ i j, i < 6 → j < 256 → h' i j = h i j := by
  obtain ⟨-, -, a3, a4, a5⟩ := packRows_inv h 6 (by omega) (weight_to h ▸ hw)
  unfold hintBitUnpack hintBitPack
  simp only [Sig.Encode.weight_to] at hw
  generalize (packRows h 6).1 = y at *
  have rows : ∀ n, n ≤ 6 → ∃ h', unpackRows y n = some (h', weightTo h n) ∧
      (∀ i j, i < n → j < 256 → h' i j = h i j) ∧ (∀ i j, n ≤ i → h' i j = false) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨_, rfl, fun _ _ h => by omega, fun _ _ _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨h', e, s1, s2⟩ := ih (by omega)
      have m1 := weightTo_mono h hn
      have m2 : weightTo h (n + 1) = weightTo h n + (ones (h n)).length := rfl
      have b := a5 n (by omega)
      obtain ⟨hi', e', sp⟩ := unpackLoop_some y (weightTo h n) (byte y (55 + n) - weightTo h n) (weightTo h n) (h' n)
        (fun p h1 _ h3 => by
          have u := a3 n (p - 1 - weightTo h n) (by omega) (by omega)
          have v := a3 n (p - 1 - weightTo h n + 1) (by omega) (by omega)
          rw [show weightTo h n + (p - 1 - weightTo h n) = p - 1 by omega] at u
          rw [show weightTo h n + (p - 1 - weightTo h n + 1) = p by omega] at v
          rw [u, v]
          exact ones_rising _ _ (by omega))
      refine ⟨fun r => if r = n then hi' else h' r, ?_, fun i j hi hj => ?_, fun i j hi => ?_⟩
      · simp only [unpackRows, e]
        rw [if_neg (by omega), e', b]
      · by_cases c : i = n
        · subst c
          simp only [if_true]
          rw [Bool.eq_iff_iff, sp j, s2 i j (Nat.le_refl _)]
          constructor
          · rintro (h1 | ⟨p, h1, h2, h3⟩)
            · cases h1
            · have u := a3 i (p - weightTo h i) (by omega) (by omega)
              rw [show weightTo h i + (p - weightTo h i) = p by omega, h3] at u
              exact ((mem_ones (h i) j).1 ⟨_, by omega, u.symm⟩).2
          · intro h1
            obtain ⟨t, ht, u⟩ := (mem_ones (h i) j).2 ⟨hj, h1⟩
            exact Or.inr ⟨weightTo h i + t, by omega, by omega, by rw [a3 i t (by omega) ht, u]⟩
        · simp only [c, if_false]; exact s1 i j (by omega) hj
      · have c : i ≠ n := by omega
        simp only [c, if_false]; exact s2 i j (by omega)
  obtain ⟨h', e, s1, -⟩ := rows 6 (by omega)
  refine ⟨h', ?_, s1⟩
  rw [e]
  simp only
  rw [if_pos]
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 55 := by simpa using hp
  by_cases c : p < weightTo h 6
  · simp [c]
  · simp [a4 p (by omega) hp']

theorem filter_update_le (L : List Nat) (hL : L.Nodup) (hi : Nat → Bool) (a : Nat) :
    (L.filter (fun j => if j = a then true else hi j)).length ≤ (L.filter hi).length + 1 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have nd := List.nodup_cons.1 hL
    by_cases c : b = a
    · subst c
      have : L.filter (fun j => if j = b then true else hi j) = L.filter hi :=
        List.filter_congr (fun j hj => by
          have : j ≠ b := fun e => nd.1 (e ▸ hj)
          simp [this])
      rw [List.filter_cons, List.filter_cons, this]
      simp only [if_true]
      split <;> simp
    · have := ih nd.2
      rw [List.filter_cons, List.filter_cons]
      simp only [c, if_false]
      split
      · simp only [List.length_cons]; omega
      · exact this

theorem unpackLoop_weight (y : Bytes) (first n idx : Nat) (hi hi' : Nat → Bool)
    (e : unpackLoop y first n idx hi = some hi') : (ones hi').length ≤ (ones hi).length + n := by
  induction n generalizing idx hi with
  | zero => cases e; omega
  | succ n ih =>
    rw [unpackLoop] at e
    split at e
    · cases e
    · have a := ih _ _ e
      have b := filter_update_le (List.range 256) List.nodup_range hi (byte y idx)
      unfold ones at *
      omega

theorem weight_of_unpack (y : Bytes) (h : Nat → Nat → Bool) (e : hintBitUnpack y = some h) : weight h ≤ 55 := by
  have rows : ∀ n h idx, unpackRows y n = some (h, idx) →
      weightTo h n ≤ idx ∧ idx ≤ 55 ∧ ∀ i j, n ≤ i → h i j = false := by
    intro n
    induction n with
    | zero => intro h idx e; cases e; exact ⟨Nat.le_refl _, by omega, fun _ _ _ => rfl⟩
    | succ n ih =>
      intro h idx e
      rw [unpackRows] at e
      split at e
      · cases e
      · next h0 idx0 e0 =>
        obtain ⟨b1, b2, b3⟩ := ih h0 idx0 e0
        split at e
        · cases e
        · next c =>
          split at e
          · cases e
          · next hi e1 =>
            cases e
            have w := unpackLoop_weight _ _ _ _ _ _ e1
            have z : (ones (h0 n)).length = 0 := by
              rw [List.length_eq_zero_iff]; unfold ones
              exact List.filter_eq_nil_iff.2 (fun j _ => by simp [b3 n j (Nat.le_refl _)])
            have t : weightTo (fun r => if r = n then hi else h0 r) n = weightTo h0 n :=
              weightTo_congr n (fun i j hi' _ => by
                have : i ≠ n := by omega
                simp [this])
            refine ⟨?_, by omega, fun i j hi' => ?_⟩
            · simp only [weightTo, t, if_true]; omega
            · have : i ≠ n := by omega
              simp only [this, if_false]; exact b3 i j (by omega)
  unfold hintBitUnpack at e
  split at e
  · cases e
  · next h0 idx e0 =>
    split at e
    · cases e
      have := rows 6 _ _ e0
      rw [weight_to]; omega
    · cases e

theorem length_bitPack (w : Nat → Int) : (bitPack 20 524288 w).length = 640 := length_simpleBitPack 20 _

def IsBytes (y : Bytes) : Prop := ∀ b ∈ y, b < 256

theorem weight_eq (h : Nat → Nat → Bool) : Standards.Fips204.ones (OnLists.rows 6 h) = weight h := by
  unfold weight; rfl
theorem setAll_lt : ∀ (l : List Nat) (y : Bytes) (i : Nat), IsBytes l → IsBytes y → IsBytes (setAll y i l)
  | [], _, _, _, b => b
  | a :: l, y, i, c, b => setAll_lt l _ _ (fun x m => c x (.tail _ m)) fun x m =>
    (List.mem_or_eq_of_mem_set m).elim (b x) fun e => e ▸ c a (.head _)
theorem hintBitPack_lt (h : Nat → Nat → Bool) (hw : weight h ≤ 55) : IsBytes (hintBitPack h) := by
  suffices ∀ n ≤ 6, IsBytes (packRows h n).1 from this _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => exact fun x m => by rw [List.eq_of_mem_replicate m]; decide
  | succ n ih =>
    have m := Nat.le_trans (weightTo_mono h hn) (weight_to h ▸ hw)
    have a := (packRows_inv h (n + 1) hn m).2.1
    intro x mx
    rcases List.mem_or_eq_of_mem_set mx with mx | rfl
    · unfold packRow at mx
      rw [fold_eq] at mx
      exact setAll_lt _ _ _ (fun y my => List.mem_range.1 (List.mem_filter.1 my).1) (ih (by omega)) x mx
    · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq a) m) (by decide)
theorem hintBitPack_eq (h : Nat → Nat → Bool) (hw : weight h ≤ 55) :
    OnLists.nats (Standards.Fips204.HintBitPack (OnLists.rows 6 h) (weight_eq h ▸ hw)).toList = hintBitPack h :=
  (OnLists.hintBitPack_eq h _ (packRows h) rfl fun _ => rfl).trans
    ((List.map_congr_left fun b m => Nat.mod_eq_of_lt (hintBitPack_lt h hw b m)).trans (List.map_id' _))
theorem sigEncode_rows {ct : Bytes} (hc : ct.length = 48) (hb : IsBytes ct) (z : Nat → Nat → Int) {h : Nat → Nat → Bool} (hw : weight h ≤ 55) :
    sigEncode ct z h = ct ++ ((List.range 5).flatMap (fun i => bitPack 20 524288 (z i)) ++ hintBitPack h) := by
  rw [← hintBitPack_eq h hw]; exact OnLists.sigEncode_eq hc hb z _
theorem sigEncode_lt (ct z h) : IsBytes (sigEncode ct z h) := by
  unfold OnLists.sigEncode; split
  · exact OnLists.nats_lt _
  · nofun
theorem length_sigEncode (ct : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hw : weight h ≤ 55) : (sigEncode ct z h).length = 3309 := OnLists.length_sigEncode ct z (weight_eq h ▸ hw)
theorem sigEncode_ne {ct z h} (hw : weight h ≤ Standards.Fips204.ω) : sigEncode ct z h ≠ [] := fun e => by
  have := length_sigEncode ct z h hw
  rw [e] at this; cases this
theorem sig_roundtrip (ct : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) (hc : ct.length = 48) (hb : IsBytes ct)
    (hw : weight h ≤ 55) :
    sigC (sigEncode ct z h) = ct ∧
    (∀ i j, i < 5 → j < 256 → (sigZ (sigEncode ct z h) i j = z i j ↔ (-524288 < z i j ∧ z i j ≤ 524288))) ∧
    ∃ h', sigH (sigEncode ct z h) = some h' ∧ ∀ i j, i < 6 → j < 256 → h' i j = h i j := OnLists.sig_roundtrip hc hb z (weight_eq h ▸ hw)
theorem length_sigC (σ : Bytes) : (sigC σ).length = 48 := OnLists.length_sigC σ
theorem sigC_take {σ : Bytes} (l : 48 ≤ σ.length) (b : IsBytes (σ.take 48)) : sigC σ = σ.take 48 := OnLists.sigC_take l b
theorem sigZ_row (σ : Bytes) {i j : Nat} (hi : i < 5) (hj : j < 256) :
    sigZ σ i j = bitUnpack 20 524288 (((σ.drop 48).drop (i * 640)).take 640) j := OnLists.sigZ_eq σ hi hj
theorem sigZ_range (σ : Bytes) (i j : Nat) : -524288 < sigZ σ i j ∧ sigZ σ i j ≤ 524288 := by
  by_cases c : i < 5 ∧ j < 256
  · rw [sigZ_row σ c.1 c.2]; exact bitUnpack_range ..
  · unfold OnLists.sigZ; rw [OnLists.cell_out _ _ c]; decide
theorem weight_sigH {σ : Bytes} {h : Nat → Nat → Bool} (e : sigH σ = some h) : weight h ≤ 55 := weight_eq h ▸ OnLists.ones_sigH e
theorem sig_canonical (σ : Bytes) (hl : σ.length = 3309) (hσ : IsBytes σ) (h : Nat → Nat → Bool)
    (e : sigH σ = some h) : sigEncode (sigC σ) (sigZ σ) h = σ := OnLists.sig_canonical hl hσ e

theorem flatMap_blocks {α : Type} (c n : Nat) (y : List α) (hl : y.length = n * c) :
    (List.range n).flatMap (fun i => (y.drop (i * c)).take c) = y := by
  induction n generalizing y with
  | zero => simp [List.eq_nil_of_length_eq_zero (by simpa using hl)]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have := ih (y.drop c) (by rw [List.length_drop, hl, Nat.succ_mul]; omega)
    rw [flatMap_congr' (g := fun i => ((y.drop c).drop (i * c)).take c) (fun i _ => by
      show (y.drop ((i + 1) * c)).take c = _
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]), this]
    simp

theorem length_bytesToBits (v : Bytes) : (bytesToBits v).length = v.length * 8 :=
  length_flatMap_const _ _ 8 (fun _ => length_intToBits _ _)

theorem bitsToBytes_bytesToBits (v : Bytes) (hv : IsBytes v) : bitsToBytes (bytesToBits v) = v := by
  unfold bitsToBytes
  rw [length_bytesToBits, show (v.length * 8 + 7) / 8 = v.length by omega]
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ha := hv a (by simp)
    unfold bytesToBits at ih ⊢
    simp only [List.length_cons, chunks, List.flatMap_cons, List.map_cons]
    rw [List.take_left' (length_intToBits _ _), List.drop_left' (length_intToBits _ _), bitsToInt_intToBits,
      ih (fun b hb => hv b (by simp [hb])), Nat.mod_eq_of_lt ha]

theorem bitPack_unpack (v : Bytes) (hl : v.length = 640) (hv : IsBytes v) :
    bitPack 20 524288 (bitUnpack 20 524288 v) = v := by
  unfold bitPack simpleBitPack
  rw [flatMap_congr' (g := fun i => ((bytesToBits v).drop (i * 20)).take 20) (fun i hi => by
    have hi' : i < 256 := by simpa using hi
    have len : (((bytesToBits v).drop (i * 20)).take 20).length = 20 := by
      rw [List.length_take, List.length_drop, length_bytesToBits]; omega
    have hb : Bits (bytesToBits v) := bits_flatMap v id 8
    have := intToBits_bitsToInt _ ((hb.drop (i * 20)).take 20)
    rw [len] at this
    show intToBits (524288 - bitUnpack 20 524288 v i).toNat 20 = _
    unfold bitUnpack simpleBitUnpack
    rw [show ∀ x : Nat, ((524288 : Int) - (524288 - (x : Int))).toNat = x from fun x => by omega]
    exact this),
    flatMap_blocks 20 256 _ (by rw [length_bytesToBits]; omega), bitsToBytes_bytesToBits v hv]

theorem unpackLoop_inv (y : Bytes) (first n idx : Nat) (hi hi' : Nat → Bool)
    (e : unpackLoop y first n idx hi = some hi') :
    ∀ p, first < p → idx ≤ p → p < idx + n → byte y (p - 1) < byte y p := by
  induction n generalizing idx hi with
  | zero => intro p _ _ _; omega
  | succ n ih =>
    rw [unpackLoop] at e
    split at e
    · cases e
    · next c =>
      intro p h1 h2 h3
      by_cases d : p = idx
      · subst d; omega
      · exact ih _ _ e p h1 (by omega) (by omega)

theorem ones_eq (l : List Nat) (hi : Nat → Bool) (pw : l.Pairwise (· < ·)) (hb : IsBytes l)
    (hm : ∀ j, hi j = true ↔ j ∈ l) : ones hi = l := by
  have pw' : (ones hi).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have mem : ∀ j, j ∈ ones hi ↔ j ∈ l := fun j => by
    have : j ∈ ones hi ↔ (j < 256 ∧ hi j = true) := by simp [ones]
    rw [this, hm]; exact ⟨fun h => h.2, fun h => ⟨hb j h, h⟩⟩
  generalize ones hi = l' at *
  clear hb hm
  induction l generalizing l' with
  | nil => exact List.eq_nil_iff_forall_not_mem.2 (fun a ha => by simpa using (mem a).1 ha)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd ((mem a).2 (by simp)) (by simp)
    | cons b l' =>
      have p1 := List.pairwise_cons.1 pw
      have p2 := List.pairwise_cons.1 pw'
      have e : b = a := by
        rcases List.mem_cons.1 ((mem a).2 (by simp)) with h | h
        · exact h.symm
        · rcases List.mem_cons.1 ((mem b).1 (by simp)) with h' | h'
          · exact h'
          · have := p1.1 b h'; have := p2.1 a h; omega
      subst e
      rw [ih p1.2 l' p2.2 (fun j => ⟨fun h => ?_, fun h => ?_⟩)]
      · rcases List.mem_cons.1 ((mem j).1 (List.mem_cons_of_mem _ h)) with h' | h'
        · have := p2.1 j h; omega
        · exact h'
      · rcases List.mem_cons.1 ((mem j).2 (List.mem_cons_of_mem _ h)) with h' | h'
        · have := p1.1 j h; omega
        · exact h'

theorem byte_lt (y : Bytes) (hy : IsBytes y) (p : Nat) : byte y p < 256 := by
  by_cases c : p < y.length
  · rw [byte_eq _ _ c]; exact hy _ (List.getElem_mem c)
  · unfold byte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide

theorem unpackLoop_ones (y : Bytes) (hy : IsBytes y) (n idx : Nat) (hi hi' : Nat → Bool) (h0 : ∀ j, hi j = false)
    (e : unpackLoop y idx n idx hi = some hi') : ones hi' = (List.range n).map (fun t => byte y (idx + t)) := by
  have inc := unpackLoop_inv _ _ _ _ _ _ e
  obtain ⟨hi'', e', sp⟩ := unpackLoop_some y idx n idx hi inc
  rw [e] at e'; cases e'
  have mono : ∀ t' t, t < t' → t' < n → byte y (idx + t) < byte y (idx + t') := by
    intro t'
    induction t' with
    | zero => intro t h; omega
    | succ t' ih =>
      intro t h1 h2
      have a := inc (idx + (t' + 1)) (by omega) (by omega) (by omega)
      rw [show idx + (t' + 1) - 1 = idx + t' by omega] at a
      by_cases c : t = t'
      · subst c; exact a
      · have := ih t (by omega) (by omega); omega
  refine ones_eq _ _ ?_ ?_ (fun j => ?_)
  · rw [List.pairwise_iff_getElem]
    intro i j hi1 hj1 hij
    simp only [List.getElem_map, List.getElem_range]
    exact mono j i hij (by simpa using hj1)
  · intro b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hb
    exact byte_lt y hy _
  · rw [sp j, h0 j, List.mem_map]
    constructor
    · rintro (h | ⟨p, h1, h2, h3⟩)
      · cases h
      · exact ⟨p - idx, List.mem_range.2 (by omega), by rw [show idx + (p - idx) = p by omega, h3]⟩
    · rintro ⟨t, ht, h⟩
      exact Or.inr ⟨idx + t, by omega, by have := List.mem_range.1 ht; omega, h⟩

theorem weightTo_decomp (h : Nat → Nat → Bool) (n p : Nat) (hp : p < weightTo h n) :
    ∃ r t, r < n ∧ t < (ones (h r)).length ∧ p = weightTo h r + t := by
  induction n with
  | zero => simp [weightTo] at hp
  | succ n ih =>
    by_cases c : p < weightTo h n
    · obtain ⟨r, t, a, b, d⟩ := ih c
      exact ⟨r, t, by omega, b, d⟩
    · simp only [weightTo] at hp
      exact ⟨n, p - weightTo h n, by omega, by omega, by omega⟩

theorem hint_canonical (y : Bytes) (hl : y.length = 61) (hy : IsBytes y) (h : Nat → Nat → Bool)
    (e : hintBitUnpack y = some h) : hintBitPack h = y := by
  have rows : ∀ n h idx, unpackRows y n = some (h, idx) → idx = weightTo h n ∧
      (∀ r t, r < n → t < (ones (h r)).length → byte y (weightTo h r + t) = byte (ones (h r)) t) ∧
      (∀ r, r < n → byte y (55 + r) = weightTo h (r + 1)) ∧ ∀ i j, n ≤ i → h i j = false := by
    intro n
    induction n with
    | zero => intro h idx e; cases e; exact ⟨rfl, fun _ _ h => by omega, fun _ h => by omega, fun _ _ _ => rfl⟩
    | succ n ih =>
      intro h idx e
      rw [unpackRows] at e
      split at e
      · cases e
      · next h0 idx0 e0 =>
        obtain ⟨b1, b2, b3, b4⟩ := ih h0 idx0 e0
        split at e
        · cases e
        · next c =>
          split at e
          · cases e
          · next hi e1 =>
            cases e
            have o := unpackLoop_ones y hy _ _ _ _ (fun j => b4 n j (Nat.le_refl _)) e1
            have len : (ones hi).length = byte y (55 + n) - idx0 := by rw [o]; simp
            have t : ∀ m, m ≤ n → weightTo (fun r => if r = n then hi else h0 r) m = weightTo h0 m := fun m hm =>
              weightTo_congr m (fun i j hi' _ => by
                have : i ≠ n := by omega
                simp [this])
            have top : weightTo (fun r => if r = n then hi else h0 r) (n + 1) = byte y (55 + n) := by
              simp only [weightTo, t n (Nat.le_refl _), if_true]; omega
            refine ⟨top.symm, fun r u hr hu => ?_, fun r hr => ?_, fun i j hi' => ?_⟩
            · rw [t r (by omega)]
              by_cases d : r = n
              · subst d
                simp only [if_true] at hu ⊢
                rw [byte_eq (ones hi) u hu, ← b1]
                simp only [o, List.getElem_map, List.getElem_range]
              · simp only [d, if_false] at hu ⊢
                exact b2 r u (by omega) hu
            · by_cases d : r = n
              · subst d; exact top.symm
              · rw [t (r + 1) (by omega)]; exact b3 r (by omega)
            · have : i ≠ n := by omega
              simp only [this, if_false]; exact b4 i j (by omega)
  have hw := weight_of_unpack y h e
  obtain ⟨a1, -, a3, a4, a5⟩ := packRows_inv h 6 (by omega) (weight_to h ▸ hw)
  unfold hintBitUnpack at e
  split at e
  · cases e
  · next h0 idx e0 =>
    split at e
    · next z =>
      cases e
      obtain ⟨b1, b2, b3, -⟩ := rows 6 _ _ e0
      rw [List.all_eq_true] at z
      unfold hintBitPack
      refine List.ext_getElem (by omega) (fun p h1 h2 => ?_)
      rw [← byte_eq _ _ h1, ← byte_eq _ _ h2]
      by_cases c : 55 ≤ p
      · rw [show p = 55 + (p - 55) by omega, a5 _ (by omega), b3 _ (by omega)]
      · by_cases d : p < weightTo h 6
        · obtain ⟨r, t, q1, q2, rfl⟩ := weightTo_decomp h 6 p d
          rw [a3 r t q1 q2, b2 r t q1 q2]
        · have := z p (List.mem_range.2 (by omega))
          rw [a4 p (by omega) (by omega)]
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
          omega
    · cases e

theorem unpackLoop_out {y : Bytes} (hy : IsBytes y) (first n idx : Nat) (hi hi' : Nat → Bool)
    (e : unpackLoop y first n idx hi = some hi') (j : Nat) (hj : 256 ≤ j) : hi' j = hi j := by
  induction n generalizing idx hi with
  | zero => cases e; rfl
  | succ n ih =>
    rw [unpackLoop] at e
    split at e
    · cases e
    · have := byte_lt y hy idx
      rw [ih _ _ e, if_neg (by omega)]
theorem unpackRows_out {y : Bytes} (hy : IsBytes y) (n : Nat) : ∀ h idx, unpackRows y n = some (h, idx) →
    ∀ i j, ¬ (i < n ∧ j < 256) → h i j = false := by
  induction n with
  | zero => intro h idx e; cases e; exact fun _ _ _ => rfl
  | succ n ih =>
    intro h idx e i j c
    rw [unpackRows] at e
    split at e
    · cases e
    next h₀ idx₀ e₀ =>
    split at e
    · cases e
    split at e
    · cases e
    next hi e₁ =>
    cases e
    dsimp only
    split
    · next r => rw [unpackLoop_out hy _ _ _ _ _ e₁ j (by omega)]; exact ih _ _ e₀ n j (by omega)
    · exact ih _ _ e₀ i j (by omega)
theorem unpack_eq {y : Bytes} (hl : y.length = 61) (hy : IsBytes y) :
    (Standards.Fips204.HintBitUnpack (OnLists.fit _ y)).map (OnLists.cell false) = hintBitUnpack y := by
  cases e : hintBitUnpack y with
  | some h =>
    have w := weight_of_unpack y h e
    have a := hintBitPack_eq h w
    rw [hint_canonical y hl hy h e] at a
    rw [← a, OnLists.fit_nats, Standards.Fips204.HintBitUnpack_HintBitPack]
    refine congrArg some (funext fun i => funext fun j => ?_)
    by_cases c : i < 6 ∧ j < 256
    · exact OnLists.cell_rows _ _ c.1 c.2
    · rw [OnLists.cell_out _ _ c]
      unfold hintBitUnpack at e
      split at e
      · cases e
      · next h₀ idx e₀ => split at e <;> cases e; exact (unpackRows_out hy _ _ _ e₀ i j c).symm
  | none =>
    cases f : Standards.Fips204.HintBitUnpack (OnLists.fit _ y) with
    | none => rfl
    | some v =>
      obtain ⟨hh, p⟩ := Standards.Fips204.HintBitPack_HintBitUnpack f
      have r := OnLists.rows_cell false v
      have w : weight (OnLists.cell false v) ≤ 55 := by rw [← weight_eq]; exact r.symm ▸ hh
      have a := hintBitPack_eq _ w
      obtain ⟨h', b, -⟩ := hint_roundtrip _ w
      have a' : OnLists.nats (Standards.Fips204.HintBitPack v hh).toList = hintBitPack (OnLists.cell false v) :=
        (show ∀ u hu, v = u → OnLists.nats (Standards.Fips204.HintBitPack v hh).toList = OnLists.nats (Standards.Fips204.HintBitPack u hu).toList from
          fun _ _ e => by subst e; rfl) _ _ r.symm |>.trans a
      rw [← a', p, OnLists.nats_fit (n := _ + _) hl hy, e] at b
      cases b
theorem sigH_drop {σ : Bytes} (hl : σ.length = 3309) (hσ : IsBytes σ) : sigH σ = hintBitUnpack ((σ.drop 48).drop 3200) := by
  rw [← unpack_eq (by simp only [List.length_drop]; omega) fun b m => hσ b (List.mem_of_mem_drop (List.mem_of_mem_drop m)), List.drop_drop]
  exact OnLists.sigH_eq σ

theorem packRows_congr {h h' : Nat → Nat → Bool} (n : Nat) (e : ∀ i j, i < n → j < 256 → h i j = h' i j) :
    packRows h n = packRows h' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have r : ∀ st : Bytes × Nat, packRow (h n) st = packRow (h' n) st := fun ⟨y, idx⟩ => by
      unfold packRow
      rw [fold_eq, fold_eq, List.filter_congr (fun j hj => e n j (by omega) (by simpa using hj))]
    simp only [packRows, ih (fun i j hi hj => e i j (by omega) hj), r]

theorem sigEncode_congr (ct : Bytes) {z z' : Nat → Nat → Int} {h h' : Nat → Nat → Bool}
    (ez : ∀ l j, l < 5 → j < 256 → z l j = z' l j) (eh : ∀ i j, i < 6 → j < 256 → h i j = h' i j) :
    sigEncode ct z h = sigEncode ct z' h' := OnLists.sigEncode_congr ct ez eh

end Sig.Encode
