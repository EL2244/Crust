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
    w1Encode w = (List.range 8).flatMap fun i => simpleBitPack 4 fun j => (w i j).toNat % 16 := OnLists.w1Encode_eq w

theorem length_w1Encode (w) : (w1Encode w).length = 1024 := by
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

theorem w1Encode_congr {a b : Nat → Nat → Int} (h : ∀ i j, i < 8 → j < 256 → a i j = b i j) :
    w1Encode a = w1Encode b := OnLists.w1Encode_congr h

theorem w1Encode_inj {a b : Nat → Nat → Int} (ha : ∀ i j, 0 ≤ a i j ∧ a i j < 16) (hb : ∀ i j, 0 ≤ b i j ∧ b i j < 16)
    (h : w1Encode a = w1Encode b) : ∀ i j, i < 8 → j < 256 → a i j = b i j := by
  intro i j hi hj
  have rd : ∀ a : Nat → Nat → Int, simpleBitUnpack 4 (((w1Encode a ++ []).drop (i * 128)).take 128) j
      = (a i j).toNat % 16 % 2 ^ 4 := by
    intro a
    rw [w1Encode_rows, block_of_flatMap (List.range 8) _ 128 (fun _ => length_simpleBitPack 4 _) [] i (by simpa using hi),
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
  | 0 => (List.replicate 83 0, 0)
  | i + 1 => let st := packRow (h i) (packRows h i); (st.1.set (75 + i) st.2, st.2)

/-- Algorithm 20, HintBitPack. -/
def hintBitPack (h : Nat → Nat → Bool) : Bytes := (packRows h 8).1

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
      if byte y (75 + i) < idx ∨ byte y (75 + i) > 75 then none
      else match unpackLoop y idx (byte y (75 + i) - idx) idx (h i) with
        | none => none
        | some hi => some (fun r => if r = i then hi else h r, byte y (75 + i))

/-- Algorithm 21, HintBitUnpack, with its three tests for a malformed input. -/
def hintBitUnpack (y : Bytes) : Option (Nat → Nat → Bool) :=
  match unpackRows y 8 with
  | none => none
  | some (h, idx) => if (List.range 75).all (fun p => p < idx || byte y p == 0) then some h else none

/-- The places of the ones of a row, rising. -/
def ones (hi : Nat → Bool) : List Nat := (List.range 256).filter hi

/-- The number of ones in the first n rows. -/
def weightTo (h : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => weightTo h i + (ones (h i)).length

/-- The number of ones of h. -/
def weight (h : Nat → Nat → Bool) : Nat := Standards.Fips204.ones (OnLists.rows Standards.Fips204.k h)
theorem weight_to (h : Nat → Nat → Bool) : weight h = weightTo h 8 := by
  rw [weight, OnLists.ones_rows]
  show ((List.range 8).map _).sum = weightTo h 8
  generalize 8 = n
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

theorem packRows_inv (h : Nat → Nat → Bool) (n : Nat) (hn : n ≤ 8) (hw : weightTo h n ≤ 75) :
    (packRows h n).1.length = 83 ∧ (packRows h n).2 = weightTo h n ∧
    (∀ r t, r < n → t < (ones (h r)).length → byte (packRows h n).1 (weightTo h r + t) = byte (ones (h r)) t) ∧
    (∀ p, weightTo h n ≤ p → p < 75 → byte (packRows h n).1 p = 0) ∧
    (∀ r, r < n → byte (packRows h n).1 (75 + r) = weightTo h (r + 1)) := by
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

theorem length_hintBitPack (h : Nat → Nat → Bool) (hw : weight h ≤ 75) : (hintBitPack h).length = 83 :=
  (packRows_inv h 8 (by omega) (weight_to h ▸ hw)).1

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

theorem hint_roundtrip (h : Nat → Nat → Bool) (hw : weight h ≤ 75) :
    ∃ h', hintBitUnpack (hintBitPack h) = some h' ∧ ∀ i j, i < 8 → j < 256 → h' i j = h i j := by
  obtain ⟨-, -, a3, a4, a5⟩ := packRows_inv h 8 (by omega) (weight_to h ▸ hw)
  unfold hintBitUnpack hintBitPack
  simp only [Sig.Encode.weight_to] at hw
  generalize (packRows h 8).1 = y at *
  have rows : ∀ n, n ≤ 8 → ∃ h', unpackRows y n = some (h', weightTo h n) ∧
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
      obtain ⟨hi', e', sp⟩ := unpackLoop_some y (weightTo h n) (byte y (75 + n) - weightTo h n) (weightTo h n) (h' n)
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
  obtain ⟨h', e, s1, -⟩ := rows 8 (by omega)
  refine ⟨h', ?_, s1⟩
  rw [e]
  simp only
  rw [if_pos]
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 75 := by simpa using hp
  by_cases c : p < weightTo h 8
  · simp [c]
  · simp [a4 p (by omega) hp']

theorem length_bitPack (w : Nat → Int) : (bitPack 20 524288 w).length = 640 := length_simpleBitPack 20 _

def IsBytes (y : Bytes) : Prop := ∀ b ∈ y, b < 256

theorem weight_eq (h : Nat → Nat → Bool) : Standards.Fips204.ones (OnLists.rows 8 h) = weight h := by
  unfold weight; rfl
theorem setAll_lt : ∀ (l : List Nat) (y : Bytes) (i : Nat), IsBytes l → IsBytes y → IsBytes (setAll y i l)
  | [], _, _, _, b => b
  | a :: l, y, i, c, b => setAll_lt l _ _ (fun x m => c x (.tail _ m)) fun x m =>
    (List.mem_or_eq_of_mem_set m).elim (b x) fun e => e ▸ c a (.head _)
theorem hintBitPack_lt (h : Nat → Nat → Bool) (hw : weight h ≤ 75) : IsBytes (hintBitPack h) := by
  suffices ∀ n ≤ 8, IsBytes (packRows h n).1 from this _ (Nat.le_refl _)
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
theorem hintBitPack_eq (h : Nat → Nat → Bool) (hw : weight h ≤ 75) :
    OnLists.nats (Standards.Fips204.HintBitPack (OnLists.rows 8 h) (weight_eq h ▸ hw)).toList = hintBitPack h :=
  (OnLists.hintBitPack_eq h _ (packRows h) rfl fun _ => rfl).trans
    ((List.map_congr_left fun b m => Nat.mod_eq_of_lt (hintBitPack_lt h hw b m)).trans (List.map_id' _))
theorem sigEncode_rows {ct : Bytes} (hc : ct.length = 64) (hb : IsBytes ct) (z : Nat → Nat → Int) {h : Nat → Nat → Bool} (hw : weight h ≤ 75) :
    sigEncode ct z h = ct ++ ((List.range 7).flatMap (fun i => bitPack 20 524288 (z i)) ++ hintBitPack h) := by
  rw [← hintBitPack_eq h hw]; exact OnLists.sigEncode_eq hc hb z _
theorem sigEncode_lt (ct z h) : IsBytes (sigEncode ct z h) := by
  unfold OnLists.sigEncode; split
  · exact OnLists.nats_lt _
  · nofun
theorem length_sigEncode (ct : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hw : weight h ≤ 75) : (sigEncode ct z h).length = 4627 := OnLists.length_sigEncode ct z (weight_eq h ▸ hw)
theorem sigEncode_ne {ct z h} (hw : weight h ≤ Standards.Fips204.ω) : sigEncode ct z h ≠ [] := fun e => by
  have := length_sigEncode ct z h hw
  rw [e] at this; cases this
theorem sig_roundtrip (ct : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) (hc : ct.length = 64) (hb : IsBytes ct)
    (hw : weight h ≤ 75) :
    sigC (sigEncode ct z h) = ct ∧
    (∀ i j, i < 7 → j < 256 → (sigZ (sigEncode ct z h) i j = z i j ↔ (-524288 < z i j ∧ z i j ≤ 524288))) ∧
    ∃ h', sigH (sigEncode ct z h) = some h' ∧ ∀ i j, i < 8 → j < 256 → h' i j = h i j := OnLists.sig_roundtrip hc hb z (weight_eq h ▸ hw)
theorem length_sigC (σ : Bytes) : (sigC σ).length = 64 := OnLists.length_sigC σ
theorem sigC_take {σ : Bytes} (l : 64 ≤ σ.length) (b : IsBytes (σ.take 64)) : sigC σ = σ.take 64 := OnLists.sigC_take l b
theorem sigZ_row (σ : Bytes) {i j : Nat} (hi : i < 7) (hj : j < 256) :
    sigZ σ i j = bitUnpack 20 524288 (((σ.drop 64).drop (i * 640)).take 640) j := OnLists.sigZ_eq σ hi hj
theorem sigZ_range (σ : Bytes) (i j : Nat) : -524288 < sigZ σ i j ∧ sigZ σ i j ≤ 524288 := by
  by_cases c : i < 7 ∧ j < 256
  · rw [sigZ_row σ c.1 c.2]; exact bitUnpack_range ..
  · unfold OnLists.sigZ; rw [OnLists.cell_out _ _ c]; decide
theorem weight_sigH {σ : Bytes} {h : Nat → Nat → Bool} (e : sigH σ = some h) : weight h ≤ 75 := weight_eq h ▸ OnLists.ones_sigH e
theorem sig_canonical (σ : Bytes) (hl : σ.length = 4627) (hσ : IsBytes σ) (h : Nat → Nat → Bool)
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
    (ez : ∀ l j, l < 7 → j < 256 → z l j = z' l j) (eh : ∀ i j, i < 8 → j < 256 → h i j = h' i j) :
    sigEncode ct z h = sigEncode ct z' h' := OnLists.sigEncode_congr ct ez eh

end Sig.Encode
