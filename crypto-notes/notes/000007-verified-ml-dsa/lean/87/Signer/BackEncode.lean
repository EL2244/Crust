import Fips.Poly
/-! Encodings of signatures and hints are canonical. -/
namespace Sig.Encode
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
theorem weight_of_unpack (y : Bytes) (h : Nat → Nat → Bool) (e : hintBitUnpack y = some h) : weight h ≤ 75 := by
  have rows : ∀ n h idx, unpackRows y n = some (h, idx) →
      weightTo h n ≤ idx ∧ idx ≤ 75 ∧ ∀ i j, n ≤ i → h i j = false := by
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
      have := rows 8 _ _ e0
      rw [weight_to]; omega
    · cases e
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
theorem hint_canonical (y : Bytes) (hl : y.length = 83) (hy : IsBytes y) (h : Nat → Nat → Bool)
    (e : hintBitUnpack y = some h) : hintBitPack h = y := by
  have rows : ∀ n h idx, unpackRows y n = some (h, idx) → idx = weightTo h n ∧
      (∀ r t, r < n → t < (ones (h r)).length → byte y (weightTo h r + t) = byte (ones (h r)) t) ∧
      (∀ r, r < n → byte y (75 + r) = weightTo h (r + 1)) ∧ ∀ i j, n ≤ i → h i j = false := by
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
            have len : (ones hi).length = byte y (75 + n) - idx0 := by rw [o]; simp
            have t : ∀ m, m ≤ n → weightTo (fun r => if r = n then hi else h0 r) m = weightTo h0 m := fun m hm =>
              weightTo_congr m (fun i j hi' _ => by
                have : i ≠ n := by omega
                simp [this])
            have top : weightTo (fun r => if r = n then hi else h0 r) (n + 1) = byte y (75 + n) := by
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
  obtain ⟨a1, -, a3, a4, a5⟩ := packRows_inv h 8 (by omega) (weight_to h ▸ hw)
  unfold hintBitUnpack at e
  split at e
  · cases e
  · next h0 idx e0 =>
    split at e
    · next z =>
      cases e
      obtain ⟨b1, b2, b3, -⟩ := rows 8 _ _ e0
      rw [List.all_eq_true] at z
      unfold hintBitPack
      refine List.ext_getElem (by omega) (fun p h1 h2 => ?_)
      rw [← byte_eq _ _ h1, ← byte_eq _ _ h2]
      by_cases c : 75 ≤ p
      · rw [show p = 75 + (p - 75) by omega, a5 _ (by omega), b3 _ (by omega)]
      · by_cases d : p < weightTo h 8
        · obtain ⟨r, t, q1, q2, rfl⟩ := weightTo_decomp h 8 p d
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
theorem unpack_eq {y : Bytes} (hl : y.length = 83) (hy : IsBytes y) :
    (Standards.Fips204.HintBitUnpack (OnLists.fit _ y)).map (OnLists.cell false) = hintBitUnpack y := by
  cases e : hintBitUnpack y with
  | some h =>
    have w := weight_of_unpack y h e
    have a := hintBitPack_eq h w
    rw [hint_canonical y hl hy h e] at a
    rw [← a, OnLists.fit_nats, Standards.Fips204.HintBitUnpack_HintBitPack]
    refine congrArg some (funext fun i => funext fun j => ?_)
    by_cases c : i < 8 ∧ j < 256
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
      have w : weight (OnLists.cell false v) ≤ 75 := by rw [← weight_eq]; exact r.symm ▸ hh
      have a := hintBitPack_eq _ w
      obtain ⟨h', b, -⟩ := hint_roundtrip _ w
      have a' : OnLists.nats (Standards.Fips204.HintBitPack v hh).toList = hintBitPack (OnLists.cell false v) :=
        (show ∀ u hu, v = u → OnLists.nats (Standards.Fips204.HintBitPack v hh).toList = OnLists.nats (Standards.Fips204.HintBitPack u hu).toList from
          fun _ _ e => by subst e; rfl) _ _ r.symm |>.trans a
      rw [← a', p, OnLists.nats_fit (n := _ + _) hl hy, e] at b
      cases b
theorem sigH_drop {σ : Bytes} (hl : σ.length = 4627) (hσ : IsBytes σ) : sigH σ = hintBitUnpack ((σ.drop 64).drop 4480) := by
  rw [← unpack_eq (by simp only [List.length_drop]; omega) fun b m => hσ b (List.mem_of_mem_drop (List.mem_of_mem_drop m)), List.drop_drop]
  exact OnLists.sigH_eq σ
end Sig.Encode
namespace Sig.Polys
open Sig Sig.Encode
theorem hint_unique (r w1 : Int) (h : Bool) (e : Rounding.useHint 261888 h r = w1) : h = hintBit r w1 := by
  have sp := Rounding.decompose_spec valid r
  have u := Rounding.useHint_cases Sig.Polys.valid h r
  rw [e] at u
  unfold hintBit
  simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceNeg] at sp u
  rcases u with ⟨rfl, u⟩ | ⟨rfl, -, u⟩ | ⟨rfl, -, u⟩
  · simp [u]
  · symm; rw [bne_iff_ne]; omega
  · symm; rw [bne_iff_ne]; omega
theorem useHints_range (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (i j : Nat) : 0 ≤ useHints A t1 c z h i j ∧ useHints A t1 c z h i j < 16 :=
  Rounding.useHint_range valid _ _
end Sig.Polys
