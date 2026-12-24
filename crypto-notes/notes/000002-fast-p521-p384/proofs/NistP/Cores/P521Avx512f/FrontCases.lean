import NistP.Cores.P521Avx512f.FrontCheck
import NistP.Cores.P521Ifma512.BitTable
import NistP.Cores.Glue.Sound
/-! # Lemmas on case analysis over bits and on sides of double-precision floating-point values -/
namespace NistP.Cores.P521Avx512f
open Isa Isa.Sym NistP.Arith NistP.Word Isa.Word

theorem bitsAt_eq (K : Nat) : ∀ ps, bitsAt K ps = bitIndex K ps
  | [] => rfl
  | p :: r => by rw [bitsAt, bitIndex, bitsAt_eq K r]

theorem fix_val (x : List W) (ps : List Nat) (n : Nat) :
    (fixBits (placeBits ps) (bitsAt (wordsVal x) ps) (idArgs n)).map (·.val x) = (idArgs n).map (·.val x) := by
  rw [bitsAt_eq, ← catNat_placeBits x ps]
  refine fixBits_val x _ _ (by simp [placeBits, Cores.placeBits]) fun i l hl => ?_
  simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  have : j = i := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
    simpa using h2.symm
  subst this
  exact Sym.catEval_whole (.n j)

theorem bitsAt_lt (x : List W) (ps : List Nat) : bitsAt (wordsVal x) ps < 2 ^ bitsLen (placeBits ps) := by
  rw [bitsAt_eq, ← catNat_placeBits x ps]; exact catNat_lt _ _

theorem casesOk_sound {g outs ps chk} (h : casesOk g outs ps chk = true) (F : Calls) (x : List W) :
    ∃ r, chk (bitsAt (wordsVal x) ps) r = true ∧ r.eval F x = outs.map ((g.eval F x).getD · 0) := by
  unfold casesOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · cases h
  rename_i f hf
  have hc := allBelow_spec h _ (bitsAt_lt x ps)
  split at hc
  swap
  · cases hc
  rename_i r hr
  have e := normAt_sound (Inlines.nil F) hr x
  rw [fix_val, eval_idArgs] at e
  exact ⟨r, hc, by rw [e, flatten_sound (Inlines.nil F) hf, pick_eval]⟩

theorem testBit_bitsAt (K : Nat) : ∀ (ps : List Nat) (i : Nat) (h : i < ps.length), (bitsAt K ps).testBit i = K.testBit ps[i]
  | p :: r, 0, _ => by
    simp only [bitsAt, Nat.testBit_zero, List.getElem_cons_zero]
    cases K.testBit p <;> simp
  | p :: r, i + 1, h => by
    rw [bitsAt, Nat.testBit_succ, List.getElem_cons_succ, ← testBit_bitsAt K r i (by simpa using h)]
    congr 1
    cases K.testBit p <;> simp <;> omega

theorem consts_eval {σ} : ∀ {l ws}, consts l = some ws → l.map (·.eval σ) = ws
  | [], _, h => by cases h; rfl
  | .c v :: r, _, h => by
    simp only [consts, Option.map_eq_some_iff] at h
    obtain ⟨t, h, rfl⟩ := h
    rw [List.map_cons, consts_eval h]; rfl
  | .n _ :: _, _, h => by cases h

theorem lookup_map {β} (f : Nat → Nat) (r : Nat → β) : ∀ (l : List Nat) (i : Nat), i ∈ l → (∀ j ∈ l, f j = f i → j = i) →
    (l.map fun j => (f j, r j)).lookup (f i) = some (r i)
  | j :: l, i, h, inj => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : f i = f j
    · rw [inj j (by simp) e.symm]; simp
    · have : (f i == f j) = false := by simpa using e
      rw [this]
      exact lookup_map f r l i ((List.mem_cons.1 h).resolve_left fun h => e (by rw [h])) fun k hk => inj k (by simp [hk])

theorem get_dWords {a n i : Nat} (r : Nat → Rng) (h : i < n) : (dWords a n r).get (dbl (a + i)) = r i := by
  unfold Ranges.get dWords
  rw [lookup_map (fun i => dbl (a + i)) r _ i (List.mem_range.2 h) fun j _ e => by simp only [dbl] at e; omega]
  rfl

theorem get_dWords_low {a n i : Nat} (r : Nat → Rng) (h : i < vbase) : (dWords a n r).get i = Rng.full := by
  unfold Ranges.get
  rw [List.lookup_eq_none_iff.2]
  · rfl
  · intro p hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    simp only [dbl, bne_iff_ne]; omega

theorem vword_dbl (y : List W) {i : Nat} (h : i < vbase) : vword y (dbl i) = f2i 1026 (y.getD i 0) := by
  have e1 : dbl i / vbase - 1 = 1026 := by unfold dbl vbase at *; omega
  have e2 : dbl i % vbase = i := by unfold dbl vbase at *; omega
  rw [vword, vext_ge (by unfold dbl; omega), e1, e2]

theorem int_dWords {a n i : Nat} (r : Nat → Rng) (y : List W) (h : i < n) (hb : a + n ≤ vbase) :
    (dWords a n r).int y (dbl (a + i)) = limb (r i) (y.getD (a + i) 0) := by
  rw [Ranges.int, get_dWords r h, vword_dbl y (by omega), limb]

theorem dWords_in {a n : Nat} (r : Nat → Rng) (y : List W) (hb : a + n ≤ vbase) :
    (∀ e ∈ dWords a n r, (dWords a n r).int y e.1 ≤ ((dWords a n r).get e.1).hi) ↔
      ∀ i < n, limb (r i) (y.getD (a + i) 0) ≤ (r i).hi := by
  constructor
  · intro h i hi
    have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    rwa [int_dWords r y hi hb, get_dWords r hi] at this
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi := List.mem_range.1 hi
    rw [int_dWords r y hi hb, get_dWords r hi]; exact h i hi

theorem val_limbs {a n e : Nat} (r : Nat → Rng) (y : List W) (hb : a + n ≤ vbase) : ∀ l : List Nat, (∀ i ∈ l, 11 * e + i < n) →
    Fe.val (dWords a n r) y (l.map fun i => (dbl (a + (11 * e + i)), (2 : Int) ^ pos i)) =
      limbSum (fun i => limb (r (11 * e + i)) (y.getD (a + (11 * e + i)) 0)) l
  | [], _ => rfl
  | i :: l, h => by
    rw [List.map_cons, Fe.val, limbSum, int_dWords r y (h i (by simp)) hb, val_limbs r y hb l fun j hj => h j (by simp [hj])]

/-- The integer of element `e`. -/
def elem (a : Nat) (r : Nat → Rng) (y : List W) (e : Nat) : Int :=
  limbSum (fun i => limb (r (11 * e + i)) (y.getD (a + (11 * e + i)) 0)) (List.range 11)

theorem vals_dElems {a n m : Nat} (r : Nat → Rng) (y : List W) (hb : a + n ≤ vbase) (hm : 11 * m ≤ n) :
    (dElems a m).map (·.val (dWords a n r) y) = (List.range m).map (elem a r y) := by
  rw [dElems, List.map_map]
  refine List.map_congr_left fun e he => val_limbs r y hb _ fun i hi => ?_
  have := List.mem_range.1 he
  have := List.mem_range.1 hi
  omega

theorem limbSum_congr {f g : Nat → Int} : ∀ {l}, (∀ i ∈ l, f i = g i) → limbSum f l = limbSum g l
  | [], _ => rfl
  | i :: l, h => by rw [limbSum, limbSum, h i (by simp), limbSum_congr fun j hj => h j (by simp [hj])]

theorem limbSum_neg (f : Nat → Int) : ∀ l, limbSum (fun i => -f i) l = -limbSum f l
  | [] => rfl
  | i :: l => by rw [limbSum, limbSum, limbSum_neg f l]; ring

theorem fe_congr {rs rs' : Ranges} {x : List W} : ∀ {e : Fe}, (∀ t ∈ e, rs.get t.1 = rs'.get t.1) → e.val rs x = e.val rs' x
  | [], _ => rfl
  | (i, c) :: l, h => by
    rw [Fe.val, Fe.val, Ranges.int, Ranges.int, h (i, c) (by simp), fe_congr fun t ht => h t (by simp [ht])]

/-- The first nine words. -/
def nine (x : List W) : List W := (List.range 9).map fun i => x.getD (0 + i) 0

theorem scalar_val {rs : Ranges} (h : ∀ i < 9, rs.get i = Rng.full) (x : List W) : scalar.val rs x = wordsVal (nine x) := by
  rw [fe_congr (rs' := []) fun t ht => ?_]
  · exact limbs_val x 9 0 (by decide)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    rw [Nat.zero_add, h i (List.mem_range.1 hi)]; rfl

theorem testBit_nine (x : List W) {p : Nat} (h : p < 576) : (wordsVal x).testBit p = (wordsVal (nine x)).testBit p := by
  rw [testBit_wordsVal, testBit_wordsVal]
  congr 1
  simp [nine, List.getD_eq_getElem?_getD, show p / 64 < 9 by omega]

/-- Turning the sign bit negates the limb. -/
theorem limb_flip {b : Int} {w : W} (hb : b < 2 ^ 62) (h : limb ⟨-b, b⟩ w ≤ b) :
    limb ⟨-b, b⟩ (Op.eval (.tern 120) w (-1) 0x8000000000000000) = -limb ⟨-b, b⟩ w := by
  have e : Op.eval (.tern 120) w (-1) 0x8000000000000000 = w ^^^ 0x8000000000000000 := by
    simp only [Op.eval, ternBit]
    ext i hi
    have c : (18446744073709551615#64)[i] = true ∧ (9223372036854775807#64)[i] = !(9223372036854775808#64)[i] := by
      revert i; decide
    simp [Nat.testBit, c.1, c.2]
    cases w[i] <;> simp
  rw [e, Glue.xor_top]
  unfold limb at *
  simp only at *
  have lo : -b ≤ dec (-b) (f2i 1026 w) := Net.le_dec _ _
  generalize hX : dec (-b) (f2i 1026 w) = X at *
  have e1 : f2i 1026 w = BitVec.ofInt 64 X := by
    apply BitVec.eq_of_toNat_eq
    have := (f2i 1026 w).isLt
    have := ofInt_toNat X
    unfold dec at hX
    omega
  rw [(isF_of_f2i e1 (by omega)).flip.f2i (by omega)]
  have := ofInt_toNat (-X)
  unfold dec
  omega

end NistP.Cores.P521Avx512f
