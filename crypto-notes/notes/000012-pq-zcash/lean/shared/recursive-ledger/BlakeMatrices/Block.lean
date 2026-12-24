import BlakeMatrices.GeneratorSemantics
import BlakeMatrices.CheckAssembly
/-! Theorems about the block matrices of the circuit. -/
set_option linter.unusedSimpArgs false
namespace Block
open Bits BlakeCompression GeneratorSemantics
variable (z : Nat → BitVec 64)
/-- A z o B z = C z for the block matrices of the circuit -/
def Sat : Prop := SatM Dump.A Dump.B Dump.C z
def oneBit : Bool := (z 167).getLsbD 56
def iv : List W := IV.map fun c => if oneBit z then c else 0#32
def HashRel : Prop := halves z 368 8 = compressIV (iv z) (halves z 352 8) (halves z 336 16) (z 166) (half z 334 &&& 0xff#32) (half z 335 &&& 0xff#32)
/-- input word u (key 176..179, message 168..175) -/
def inW (u : Nat) : Nat := if u < 4 then 176 + u else 164 + u
def SelRel : Prop := ∀ u, u < 12 → (z 167).getLsbD (57 + u / 2) = true → z (180 + u % 4) = z (inW u)
def cin : Bool := (z 191).getLsbD 1
def AluRel : Prop := z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool (cin z)).setWidth 64 ∧
  (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + (cin z).toNat ≥ 2 ^ 64) ∧ (∀ i, 2 ≤ i → (z 191).getLsbD i = false) ∧ z 192 = z 188 &&& z 189
def TraceRel : Prop := pv z 0 336 = allT 7 (s0.map (val z)) (m0.map (val z))

theorem split : Sat z ↔ (∀ q, q < 336 → ∀ i, i < 32 → RowOk z (q/2) (32*(q%2)+i)) ∧ (∀ q, q < 8 → ∀ i, i < 32 → RowOk z ((360+q)/2) (32*((360+q)%2)+i)) ∧
    (∀ u, u < 12 → ∀ i, i < 64 → RowOk z (168+u) i) ∧ (∀ u, u < 72 → ∀ i, i < 64 → RowOk z (184+u) i) := by
  constructor
  · intro h
    exact ⟨fun q _ i _ => h _ (by omega) _ (by omega), fun q _ i _ => h _ (by omega) _ (by omega), fun q _ i _ => h _ (by omega) _ (by omega), fun q _ i _ => h _ (by omega) _ (by omega)⟩
  · rintro ⟨h1, h2, h3, h4⟩ j hj i hi
    show RowOk z j i
    by_cases a : j < 168
    · have := h1 (2*j + i/32) (by omega) (i%32) (by omega)
      rwa [show (2*j + i/32)/2 = j by omega, show 32*((2*j + i/32)%2) + i%32 = i by omega] at this
    by_cases b : j < 180
    · have := h3 (j-168) (by omega) i hi; rwa [show 168+(j-168) = j by omega] at this
    by_cases c : j < 184
    · have := h2 (2*(j-180) + i/32) (by omega) (i%32) (by omega)
      rwa [show (360+(2*(j-180) + i/32))/2 = j by omega, show 32*((360+(2*(j-180) + i/32))%2) + i%32 = i by omega] at this
    · have := h4 (j-184) (by omega) i hi; rwa [show 184+(j-184) = j by omega] at this
theorem getD_all {α} (l : List α) (d) (p : α → Prop) : (∀ q, q < l.length → p (l.getD q d)) ↔ ∀ r ∈ l, p r := by
  rw [List.forall_mem_iff_forall_getElem]
  refine forall_congr' fun q => forall_congr' fun h => ?_
  simp [List.getD_eq_getElem?_getD, h]
theorem mainLen : mainR.length = 336 := by decide +kernel
theorem main_iff : (∀ q, q < 336 → ∀ i, i < 32 → RowOk z (q/2) (32*(q%2)+i)) ↔ TraceRel z := by
  have c := ca0
  simp only [chkMain, List.all_eq_true, List.mem_range'_1] at c
  refine Iff.trans ?_ (all_iff z 7 0 s0 m0).1
  refine Iff.trans ?_ (getD_all mainR zR (Hold z))
  rw [mainLen]
  exact forall_congr' fun q => forall_congr' fun h => okE_iff z (c q (by omega))
theorem hv_half (q) (h : q < 512) : hv z q = half z q := by unfold hv half; rw [Nat.mod_eq_of_lt (show q/2 < 256 by omega)]
theorem m0_val : m0.map (val z) = halves z 336 16 := rfl
theorem ones_and (b) (c : W) : ones b &&& c = if b then c else 0#32 := by
  cases b
  · simp [ones]
  · exact BitVec.allOnes_and
theorem s0_val : s0.map (val z) = (let cv := halves z 352 8; [rd cv 0, rd cv 1, rd cv 2, rd cv 3, rd cv 4, rd cv 5, rd cv 6, rd cv 7, rd (iv z) 0, rd (iv z) 1, rd (iv z) 2, rd (iv z) 3,
    (z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) := by
  simp only [s0, List.map, val, one, ones_and]; rfl
theorem out_iff (h : TraceRel z) : (∀ q, q < 8 → ∀ i, i < 32 → RowOk z ((360+q)/2) (32*((360+q)%2)+i)) ↔ HashRel z := by
  have c := cOut
  simp only [chkOut, List.all_eq_true, List.mem_range] at c
  have f := (all_iff z 7 0 s0 m0).2 h
  rw [m0_val, s0_val] at f
  unfold HashRel compressIV; simp only [] at f ⊢; rw [← f]
  refine Iff.trans (forall_congr' fun q => forall_congr' fun h => okE_iff z (c q h)) ?_
  refine Iff.trans (getD_all outR zR (Hold z)) ?_
  have e (a b : W) : (0#32 &&& 0#32 = a ^^^ b) ↔ a = b := by
    rw [BitVec.and_self, eq_comm, BitVec.xor_eq_zero_iff]
  simp only [outR, List.forall_mem_map, Hold, val, e, val_rd]
  rw [show halves z 368 8 = (List.range 8).map (fun i => hv z (368+i)) from rfl, List.map_inj_left]
theorem col_ix (j i) (h : j < 256) : col z (ix j i) = (z j).getLsbD i := by
  unfold col ix; rw [show (i*256+j)%256 = j by omega, show (i*256+j)/256 = i by omega]
theorem tail_iff {j0 n} (c : chkTail j0 n = true) (u) (hu : u < n) (i) (hi : i < 64) :
    RowOk z (j0+u) i ↔ (ev z (tailR (j0+u) i).1 && ev z (tailR (j0+u) i).2.1) = ev z (tailR (j0+u) i).2.2 := by
  simp only [chkTail, List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true] at c
  obtain ⟨⟨a, b⟩, d⟩ := c (j0+u) (by omega) i hi
  unfold RowOk; rw [okL_ev z a, okL_ev z b, okL_ev z d]
theorem sel_iff : (∀ u, u < 12 → ∀ i, i < 64 → RowOk z (168+u) i) ↔ SelRel z := by
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  refine Iff.trans (forall_congr' fun i => forall_congr' fun hi => tail_iff z cT1 u hu i hi) ?_
  have h1 : child u < 256 := by unfold child; split <;> omega
  simp only [tailR, show 168+u < 180 by omega, if_true, ev, show 168+u-168 = u by omega, show (168+u)%4 = u%4 by omega,
    col_ix z _ _ h1, col_ix z 167 _ (by omega), col_ix z (180+u%4) _ (by omega), BitVec.eq_of_getLsbD_eq_iff]
  show _ ↔ (_ → ∀ i, i < 64 → _ = (z (child u)).getLsbD i)
  cases (z 167).getLsbD (57 + u/2) <;> simp
theorem alu_iff : (∀ u, u < 72 → ∀ i, i < 64 → RowOk z (184+u) i) ↔ AluRel z := by
  have t := fun u hu i hi => tail_iff z cT2 u hu i hi
  let c : Nat → Bool := fun i => if i < 64 then (z 190).getLsbD i else (z 191).getLsbD 0
  have k := Word.carry_iff (z 188) (z 189) (cin z) c 64
  have r0 : ∀ i, i < 64 → (RowOk z 184 i ↔ (((z 188).getLsbD i ^^ c i) && ((z 189).getLsbD i ^^ c i)) = (c i ^^ c (i+1))) := by
    intro i hi; refine (t 0 (by omega) i hi).trans ?_
    by_cases h : i < 63
    · simp [tailR, ev, col_ix, c, hi, h, show i+1 < 64 by omega, -BitVec.getLsbD_eq_getElem]
    · simp [tailR, ev, col_ix, c, hi, h, show ¬ i+1 < 64 by omega, -BitVec.getLsbD_eq_getElem]
  have r1 : (∀ i, i < 64 → RowOk z 185 i) ↔ c 0 = cin z ∧ ∀ i, 2 ≤ i → (z 191).getLsbD i = false := by
    refine Iff.trans (forall_congr' fun i => forall_congr' fun hi => t 1 (by omega) i hi) ?_
    constructor
    · intro h; refine ⟨by simpa [tailR, ev, col_ix, c, cin, -BitVec.getLsbD_eq_getElem] using h 1 (by omega), fun i h2 => ?_⟩
      by_cases hi : i < 64
      · simpa [tailR, ev, col_ix, show i ≠ 0 by omega, show i ≠ 1 by omega, -BitVec.getLsbD_eq_getElem] using h i hi
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · intro h i hi
      by_cases a : i = 0
      · simp [tailR, ev, a]
      by_cases b : i = 1
      · simpa [tailR, ev, col_ix, c, cin, b, -BitVec.getLsbD_eq_getElem] using h.1
      · simpa [tailR, ev, col_ix, a, b, -BitVec.getLsbD_eq_getElem] using h.2 i (by omega)
  have r2 : (∀ i, i < 64 → RowOk z 186 i) ↔ z 192 = z 188 &&& z 189 := by
    rw [BitVec.eq_of_getLsbD_eq_iff]
    refine forall_congr' fun i => forall_congr' fun hi => (t 2 (by omega) i hi).trans ?_
    simp [tailR, ev, col_ix, eq_comm, -BitVec.getLsbD_eq_getElem]
  have r3 : ∀ u, u < 72 → 3 ≤ u → ∀ i, i < 64 → RowOk z (184+u) i := by
    intro u hu h3 i hi; rw [t u hu i hi]
    simp [tailR, ev, show ¬ 184+u < 180 by omega, show u ≠ 0 by omega, show 184+u ≠ 185 by omega, show 184+u ≠ 186 by omega]
  have k2 : (∀ i, i ≤ 64 → c i = BitVec.carry i (z 188) (z 189) (cin z)) ↔ z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool (cin z)).setWidth 64 ∧
      (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + (cin z).toNat ≥ 2 ^ 64) := by
    have c64 : BitVec.carry 64 (z 188) (z 189) (cin z) = decide ((z 188).toNat + (z 189).toNat + (cin z).toNat ≥ 2 ^ 64) := by
      unfold BitVec.carry; rw [Nat.mod_eq_of_lt (z 188).isLt, Nat.mod_eq_of_lt (z 189).isLt]
    have b : ∀ i, i < 64 → (c i = BitVec.carry i (z 188) (z 189) (cin z) ↔ (z 188 ^^^ z 189 ^^^ z 190).getLsbD i = (z 188 + z 189 + (BitVec.ofBool (cin z)).setWidth 64).getLsbD i) := by
      intro i hi; rw [BitVec.getLsbD_add_add_bool hi]; simp only [c, hi, if_true, BitVec.getLsbD_xor]
      cases (z 188).getLsbD i <;> cases (z 189).getLsbD i <;> cases (z 190).getLsbD i <;> cases BitVec.carry i (z 188) (z 189) (cin z) <;> simp
    rw [← c64, BitVec.eq_of_getLsbD_eq_iff]
    constructor
    · intro h; exact ⟨fun i hi => (b i hi).1 (h i (by omega)), h 64 (by omega)⟩
    · intro h i hi
      by_cases a : i < 64
      · exact (b i a).2 (h.1 i a)
      · rw [show i = 64 by omega]; exact h.2
  unfold AluRel
  constructor
  · intro h
    have a1 := r1.1 (h 1 (by omega))
    have := k2.1 (k.1 ⟨a1.1, fun i hi => (r0 i hi).1 (h 0 (by omega) i hi)⟩)
    exact ⟨this.1, this.2, a1.2, r2.1 (h 2 (by omega))⟩
  · rintro ⟨h1, h2, h3, h4⟩ u hu
    have := k.2 (k2.2 ⟨h1, h2⟩)
    by_cases a : 3 ≤ u
    · exact r3 u hu a
    · have : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact fun i hi => (r0 i hi).2 (this.2 i hi)
      · exact r1.2 ⟨this.1, h3⟩
      · exact r2.2 h4

/-- Exact characterisation of the solution set of the block matrices of the circuit. -/
theorem sat_iff : Sat z ↔ TraceRel z ∧ HashRel z ∧ SelRel z ∧ AluRel z := by
  rw [split, main_iff, sel_iff, alu_iff]
  exact and_congr_right fun h => by rw [out_iff z h]
/-- Soundness: with the constant bit set, the output words are the BLAKE3 compression of the input words. -/
theorem hash_sound (h : Sat z) (h1 : (z 167).getLsbD 56 = true) :
    halves z 368 8 = compress (halves z 352 8) (halves z 336 16) (z 166) (half z 334 &&& 0xff#32) (half z 335 &&& 0xff#32) := by
  have := ((sat_iff z).1 h).2.1
  unfold HashRel iv oneBit at this; simpa [h1, compress] using this
/-- With the constant bit clear: the same function with the four IV constants replaced by zero. -/
theorem hash_zero (h : Sat z) (h1 : (z 167).getLsbD 56 = false) :
    halves z 368 8 = compressIV (List.replicate 8 0#32) (halves z 352 8) (halves z 336 16) (z 166) (half z 334 &&& 0xff#32) (half z 335 &&& 0xff#32) := by
  have := ((sat_iff z).1 h).2.1
  have e : iv z = List.replicate 8 0#32 := by unfold iv oneBit; rw [h1]; rfl
  unfold HashRel at this; rwa [e] at this
theorem sel_sound (h : Sat z) : SelRel z := ((sat_iff z).1 h).2.2.1
theorem alu_sound (h : Sat z) : AluRel z := ((sat_iff z).1 h).2.2.2
end Block
#print axioms Block.sat_iff
#print axioms Block.hash_sound
