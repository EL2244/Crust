import NistP.Cores.P384Adx.Cases
import NistP.Cores.Common.Spec
import NistP.Cert.Shell.Basic
import NistP.Models.P384Adx.Digits
/-!
# [k] P: the choice of the 64 table entries

The inputs are the six words of the recoded scalar `K`, two copies of the sign mask, and the table (32 entries of
twelve words); the results are 64 rows of twelve words, the row of digit `i` at place `63 - i`.
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.P384Adx
open Isa NistP.Word NistP.Arith NistP.Shell

/-- The six bits of digit `i`, and the two masks. -/
def digitBits (i : Nat) : List Bits :=
  let p := 6 * i
  (if p % 64 + 6 ≤ 64 then [⟨p / 64, p % 64, 6⟩]
   else [⟨p / 64, p % 64, 64 - p % 64⟩, ⟨p / 64 + 1, 0, 6 - (64 - p % 64)⟩]) ++ [⟨6, 0, 64⟩, ⟨7, 0, 64⟩]

def caseOf (w : Nat) (m : Bool) : Nat := w + if m then 64 * (2 ^ 128 - 1) else 0

def digitCases : List Nat := (List.range 64).map (caseOf · false) ++ (List.range 64).map (caseOf · true)

def placeOf (w : Nat) : Nat := if 32 ≤ w then w - 32 else 31 - w

def flipOf (w : Nat) (m : Bool) (i : Nat) : Bool := (decide (w < 32) ^^ m) ^^ decide (i % 2 = 0 ∨ i = 63)

/-- `p - u` as the complement of `u` plus `p + 1`, for the six inputs from `t` on. -/
def negBody (t : Nat) : List Stmt :=
  [.op .xor (.n t) (.c (-1)) (.c 0), .op .xor (.n (t + 1)) (.c (-1)) (.c 0), .op .xor (.n (t + 2)) (.c (-1)) (.c 0),
   .op .xor (.n (t + 3)) (.c (-1)) (.c 0), .op .xor (.n (t + 4)) (.c (-1)) (.c 0), .op .xor (.n (t + 5)) (.c (-1)) (.c 0),
   .op .adc (.n 392) (.c 0x100000000) (.c 0), .op (.carry 64) (.n 392) (.c 0x100000000) (.c 0),
   .op .adc (.n 393) (.c 0xffffffff00000000) (.n 399), .op (.carry 64) (.n 393) (.c 0xffffffff00000000) (.n 399),
   .op .adc (.n 394) (.c (-2)) (.n 401), .op (.carry 64) (.n 394) (.c (-2)) (.n 401),
   .op .adc (.n 395) (.c (-1)) (.n 403), .op (.carry 64) (.n 395) (.c (-1)) (.n 403),
   .op .adc (.n 396) (.c (-1)) (.n 405), .op (.carry 64) (.n 396) (.c (-1)) (.n 405),
   .op .adc (.n 397) (.c (-1)) (.n 407), .op (.carry 64) (.n 397) (.c (-1)) (.n 407)]

def six (t : Nat) : List Atom := [.n t, .n (t + 1), .n (t + 2), .n (t + 3), .n (t + 4), .n (t + 5)]

/-- Entry `j` of the table, negated or not. -/
def entryFn (j : Nat) (neg : Bool) : Fn :=
  if neg then ⟨392, negBody (14 + 12 * j), six (8 + 12 * j) ++ [.n 398, .n 400, .n 402, .n 404, .n 406, .n 408]⟩
  else ⟨392, [], six (8 + 12 * j) ++ six (14 + 12 * j)⟩

def rowFn (i v : Nat) : Fn := entryFn (placeOf (v % 64)) (flipOf (v % 64) (decide (64 ≤ v)) i)

def rowOuts (i : Nat) : List Nat := (List.range 12).map (12 * (63 - i) + ·)

def selectOk (f : Fn) : Bool := rowsOk f 64 rowOuts digitBits (fun _ => digitCases) rowFn

abbrev pp : Nat := 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

theorem six_eval (σ : Nat → W) (t : Nat) : (six t).map (·.eval σ) = seg σ t 6 := rfl

theorem neg_words {F : Calls} {σ : Nat → W} {t : Nat} (hs : Sat F σ 392 (negBody t)) (hu : wv (seg σ t 6) ≤ pp) :
    wv [σ 398, σ 400, σ 402, σ 404, σ 406, σ 408] + wv (seg σ t 6) = pp := by
  simp only [negBody, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at hs
  obtain ⟨x0, x1, x2, x3, x4, x5, a0, c0, a1, c1, a2, c2, a3, c3, a4, c4, a5, c5, -⟩ := hs
  have x0 := n_not x0 rfl; have x1 := n_not x1 rfl; have x2 := n_not x2 rfl
  have x3 := n_not x3 rfl; have x4 := n_not x4 rfl; have x5 := n_not x5 rfl
  have b0 := n_adc_carry a0 c0 (by decide)
  have b1 := n_adc_carry a1 c1 b0.2
  have b2 := n_adc_carry a2 c2 b1.2
  have b3 := n_adc_carry a3 c3 b2.2
  have b4 := n_adc_carry a4 c4 b3.2
  have b5 := n_adc_carry a5 c5 b4.2
  clear a0 c0 a1 c1 a2 c2 a3 c3 a4 c4 a5 c5
  have h5 := (σ 408).isLt
  have h4 := (σ 406).isLt; have h3 := (σ 404).isLt; have h2 := (σ 402).isLt
  have h1 := (σ 400).isLt; have h0 := (σ 398).isLt
  simp only [seg, val, pp, Nat.add_assoc, Nat.reduceAdd, Nat.reducePow, Nat.mul_zero, Nat.add_zero, BitVec.reduceToNat,
    BitVec.reduceNeg, Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul] at *
  obtain ⟨b5, h⟩ := b5
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> rw [h] at b5 <;> omega

theorem entryFn_eval (F : Calls) (x : List W) {j : Nat} (hj : j < 32) (neg : Bool)
    (hu : wv (sub x (14 + 12 * j) 6) ≤ pp) :
    ∃ y, (entryFn j neg).eval F x = sub x (8 + 12 * j) 6 ++ y ∧ y.length = 6 ∧
      if neg then wv y + wv (sub x (14 + 12 * j) 6) = pp else y = sub x (14 + 12 * j) 6 := by
  have hin := fun i h => (entryFn j neg).nodes_in F x i h
  have hn : (entryFn j neg).nIn = 392 := by unfold entryFn; split <;> rfl
  have hw : wfBody (entryFn j neg).nIn (entryFn j neg).body = true :=
    (by decide +kernel : ∀ j < 32, ∀ neg, wfBody (entryFn j neg).nIn (entryFn j neg).body = true) j hj neg
  have hs := (entryFn j neg).nodes_sat F x hw
  rw [hn] at hin hs
  unfold Fn.eval
  generalize (entryFn j neg).nodes F.fn x = σ at hin hs
  have e (t : Nat) (h : t + 6 ≤ 392) : seg σ t 6 = sub x t 6 := seg_congr fun k hk => hin _ (by omega)
  rw [← e _ (by omega)] at hu
  rw [← e _ (by omega), ← e _ (by omega)]
  cases neg
  · exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, neg_words hs hu⟩

theorem digitBits_val (x : List W) (m : Bool) (h6 : (x.getD 6 0).toNat = if m then 2 ^ 64 - 1 else 0)
    (h7 : x.getD 7 0 = x.getD 6 0) {i : Nat} (hi : i < 64) :
    bitsVal x (digitBits i) = caseOf (wv (sub x 0 6) / 64 ^ i % 64) m := by
  have := (x.getD 0 0).isLt; have := (x.getD 1 0).isLt; have := (x.getD 2 0).isLt
  have := (x.getD 3 0).isLt; have := (x.getD 4 0).isLt; have := (x.getD 5 0).isLt
  have e : catNat (x.getD · 0) [⟨.n 6, 0, 64⟩, ⟨.n 7, 0, 64⟩] * 64 = if m then 64 * (2 ^ 128 - 1) else 0 := by
    simp only [catNat, Atom.eval, h7, h6]; cases m <;> rfl
  rw [caseOf, ← e]
  interval_cases i <;>
    simp only [bitsVal, digitBits, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceDiv, Nat.reduceSub,
      ite_true, ite_false, List.cons_append, List.nil_append, List.map, Bits.slice, Nat.le_refl] <;>
    rw [catNat] <;> (try rw [show ∀ a b c : Slice, catNat (x.getD · 0) [a, b, c] =
      ((a.src.eval (x.getD · 0)).toNat >>> a.lo) % 2 ^ a.len + 2 ^ a.len * catNat (x.getD · 0) [b, c] from fun _ _ _ => rfl]) <;>
    generalize catNat _ _ = c <;>
    simp only [sub, seg, val, Atom.eval, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceAdd] <;> omega

theorem rowOuts_sub (y : List W) (i : Nat) : (rowOuts i).map (y.getD · 0) = sub y (12 * (63 - i)) 6 ++ sub y (12 * (63 - i) + 6) 6 := by
  simp only [rowOuts, sub, seg, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Nat.add_assoc,
    Nat.reduceAdd, Nat.add_zero]

/-- The words of the row for digit `i`. -/
theorem select_words {f : Fn} (h : selectOk f = true) (F : Calls) (x : List W) (m : Bool)
    (h6 : (x.getD 6 0).toNat = if m then 2 ^ 64 - 1 else 0) (h7 : x.getD 7 0 = x.getD 6 0)
    (hu : ∀ j < 32, wv (sub x (14 + 12 * j) 6) ≤ pp) {i : Nat} (hi : i < 64) :
    let w := wv (sub x 0 6) / 64 ^ i % 64
    let y := f.eval F x
    sub y (12 * (63 - i)) 6 = sub x (8 + 12 * placeOf w) 6 ∧
      if flipOf w m i then wv (sub y (12 * (63 - i) + 6) 6) + wv (sub x (14 + 12 * placeOf w) 6) = pp
      else sub y (12 * (63 - i) + 6) 6 = sub x (14 + 12 * placeOf w) 6 := by
  intro w y
  have hw : w < 64 := Nat.mod_lt _ (by decide)
  have hv := digitBits_val x m h6 h7 hi
  have := rowsOk_sound (F := F) h x i hi (by
    rw [hv]; cases m <;> simp only [digitCases, List.mem_append, List.mem_map, List.mem_range]
    · exact .inl ⟨_, hw, rfl⟩
    · exact .inr ⟨_, hw, rfl⟩)
  have e1 : caseOf w m % 64 = w := by unfold caseOf; split <;> omega
  have e2 : decide (64 ≤ caseOf w m) = m := by
    unfold caseOf; cases m <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  have hp : placeOf w < 32 := by unfold placeOf; split <;> omega
  rw [hv, rowOuts_sub, rowFn, e1, e2] at this
  obtain ⟨z, e, hz, hr⟩ := entryFn_eval F x hp (flipOf w m i) (hu _ hp)
  obtain ⟨a, b⟩ := List.append_inj (this.trans e) rfl
  exact ⟨a, b ▸ hr⟩

/-! ## As a stage -/

def canon (s : Nat) : Fe × Rng := (limbs 64 s 6, ⟨0, params384.p - 1⟩)

def upto (s : Nat) : Fe × Rng := (limbs 64 s 6, ⟨0, params384.p⟩)

/-- The recoded scalar and the sign of the result. -/
def digitsSide : Side :=
  { words := [(6, ⟨-1, 0⟩), (7, ⟨-1, 0⟩)], sums := [canon 0, ([(6, 1), (7, -1)], ⟨0, 0⟩)], elems := [limbs 64 0 6, [(6, -1)]] }

def selectIn : Side :=
  { digitsSide with
    sums := digitsSide.sums ++ (List.range 64).map fun j => upto (8 + 6 * j)
    elems := digitsSide.elems ++ (List.range 64).map fun j => limbs 64 (8 + 6 * j) 6 }

def selectOut : Side := { words := [], sums := [upto 0], elems := (List.range 128).map fun j => limbs 64 (6 * j) 6 }

def Selects (a b : List (ZMod params384.p)) : Prop :=
  ∀ i < 64, ∀ m : Bool, a.getD 1 0 = (if m then 1 else 0) →
    let w := (a.getD 0 0).val / 64 ^ i % 64
    b.getD (2 * (63 - i)) 0 = a.getD (2 + 2 * placeOf w) 0 ∧
    b.getD (2 * (63 - i) + 1) 0 = if flipOf w m i then -a.getD (3 + 2 * placeOf w) 0 else a.getD (3 + 2 * placeOf w) 0

theorem limbs_val {rs : Ranges} (x : List W) {s : Nat} (hs : s + 6 < 2 ^ 24) (h : ∀ j < 6, (rs.get (s + j)).lo = 0) :
    (limbs 64 s 6).val rs x = (wv (sub x s 6) : Nat) := by
  have e (j : Nat) (hj : j < 6) : rs.int x (s + j) = ((x.getD (s + j) 0).toNat : Int) := by
    rw [Ranges.int_lt _ _ (show s + j < vbase from Nat.lt_trans (by omega) hs), h j hj]
    have := (x.getD (s + j) 0).isLt
    unfold dec; omega
  simp only [limbs, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Fe.val,
    show rs.int x s = _ from e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), sub, seg, val,
    Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  push_cast; ring

theorem digits_lo {j : Nat} (h : j < 6 ∨ 8 ≤ j) : (digitsSide.words.get j).lo = 0 := by
  have h6 : (j == 6) = false := by simp; omega
  have h7 : (j == 7) = false := by simp; omega
  simp only [digitsSide, Ranges.get, List.lookup, h6, h7]; rfl

theorem mask_word {x : List W} (h : digitsSide.words.int x 6 ≤ 0) (h' : digitsSide.words.int x 7 ≤ 0)
    (e : digitsSide.words.int x 6 = digitsSide.words.int x 7) :
    x.getD 7 0 = x.getD 6 0 ∧ ∃ m : Bool, (x.getD 6 0).toNat = (if m then 2 ^ 64 - 1 else 0) ∧
      digitsSide.words.int x 6 = if m then -1 else 0 := by
  rw [Ranges.int_lt _ _ (by decide)] at h h' ⊢
  rw [Ranges.int_lt _ _ (by decide), Ranges.int_lt _ _ (by decide)] at e
  have := (x.getD 6 0).isLt; have := (x.getD 7 0).isLt
  change dec (-1) _ ≤ _ at h h'
  change dec (-1) _ = dec (-1) _ at e
  unfold dec at h h' e
  refine ⟨BitVec.eq_of_toNat_eq (by omega), ?_⟩
  by_cases z : (x.getD 6 0).toNat = 0
  · exact ⟨false, z, show dec (-1) _ = 0 by unfold dec; omega⟩
  · exact ⟨true, show _ = 2 ^ 64 - 1 by omega, show dec (-1) _ = -1 by unfold dec; omega⟩

theorem flag_inj {a b : Bool} (h : (if a then 1 else 0 : ZMod params384.p) = if b then 1 else 0) : a = b := by
  have : (1 : ZMod params384.p) ≠ 0 := one_ne_zero (α := P384.F)
  cases a <;> cases b
  · rfl
  · exact absurd h.symm this
  · exact absurd h this
  · rfl

theorem select_meets {f : Fn} (h : selectOk f = true) (F : Calls) :
    Meets params384.p selectIn selectOut (f.eval F) Selects := by
  intro x hx
  have hp : params384.p = pp := rfl
  have val_in (s : Nat) (hs : s = 0 ∨ (8 ≤ s ∧ s < 400)) : (limbs 64 s 6).val selectIn.words x = (wv (sub x s 6) : Nat) :=
    limbs_val x (by omega) fun j hj => digits_lo (by omega)
  have val_out (y : List W) (s : Nat) (hs : s < 800) : (limbs 64 s 6).val selectOut.words y = (wv (sub y s 6) : Nat) :=
    limbs_val y (by omega) fun j hj => rfl
  have lt (s : Nat) (hs : s = 0 ∨ (8 ≤ s ∧ s < 400)) (hm : canon s ∈ selectIn.sums) : wv (sub x s 6) < pp := by
    have := (hx.2.1 _ hm).2
    rw [canon, val_in s hs, hp] at this
    change ((wv (sub x s 6) : Nat) : Int) ≤ (pp : Nat) - 1 at this
    omega
  have tab (j : Nat) (hj : j < 64) : wv (sub x (8 + 6 * j) 6) ≤ pp := by
    have := (hx.2.1 (upto (8 + 6 * j)) (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))).2
    rw [upto, val_in _ (by omega), hp] at this
    change ((wv (sub x (8 + 6 * j) 6) : Nat) : Int) ≤ (pp : Nat) at this
    omega
  have tie := hx.2.1 ([(6, 1), (7, -1)], ⟨0, 0⟩) (List.mem_append_left _ (by simp [digitsSide]))
  obtain ⟨h7, m, h6, hm⟩ := mask_word (hx.1 (6, ⟨-1, 0⟩) (by simp [selectIn, digitsSide]))
    (hx.1 (7, ⟨-1, 0⟩) (by simp [selectIn, digitsSide])) (by
      simp only [Fe.val] at tie; change _ ≤ 1 * digitsSide.words.int x 6 + (-1 * digitsSide.words.int x 7 + 0) ∧
        1 * digitsSide.words.int x 6 + (-1 * digitsSide.words.int x 7 + 0) ≤ _ at tie; omega)
  have key := fun i hi => select_words h F x m h6 h7 (fun j hj => by
    have := tab (2 * j + 1) (by omega); rwa [show 8 + 6 * (2 * j + 1) = 14 + 12 * j by omega] at this) (i := i) hi
  have hpl (w : Nat) (hw : w < 64) : placeOf w < 32 := by unfold placeOf; split <;> omega
  have ein (j : Nat) (hj : j < 64) : (selectIn.res params384.p x).getD (2 + j) 0 = (wv (sub x (8 + 6 * j) 6) : Nat) := by
    have : selectIn.elems[2 + j]? = some (limbs 64 (8 + 6 * j) 6) := by
      simp only [selectIn, digitsSide, List.cons_append, List.nil_append, Nat.add_comm 2 j, List.getElem?_cons_succ,
        List.getElem?_map, List.getElem?_range hj, Option.map_some]
    simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
    rw [val_in _ (by omega), Int.cast_natCast]
  have eout (y : List W) (j : Nat) (hj : j < 128) : (selectOut.res params384.p y).getD j 0 = (wv (sub y (6 * j) 6) : Nat) := by
    have : selectOut.elems[j]? = some (limbs 64 (6 * j) 6) := by
      simp only [selectOut, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
    rw [val_out _ _ (by omega), Int.cast_natCast]
  refine ⟨⟨fun e he => (nomatch he), fun e he => ?_, fun e he => (nomatch he), fun e he => (nomatch he)⟩, fun i hi m' hm' => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have := (key 63 (by decide)).1
    have hw := hpl _ (Nat.mod_lt (wv (sub x 0 6) / 64 ^ 63) (by decide))
    have := tab (2 * placeOf (wv (sub x 0 6) / 64 ^ 63 % 64)) (by omega)
    rw [show ∀ j, 8 + 6 * (2 * j) = 8 + 12 * j by omega, ← (key 63 (by decide)).1] at this
    rw [upto, val_out _ _ (by decide), hp]
    change (0 : Int) ≤ _ ∧ _ ≤ ((pp : Nat) : Int)
    simp only [Nat.sub_self, Nat.mul_zero] at this
    omega
  · have e0 : ((selectIn.res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
      change (((limbs 64 0 6).val selectIn.words x : Int) : ZMod params384.p).val = _
      rw [val_in 0 (.inl rfl), Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) (lt 0 (.inl rfl) (List.mem_append_left _ (by simp [digitsSide])))]
    have e1 : (selectIn.res params384.p x).getD 1 0 = if m then 1 else 0 := by
      change ((-1 * digitsSide.words.int x 6 + 0 : Int) : ZMod params384.p) = _
      rw [hm]; cases m <;> simp
    have : m' = m := flag_inj (hm'.symm.trans e1)
    subst this
    intro w
    have hw : w = wv (sub x 0 6) / 64 ^ i % 64 := by rw [← e0]
    have hw' := hpl w (hw ▸ Nat.mod_lt _ (by decide))
    obtain ⟨k1, k2⟩ := key i hi
    rw [← hw] at k1 k2
    rw [eout _ _ (by omega), eout _ _ (by omega), ein _ (by omega), show 3 + 2 * placeOf w = 2 + (2 * placeOf w + 1) by omega,
      ein _ (by omega), show 6 * (2 * (63 - i)) = 12 * (63 - i) by omega, show 6 * (2 * (63 - i) + 1) = 12 * (63 - i) + 6 by omega,
      show 8 + 6 * (2 * placeOf w) = 8 + 12 * placeOf w by omega, show 8 + 6 * (2 * placeOf w + 1) = 14 + 12 * placeOf w by omega, k1]
    refine ⟨rfl, ?_⟩
    split <;> rename_i hf
    · rw [ite_eq_left hf] at k2
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, k2]; exact ZMod.natCast_self _
    · rw [ite_eq_right hf] at k2; rw [k2]

end NistP.Cores.P384Adx
