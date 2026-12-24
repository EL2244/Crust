import NistP.Cores.P384Adx.Recode
/-!
# [k] P: the choice of the 64 table entries, by planes of bytes

The inputs are the six words of the recoded scalar, a word that doesn't count, the sign mask, and the table (32 entries of
twelve words, the y-coordinates with the offset `H`); the results are 64 rows of twelve words, the row of digit `i` at slot `63 - i`.
A y-coordinate is negated by its complement: `2 H + 1 = 2 ^ 384 - p`.
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.A64P384
open Isa NistP.Word NistP.Arith NistP.Shell NistP.Cores.P384Adx

def H : Nat := 0x800000007fffffffffffffff80000000

theorem two_H : 2 * H + 1 + pp = 2 ^ 384 := by decide

/-- The complement of the six inputs from `t` on, in a function of `n` inputs. -/
def notBody (t : Nat) : List Stmt := (List.range 6).map fun i => .op .xor (.n (t + i)) (.c (-1)) (.c 0)

/-- The twelve inputs from `t` on, the last six complemented or not. -/
def twelve (n t : Nat) (neg : Bool) : Fn :=
  if neg then ⟨n, notBody (t + 6), six t ++ six n⟩ else ⟨n, [], six t ++ six (t + 6)⟩

theorem twelve_eval (F : Calls) (x : List W) {n t : Nat} (ht : t + 12 ≤ n) (neg : Bool) :
    ∃ y, (twelve n t neg).eval F x = sub x t 6 ++ y ∧ y.length = 6 ∧
      if neg then wv y + wv (sub x (t + 6) 6) + 1 = 2 ^ 384 else y = sub x (t + 6) 6 := by
  have hin := fun i h => (twelve n t neg).nodes_in F x i h
  have hn : (twelve n t neg).nIn = n := by unfold twelve; split <;> rfl
  have hw : wfBody (twelve n t neg).nIn (twelve n t neg).body = true := by
    rw [hn]; unfold twelve; split
    · simp [notBody, List.range_succ, wfBody, Stmt.atoms, Atom.lt, Stmt.width]
      omega
    · rfl
  have hs := (twelve n t neg).nodes_sat F x hw
  rw [hn] at hin hs
  unfold Fn.eval
  generalize (twelve n t neg).nodes F.fn x = σ at hin hs
  have e (s : Nat) (h : s + 6 ≤ n) : seg σ s 6 = sub x s 6 := seg_congr fun k hk => hin _ (by omega)
  rw [← e _ (by omega), ← e _ (by omega)]
  cases neg
  · exact ⟨_, rfl, rfl, rfl⟩
  · refine ⟨seg σ n 6, rfl, rfl, ?_⟩
    simp only [twelve, ite_true, notBody, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Sat, Stmt.Sat,
      Stmt.width, Atom.eval] at hs
    obtain ⟨x0, x1, x2, x3, x4, x5, -⟩ := hs
    have x0 := n_not x0 rfl; have x1 := n_not x1 rfl; have x2 := n_not x2 rfl
    have x3 := n_not x3 rfl; have x4 := n_not x4 rfl; have x5 := n_not x5 rfl
    simp only [seg, val, ite_true, Nat.add_assoc, Nat.reduceAdd, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at *
    omega

/-- The six bits of digit `i`, and the mask. -/
def digitBits (i : Nat) : List Bits :=
  let p := 6 * i
  (if p % 64 + 6 ≤ 64 then [⟨p / 64, p % 64, 6⟩]
   else [⟨p / 64, p % 64, 64 - p % 64⟩, ⟨p / 64 + 1, 0, 6 - (64 - p % 64)⟩]) ++ [⟨7, 0, 64⟩]

def caseOf (w : Nat) (m : Bool) : Nat := w + if m then 64 * (2 ^ 64 - 1) else 0

def digitCases : List Nat := (List.range 64).map (caseOf · false) ++ (List.range 64).map (caseOf · true)

def rowFn (i v : Nat) : Fn := twelve 392 (8 + 12 * placeOf (v % 64)) (flipOf (v % 64) (decide (64 ≤ v)) i)

def selectOk (f : Fn) : Bool := rowsOk f 64 rowOuts digitBits (fun _ => digitCases) rowFn

theorem digitBits_val (x : List W) (m : Bool) (h7 : (x.getD 7 0).toNat = if m then 2 ^ 64 - 1 else 0) {i : Nat} (hi : i < 64) :
    bitsVal x (digitBits i) = caseOf (wv (sub x 0 6) / 64 ^ i % 64) m := by
  have := (x.getD 0 0).isLt; have := (x.getD 1 0).isLt; have := (x.getD 2 0).isLt
  have := (x.getD 3 0).isLt; have := (x.getD 4 0).isLt; have := (x.getD 5 0).isLt
  have e : catNat (x.getD · 0) [⟨.n 7, 0, 64⟩] * 64 = if m then 64 * (2 ^ 64 - 1) else 0 := by
    simp only [catNat, Atom.eval, h7]; cases m <;> rfl
  rw [caseOf, ← e]
  interval_cases i <;>
    simp only [bitsVal, digitBits, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceDiv, Nat.reduceSub,
      ite_true, ite_false, List.cons_append, List.nil_append, List.map, Bits.slice, Nat.le_refl] <;>
    rw [catNat] <;> (try rw [show ∀ a b : Slice, catNat (x.getD · 0) [a, b] =
      ((a.src.eval (x.getD · 0)).toNat >>> a.lo) % 2 ^ a.len + 2 ^ a.len * catNat (x.getD · 0) [b] from fun _ _ => rfl]) <;>
    generalize catNat _ _ = c <;>
    simp only [sub, seg, val, Atom.eval, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceAdd] <;> omega

theorem select_words {f : Fn} (h : selectOk f = true) (F : Calls) (x : List W) (m : Bool)
    (h7 : (x.getD 7 0).toNat = if m then 2 ^ 64 - 1 else 0) {i : Nat} (hi : i < 64) :
    let w := wv (sub x 0 6) / 64 ^ i % 64
    let y := f.eval F x
    sub y (12 * (63 - i)) 6 = sub x (8 + 12 * placeOf w) 6 ∧
      if flipOf w m i then wv (sub y (12 * (63 - i) + 6) 6) + wv (sub x (14 + 12 * placeOf w) 6) + 1 = 2 ^ 384
      else sub y (12 * (63 - i) + 6) 6 = sub x (14 + 12 * placeOf w) 6 := by
  intro w y
  have hw : w < 64 := Nat.mod_lt _ (by decide)
  have hv := digitBits_val x m h7 hi
  have := rowsOk_sound (F := F) h x i hi (by
    rw [hv]; cases m <;> simp only [digitCases, List.mem_append, List.mem_map, List.mem_range]
    · exact .inl ⟨_, hw, rfl⟩
    · exact .inr ⟨_, hw, rfl⟩)
  have e1 : caseOf w m % 64 = w := by unfold caseOf; split <;> omega
  have e2 : decide (64 ≤ caseOf w m) = m := by
    unfold caseOf; cases m <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  have hp : placeOf w < 32 := by unfold placeOf; split <;> omega
  rw [hv, rowOuts_sub, rowFn, e1, e2] at this
  obtain ⟨z, e, hz, hr⟩ := twelve_eval F x (n := 392) (t := 8 + 12 * placeOf w) (by omega) (flipOf w m i)
  obtain ⟨a, b⟩ := List.append_inj (this.trans e) rfl
  rw [show 8 + 12 * placeOf w + 6 = 14 + 12 * placeOf w by omega] at hr
  exact ⟨a, b ▸ hr⟩

/-! ## As a stage -/

/-- An element of at most `p`, and one with the offset. -/
def tight (s : Nat) : Fe × Rng := (limbs 64 s 6, ⟨0, params384.p⟩)
def shifted (s : Nat) : Fe × Rng := (limbs 64 s 6, ⟨H, H + params384.p⟩)

/-- `n` points from word `s` on. -/
def points (s n : Nat) : List (Fe × Rng) := (List.range n).flatMap fun j => [tight (s + 12 * j), shifted (s + 12 * j + 6)]

theorem mem_points {s n : Nat} {e} : e ∈ points s n ↔ ∃ j < n, e = tight (s + 12 * j) ∨ e = shifted (s + 12 * j + 6) := by
  simp [points]

def selectIn : Side :=
  { words := [(7, ⟨-1, 0⟩)], sums := canon 0 :: points 8 32
    elems := limbs 64 0 6 :: [(7, -1)] :: (List.range 64).map fun j => limbs 64 (8 + 6 * j) 6 }

def selectOut : Side := { words := [], sums := points 0 64, elems := (List.range 128).map fun j => limbs 64 (6 * j) 6 }

def Selects (a b : List (ZMod params384.p)) : Prop :=
  ∀ i < 64, ∀ m : Bool, a.getD 1 0 = (if m then 1 else 0) →
    let w := (a.getD 0 0).val / 64 ^ i % 64
    b.getD (2 * (63 - i)) 0 = a.getD (2 + 2 * placeOf w) 0 ∧
    b.getD (2 * (63 - i) + 1) 0 - H = if flipOf w m i then -(a.getD (3 + 2 * placeOf w) 0 - H) else a.getD (3 + 2 * placeOf w) 0 - H

theorem mask_of {rs : Ranges} {x : List W} {j : Nat} (hj : j < vbase) (lo : (rs.get j).lo = -1) (h : rs.int x j ≤ 0) :
    ∃ m : Bool, (x.getD j 0).toNat = (if m then 2 ^ 64 - 1 else 0) ∧ rs.int x j = if m then -1 else 0 := by
  rw [Ranges.int_lt _ _ hj, lo] at h ⊢
  have := (x.getD j 0).isLt
  unfold dec at h ⊢
  by_cases z : (x.getD j 0).toNat = 0
  · exact ⟨false, z, by simp only [Bool.false_eq_true, ite_false]; omega⟩
  · exact ⟨true, show _ = 2 ^ 64 - 1 by omega, by simp only [ite_true]; omega⟩

/-- The complement of `u + H` stands for `-u + H`. -/
theorem complement {a b : Nat} (h : a + b + 1 = 2 ^ 384) : (a : ZMod params384.p) - H = -((b : ZMod params384.p) - H) := by
  have e : ((a + b + 1 : Nat) : ZMod params384.p) = ((2 * H + 1 + pp : Nat) : ZMod params384.p) := by rw [h, two_H]
  have z : ((pp : Nat) : ZMod params384.p) = 0 := ZMod.natCast_self _
  rw [Nat.cast_add _ pp, z] at e
  push_cast at e
  linear_combination e

theorem select_meets {f : Fn} (h : selectOk f = true) (F : Calls) :
    Meets params384.p selectIn selectOut (f.eval F) Selects := by
  intro x hx
  have hp : params384.p = pp := rfl
  have lo {j : Nat} (h : j ≠ 7) : (selectIn.words.get j).lo = 0 := by
    have h7 : (j == 7) = false := by simpa using h
    simp only [selectIn, Ranges.get, List.lookup, h7]; rfl
  have val_in (s : Nat) (hs : s = 0 ∨ (8 ≤ s ∧ s < 400)) : (limbs 64 s 6).val selectIn.words x = (wv (sub x s 6) : Nat) :=
    limbs_val x (by omega) fun j hj => lo (by omega)
  have val_out (y : List W) (s : Nat) (hs : s < 800) : (limbs 64 s 6).val selectOut.words y = (wv (sub y s 6) : Nat) :=
    limbs_val y (by omega) fun j hj => rfl
  have lt0 : wv (sub x 0 6) < pp := by
    have := (hx.2.1 _ (List.mem_cons_self ..)).2
    rw [canon, val_in 0 (.inl rfl), hp] at this
    change ((wv (sub x 0 6) : Nat) : Int) ≤ (pp : Nat) - 1 at this
    omega
  have tx (j : Nat) (hj : j < 32) : wv (sub x (8 + 12 * j) 6) ≤ pp := by
    have := (hx.2.1 _ (List.mem_cons_of_mem _ (mem_points.2 ⟨j, hj, .inl rfl⟩))).2
    rw [tight, val_in _ (by omega), hp] at this
    exact Int.ofNat_le.1 this
  have tv (j : Nat) (hj : j < 32) : H ≤ wv (sub x (14 + 12 * j) 6) ∧ wv (sub x (14 + 12 * j) 6) ≤ H + pp := by
    have := hx.2.1 _ (List.mem_cons_of_mem _ (mem_points.2 ⟨j, hj, .inr rfl⟩))
    rw [shifted, show 8 + 12 * j + 6 = 14 + 12 * j by omega, val_in _ (by omega), hp] at this
    change (H : Int) ≤ _ ∧ _ ≤ (H : Int) + (pp : Nat) at this
    omega
  obtain ⟨m, h7, hm⟩ := mask_of (rs := selectIn.words) (x := x) (j := 7) (by decide) rfl (hx.1 (7, ⟨-1, 0⟩) (List.mem_singleton_self _))
  have key := fun i hi => select_words h F x m h7 (i := i) hi
  have hpl (w : Nat) (hw : w < 64) : placeOf w < 32 := by unfold placeOf; split <;> omega
  have ein (j : Nat) (hj : j < 64) : (selectIn.res params384.p x).getD (2 + j) 0 = (wv (sub x (8 + 6 * j) 6) : Nat) := by
    have : selectIn.elems[2 + j]? = some (limbs 64 (8 + 6 * j) 6) := by
      simp only [selectIn, Nat.add_comm 2 j, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
    rw [val_in _ (by omega), Int.cast_natCast]
  have eout (y : List W) (j : Nat) (hj : j < 128) : (selectOut.res params384.p y).getD j 0 = (wv (sub y (6 * j) 6) : Nat) := by
    have : selectOut.elems[j]? = some (limbs 64 (6 * j) 6) := by
      simp only [selectOut, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, this, Option.map_some, Option.getD_some]
    rw [val_out _ _ (by omega), Int.cast_natCast]
  refine ⟨⟨fun e he => (nomatch he), fun e he => ?_, fun e he => (nomatch he), fun e he => (nomatch he)⟩, fun i hi m' hm' => ?_⟩
  · obtain ⟨j, hj, he⟩ := mem_points.1 he
    obtain ⟨k1, k2⟩ := key (63 - j) (by omega)
    have hw := hpl _ (Nat.mod_lt (wv (sub x 0 6) / 64 ^ (63 - j)) (by decide))
    rw [show 63 - (63 - j) = j by omega] at k1 k2
    have a := tx _ hw
    have b := tv _ hw
    have := two_H
    rcases he with rfl | rfl
    · rw [tight, Nat.zero_add, val_out _ _ (by omega), k1, hp]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 a⟩
    · rw [shifted, Nat.zero_add, val_out _ _ (by omega), hp]
      change (H : Int) ≤ _ ∧ _ ≤ (H : Int) + (pp : Nat)
      split at k2
      · omega
      · rw [k2]; omega
  · have e0 : ((selectIn.res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
      change (((limbs 64 0 6).val selectIn.words x : Int) : ZMod params384.p).val = _
      rw [val_in 0 (.inl rfl), Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) lt0]
    have e1 : (selectIn.res params384.p x).getD 1 0 = if m then 1 else 0 := by
      change ((-1 * selectIn.words.int x 7 + 0 : Int) : ZMod params384.p) = _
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
      exact complement k2
    · rw [ite_eq_right hf] at k2; rw [k2]

end NistP.Cores.A64P384
