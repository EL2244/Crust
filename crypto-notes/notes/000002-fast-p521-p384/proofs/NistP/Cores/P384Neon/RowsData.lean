-- Split by tools-kernel/intree.py.
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.P384Neon.Digits
import NistP.Cores.P521Neon.RowsData
import NistP.Kernel.Cert
/-!
# P-384 in NEON lanes: the choice of the 64 rows of [k]P

A row holds `y - H` and `x`, where `2 H` has all limbs 1, so that the complement of the limbs negates `y`.
-/
set_option exponentiation.threshold 800
set_option maxRecDepth 4000
namespace NistP.Cores.P384Neon
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Lanes NistP.Shell NistP.Cores.P384Adx

theorem els_words {rs n d e} (h : e ∈ (els rs n d).words) : e ∈ d.words ∨ ∃ j < rs.length, ∃ i < 14, e.1 = n + 14 * j + i := by
  simp only [els, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with h | ⟨⟨r, j⟩, h, i, hi, rfl⟩
  · exact .inl h
  · exact .inr ⟨j, by have := List.mem_zipIdx h; omega, i, hi, rfl⟩

theorem els_word {rs n d j i} (hj : j < rs.length) (hi : i < 14) : ∃ r, (n + 14 * j + i, r) ∈ (els rs n d).words :=
  ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨(rs[j], j), List.mem_zipIdx_iff_getElem?.2 (by simp), List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)⟩

/-- The number that the limbs `a` stand for. -/
def total (a : Nat → Int) : Int := ((List.range 14).map fun i => weight i * a i).sum

theorem els_res (m : Nat) {rs n d j} (hj : j < rs.length) (y : List W) :
    ((els rs n d).res m y).getD (d.elems.length + j) 0 = (total fun i => (els rs n d).words.int y (n + 14 * j + i) : Int) := by
  have e : (els rs n d).elems[d.elems.length + j]? = some (el (n + 14 * j)) := by simp [els, hj]
  simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, Option.getD_some]
  simp [el, total, List.range_succ, Fe.val]

theorem total_congr {a b : Nat → Int} (h : ∀ i < 14, a i = b i) : total a = total b :=
  congrArg List.sum (List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)])

valued H : Int := total (fun _ => 1) * ((params384.p + 1) / 2) % params384.p

theorem total_not (a : Nat → Int) : ((total fun i => -1 - a i : Int) : ZMod params384.p) + H = -((total a : Int) + H) := by
  have e : total (fun i => -1 - a i) = -total a - total fun _ => 1 := by simp only [total, List.range_succ]; simp; ring
  have : ((2 * H - total fun _ => 1 : Int) : ZMod params384.p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by decide +kernel)
  rw [e]; push_cast at this ⊢; linear_combination this

theorem jac_scaled {A : P384.Point} {X Y Z X' Y' Z' : ZMod params384.p} (h : Rep.jac A X Y Z) (e1 : X' = (R : Int) ^ 2 * X) (e2 : Y' = (R : Int) ^ 3 * Y)
    (e3 : Z' = (R : Int) * Z) : Rep.jac A X' Y' Z' := by
  have key : ∀ {c d X Y Z : P384.F}, c * d = 1 → Rep.jac A X Y Z → Rep.jac A (c ^ 2 * X) (c ^ 3 * Y) (c * Z) := fun hc ⟨x, y, r, hZ, eX, eY⟩ =>
    ⟨x, y, r, mul_ne_zero (left_ne_zero_of_mul_eq_one hc) hZ, by rw [eX]; ring, by rw [eY]; ring⟩
  subst e1 e2 e3
  exact key R_invR h

def place (w : Nat) : Nat := if 32 ≤ w then w - 32 else 31 - w

/-- The six bits of digit `i`. -/
def digitAt (i : Nat) : List Bits :=
  let p := 6 * i
  if p % 64 + 6 ≤ 64 then [⟨p / 64, p % 64, 6⟩] else [⟨p / 64, p % 64, 64 - p % 64⟩, ⟨p / 64 + 1, 0, 6 - (64 - p % 64)⟩]

theorem digitAt_val (x : List W) {i : Nat} (hi : i < 64) : bitsVal x (digitAt i) = wv (sub x 0 6) / 64 ^ i % 64 := by
  have := (x.getD 0 0).isLt; have := (x.getD 1 0).isLt; have := (x.getD 2 0).isLt
  have := (x.getD 3 0).isLt; have := (x.getD 4 0).isLt; have := (x.getD 5 0).isLt
  interval_cases i <;>
    simp only [bitsVal, digitAt, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceDiv, Nat.reduceSub,
      ite_true, ite_false, List.map, Bits.slice, Nat.le_refl, catNat, sub, seg, val, Atom.eval, Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega

/-- On words: the digits, then 32 records; row `i` is the record of digit `63 - i`, with the low halves turned if it is negative. -/
def select : Fn where
  nIn := 454
  body := (List.range 64).flatMap fun i =>
    let b := 454 + 31 * i
    [.cat ((digitAt (63 - i)).map (·.slice)), .sel (.n b) ((List.range 64).map fun v => .c (.ofNat 64 (place v))),
      .sel (.n b) ((List.range 64).map fun v => .c (if v < 32 then 0xffffffff else 0))] ++
    (List.range 14).flatMap fun u => [.sel (.n (b + 1)) ((List.range 32).map fun v => .n (6 + 14 * v + u)), .op .xor (.n (b + 3 + 2 * u)) (.n (b + 2)) (.c 0)]
  outs := (List.range 64).flatMap fun i => (List.range 14).map fun u => .n (454 + 31 * i + 4 + 2 * u)

valued selectCases : List (List Bits × List Nat) := (List.range 64).map fun i => (digitAt (63 - i), (List.range 14).map (14 * i + ·))

/-- On halves: the row for the digit bits `v`. -/
def rowFn (v : Nat) : Fn where
  nIn := 902
  body := (List.range 28).flatMap fun j => [.op .xor (.n (6 + 28 * place v + j)) (.c (if v < 32 ∧ j < 14 then -1 else 0)) (.c 0),
    .op (.sext 32) (.n (902 + 2 * j)) (.c 0) (.c 0)]
  outs := (List.range 28).map fun j => .n (902 + 2 * j + 1)

theorem rowFn_eval (F : Calls) (x : List W) {v j : Nat} (hv : v < 64) (hj : j < 28) : ((rowFn v).eval F x).getD j 0 =
    Op.eval (.sext 32) (Op.eval .xor (x.getD (6 + 28 * place v + j) 0) (if v < 32 ∧ j < 14 then -1 else 0) 0) 0 0 := by
  have hs := (rowFn v).nodes_sat F x ((by kernel_decide : ∀ v < 64, wfBody (rowFn v).nIn (rowFn v).body = true) v hv)
  have hin : ∀ i, i < 902 → _ := (rowFn v).nodes_in F x
  have : place v < 32 := by unfold place; split <;> omega
  rw [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, show (rowFn v).outs[j]? = some (.n (902 + 2 * j + 1)) by simp [rowFn, hj]]
  generalize (rowFn v).nodes F.fn x = σ at hs hin
  obtain ⟨h1, h2, -⟩ := P521Neon.sat_blocks (w := 2) (fun _ => rfl) hs j (by simpa using hj)
  rw [List.getElem_range] at h1 h2
  rw [← hin _ (by omega)]
  exact h2.trans (congrArg (Op.eval (.sext 32) · 0 0) h1)

theorem turned_int {a : W} {lo lo' : Int} (b : Bool) (h0 : -2 ^ 30 ≤ lo) (h1 : dec lo a ≤ 2 ^ 30) (h2 : -2 ^ 31 ≤ lo')
    (h3 : lo' ≤ if b then -1 - dec lo a else dec lo a) :
    dec lo' (Op.eval (.sext 32) (Op.eval .xor a (if b then -1 else 0) 0) 0 0) = if b then -1 - dec lo a else dec lo a := by
  have := a.isLt
  have e : (Op.eval .xor a (if b then -1 else 0) 0).toNat = if b then 2 ^ 64 - 1 - a.toNat else a.toNat := by
    cases b
    · simp [Op.eval]
    · have := n_not (r := Op.eval .xor a (-1) 0) rfl rfl; simp only [ite_true]; omega
  generalize Op.eval .xor a (if b then -1 else 0) 0 = t at e
  simp only [Op.eval, W.sval, dec, BitVec.toNat_ofInt, e] at *
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> split <;> omega

valued pickIn : Side := els (List.replicate 64 tight) 6 { noSide with sums := [canon 0], elems := [limbs 64 0 6] }
valued pickOut : Side := els (List.replicate 64 [turned, tight]).flatten

def Picks (a b : List (ZMod params384.p)) : Prop :=
  ∀ i < 64, let w := (a.getD 0 0).val / 64 ^ (63 - i) % 64
    b.getD (2 * i + 1) 0 = a.getD (1 + (2 * place w + 1)) 0 ∧
      b.getD (2 * i) 0 + H = if w < 32 then -(a.getD (1 + 2 * place w) 0 + H) else a.getD (1 + 2 * place w) 0 + H

def pickOk (f : Fn) : Bool :=
  rowsOk f 64 (fun i => (List.range 28).map (28 * i + ·)) (fun i => digitAt (63 - i)) (fun _ => List.range 64) fun _ => rowFn

theorem pick_meets {f : Fn} (h : pickOk f = true) (F : Calls) : Meets params384.p pickIn pickOut (f.eval F) Picks := by
  intro x hx
  have gi : ∀ j < 64, ∀ i < 14, pickIn.words.get (6 + 14 * j + i) = tight.at i := by kernel_decide
  have go : ∀ j < 128, ∀ i < 14, pickOut.words.get (0 + 14 * j + i) = (if j % 2 = 0 then turned else tight).at i := by kernel_decide
  have e0 : (limbs 64 0 6).val pickIn.words x = (wv (sub x 0 6) : Nat) := limbs_val x (by decide) (by kernel_decide)
  have lt0 : wv (sub x 0 6) < params384.p := by
    have := (hx.2.1 _ (List.mem_singleton_self _)).2
    rw [canon, e0] at this
    change ((wv (sub x 0 6) : Nat) : Int) ≤ (params384.p : Nat) - 1 at this
    omega
  have ea : ((pickIn.res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
    change (((limbs 64 0 6).val pickIn.words x : Int) : ZMod params384.p).val = _
    rw [e0, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) lt0]
  have key : ∀ r < 64, ∀ c < 2, ∀ i < 14, let w := wv (sub x 0 6) / 64 ^ (63 - r) % 64
      let a := pickIn.words.int x (6 + 14 * (2 * place w + c) + i)
      pickOut.words.int (f.eval F x) (0 + 14 * (2 * r + c) + i) = (if w < 32 ∧ c = 0 then -1 - a else a) ∧
        (if w < 32 ∧ c = 0 then -1 - a else a) ≤ (pickOut.words.get (0 + 14 * (2 * r + c) + i)).hi := by
    intro r hr c hc i hi w a
    have hw : w < 64 := Nat.mod_lt _ (by decide)
    have hp : place w < 32 := by unfold place; split <;> omega
    have hv := digitAt_val x (show 63 - r < 64 by omega)
    have := congrArg (·.getD (14 * c + i) 0) (rowsOk_sound (F := F) h x r hr (by rw [hv]; exact List.mem_range.2 hw))
    simp only [hv] at this
    rw [rowFn_eval F x hw (by omega), List.getD_eq_getElem?_getD, List.map_map, List.getElem?_map, List.getElem?_range (by omega)] at this
    obtain ⟨_, m⟩ := els_word (rs := List.replicate 64 tight) (n := 6) (j := 2 * place w + c) (i := i) (by simp; omega) hi
    have up : a ≤ _ := hx.1 _ m
    have ea : a = dec (tight.at i).lo (x.getD (6 + 28 * place w + (14 * c + i)) 0) := by
      rw [← gi (2 * place w + c) (by omega) i hi, show 6 + 28 * place w + (14 * c + i) = 6 + 14 * (2 * place w + c) + i by omega]
      exact Ranges.int_lt _ _ (Nat.lt_trans (by omega : _ < 1000) (by decide))
    have lo := (dec_range (tight.at i).lo (x.getD (6 + 28 * place w + (14 * c + i)) 0)).1
    replace up : a ≤ (tight.at i).hi := gi (2 * place w + c) (by omega) i hi ▸ up
    rw [Ranges.int_lt _ _ (Nat.lt_trans (by omega : _ < 2000) (by decide)), go _ (by omega) i hi, show 0 + 14 * (2 * r + c) + i = 28 * r + (14 * c + i) by omega,
      show (f.eval F x).getD (28 * r + (14 * c + i)) 0 = _ from this]
    have eb : (w < 32 ∧ 14 * c + i < 14) ↔ (decide (w < 32 ∧ c = 0) = true) := by simp; omega
    have t := @turned_int (x.getD (6 + 28 * place w + (14 * c + i)) 0) (tight.at i).lo ((if (2 * r + c) % 2 = 0 then turned else tight).at i).lo (decide (w < 32 ∧ c = 0))
    simp only [eb, decide_eq_true_eq, ← ea] at t lo ⊢
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl <;> by_cases q : i < 13 <;> by_cases hw : w < 32 <;>
      simp only [Bound.at, tight, turned, q, hw, Nat.add_zero, Nat.mul_mod_right, Nat.mul_add_mod, ite_true, ite_false, and_true, and_false,
        Nat.reduceMod, Nat.reduceEqDiff, Int.reducePow, Int.reduceNeg, Int.reduceAdd, Int.reduceSub] at t lo up ⊢ <;>
      exact ⟨t (by omega) (by omega) (by omega) (by omega), by omega⟩
  refine ⟨⟨fun e he => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun r hr => ?_⟩
  · obtain h | ⟨j, hj, i, hi, e1⟩ := els_words he
    · cases h
    · have hj : j < 128 := hj
      have := key (j / 2) (by omega) (j % 2) (by omega) i hi
      rw [Nat.div_add_mod] at this
      rw [e1, this.1]; exact this.2
  · rw [ea]
    intro w
    have hw : w < 64 := Nat.mod_lt _ (by decide)
    have hp : place w < 32 := by unfold place; split <;> omega
    have o := fun c (hc : c < 2) => els_res params384.p (rs := (List.replicate 64 [turned, tight]).flatten) (n := 0) (d := noSide) (j := 2 * r + c)
      (show _ < 128 by omega) (f.eval F x)
    have i := fun c (hc : c < 2) => els_res params384.p (rs := List.replicate 64 tight) (n := 6) (d := { noSide with sums := [canon 0], elems := [limbs 64 0 6] })
      (j := 2 * place w + c) (show _ < 64 by omega) x
    have o0 := (o 0 (by decide)).trans (congrArg _ (total_congr fun i hi => (key r hr 0 (by decide) i hi).1))
    have o1 := (o 1 (by decide)).trans (congrArg _ (total_congr fun i hi => (key r hr 1 (by decide) i hi).1))
    simp only [noSide, List.length_nil, Nat.zero_add, Nat.add_zero, and_true, Nat.reduceEqDiff, and_false, ite_false] at o0 o1
    refine ⟨o1.trans (i 1 (by decide)).symm, ?_⟩
    rw [show (pickOut.res params384.p (f.eval F x)).getD (2 * r) 0 = _ from o0, show (pickIn.res params384.p x).getD (1 + 2 * place w) 0 = _ from i 0 (by decide)]
    by_cases q : wv (sub x 0 6) / 64 ^ (63 - r) % 64 < 32
    · simp only [q, show w < 32 from q, ite_true]; exact total_not _
    · simp only [q, show ¬ w < 32 from q, ite_false]; rfl

end NistP.Cores.P384Neon
