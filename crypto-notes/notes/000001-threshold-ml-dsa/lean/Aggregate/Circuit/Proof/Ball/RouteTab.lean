import Aggregate.Circuit.Proof.BallBase.Bits
import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.BallBase.Val
import Aggregate.Circuit.Statement.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8)

def tUpd8 (u : ℕ × ℕ × ℕ × ℕ) : ℕ × AndW :=
  let l := u.1
  let blk := u.2.1
  let lev := u.2.2.1
  let up := u.2.2.2
  let m := blk * 2 ^ (l + 1) + 2 ^ l
  let h := 2 ^ (lev - 1)
  let prev := if lev = 2 then dbit L m 0 1 ^^^ kc 2 else
    let p := thAddr8 l blk (lev - 1)
    ((wd (L.thW (p / 64))).mask (low h <<< (p % 64))).rot (-((p % 64 : ℕ) : ℤ))
  let at_ := thAddr8 l blk lev + up * h
  let i := at_ / 64
  let o := at_ % 64
  let mk := low h <<< o
  let nt := kc (if up = 1 then mk else 0)
  (i, (dbit L m (lev - 1) mk ^^^ nt, prev.rot o ^^^ nt, (wd (L.thW i)).mask mk ^^^ nt, mk))

def tUpds8 : List (ℕ × ℕ × ℕ × ℕ) :=
  thLoop.flatMap fun x => (List.range 2).map fun up => (x.1, x.2.1, x.2.2, up)

theorem tw_eq8 (init : List AndW) :
    thLoop.foldl (fun tw x => thTable L tw x.1 x.2.1 x.2.2) init =
      tUpds8.foldl (fun tw u => tw.modify (tUpd8 L u).1 fun x => (x.1 ^^^ (tUpd8 L u).2.1, x.2.1 ^^^ (tUpd8 L u).2.2.1,
        x.2.2.1 ^^^ (tUpd8 L u).2.2.2.1, x.2.2.2 ||| (tUpd8 L u).2.2.2.2)) init := by
  rw [tUpds8, foldl_flatMap]
  simp only [List.foldl_map]
  try rfl

theorem foldl_push_eq (l : List AndW) : ∀ acc : List AndW,
    l.foldl (fun acc x => push acc x.1 x.2.1 x.2.2.1 x.2.2.2) acc =
      acc ++ l.map fun x => (x.1.mask x.2.2.2, x.2.1.mask x.2.2.2, x.2.2.1.mask x.2.2.2, x.2.2.2) := by
  induction l with
  | nil => simp
  | cons x l ih => intro acc; simp only [List.foldl_cons, push] at ih ⊢; rw [ih]; simp

def twFinal8 : List AndW :=
  tUpds8.foldl (fun tw u => tw.modify (tUpd8 L u).1 fun x => (x.1 ^^^ (tUpd8 L u).2.1, x.2.1 ^^^ (tUpd8 L u).2.2.1,
    x.2.2.1 ^^^ (tUpd8 L u).2.2.2.1, x.2.2.2 ||| (tUpd8 L u).2.2.2.2)) (List.replicate 21 (kc 0, kc 0, kc 0, 0))

theorem foldl_modify_length {α β : Type} (f : α → ℕ) (g : α → β → β) :
    ∀ (l : List α) (init : List β), (l.foldl (fun tw a => tw.modify (f a) (g a)) init).length = init.length
  | [], _ => rfl
  | a :: l, init => by simp [foldl_modify_length f g l]

theorem twFinal8_length : (twFinal8 L).length = 21 := by
  unfold twFinal8; rw [foldl_modify_length]; simp

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8)

theorem step2_eq8 : step2 L = (twFinal8 L).map fun x => (x.1.mask x.2.2.2, x.2.1.mask x.2.2.2, x.2.2.1.mask x.2.2.2, x.2.2.2) := by
  unfold step2 twFinal8; simp only []; rw [tw_eq8, foldl_push_eq, List.nil_append]

def tAt8 (u : ℕ × ℕ × ℕ × ℕ) : ℕ := thAddr8 u.1 u.2.1 u.2.2.1 + u.2.2.2 * 2 ^ (u.2.2.1 - 1)
def tH (u : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 ^ (u.2.2.1 - 1)

def shapeB8 (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (2 ≤ u.1 ∧ u.1 ≤ 7 ∧ 2 ≤ u.2.2.1 ∧ u.2.2.1 ≤ u.1 ∧ u.2.1 < 2 ^ (7 - u.1) ∧
    u.2.2.2 < 2 ∧ tAt8 u % 64 + tH u ≤ 64 ∧ tAt8 u / 64 < 21 ∧
    (u.2.2.1 ≠ 2 → thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64 + tH u ≤ 64))

theorem tUpds8_shapeB : tUpds8.all shapeB8 = true := by decide +kernel

theorem tUpds8_shape : ∀ u ∈ tUpds8, 2 ≤ u.1 ∧ u.1 ≤ 7 ∧ 2 ≤ u.2.2.1 ∧ u.2.2.1 ≤ u.1 ∧ u.2.1 < 2 ^ (7 - u.1) ∧
    u.2.2.2 < 2 ∧ tAt8 u % 64 + tH u ≤ 64 ∧ tAt8 u / 64 < 21 ∧
    (u.2.2.1 ≠ 2 → thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64 + tH u ≤ 64) := by
  intro u hu
  have := List.all_eq_true.1 tUpds8_shapeB u hu
  simp only [shapeB8, decide_eq_true_eq] at this
  exact this

def disjB8 (u u' : ℕ × ℕ × ℕ × ℕ) : Bool := u == u' || decide (tAt8 u + tH u ≤ tAt8 u' ∨ tAt8 u' + tH u' ≤ tAt8 u)

theorem tUpds8_disjB : tUpds8.all (fun u => tUpds8.all (disjB8 u)) = true := by decide +kernel

theorem tUpds8_disjoint : ∀ u ∈ tUpds8, ∀ u' ∈ tUpds8, u ≠ u' → tAt8 u + tH u ≤ tAt8 u' ∨ tAt8 u' + tH u' ≤ tAt8 u := by
  intro u hu u' hu' hne
  have := List.all_eq_true.1 (List.all_eq_true.1 tUpds8_disjB u hu) u' hu'
  simpa [disjB8, hne] using this

theorem tUpds8_nodupB : tUpds8.Nodup := by
  have : (tUpds8.map fun u => u.1 * 1000000 + u.2.1 * 10000 + u.2.2.1 * 100 + u.2.2.2).Nodup := by decide +kernel
  exact List.Nodup.of_map _ this

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

theorem mk_bit (o h y : ℕ) (hoh : o + h ≤ 64) (hy : y < 64) :
    (low h <<< o).getLsbD y = decide (o ≤ y ∧ y < o + h) := by
  rw [BitVec.getLsbD_shiftLeft, low_getLsbD _ _ (by omega)]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem rot_idx (o y : ℕ) (ho : o < 64) : (y + (64 - ((o : ℤ) % 64).toNat % 64)) % 64 = (y + 64 - o) % 64 := by
  omega

theorem rotneg_idx (q j : ℕ) (hq : q < 64) : (j + (64 - ((-(q : ℤ)) % 64).toNat % 64)) % 64 = (j + q) % 64 := by
  omega

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def thbit8 (a : ℕ) : Bool := (z (L.thW (a / 64))).getLsbD (a % 64)

def dbv8 (m b : ℕ) : Bool := (z (L.dW ((m - 1) / 8))).getLsbD (8 * ((m - 1) % 8) + min b 6)

def tMid (u : ℕ × ℕ × ℕ × ℕ) : ℕ := u.2.1 * 2 ^ (u.1 + 1) + 2 ^ u.1

def prevBit8 (u : ℕ × ℕ × ℕ × ℕ) (j : ℕ) : Bool :=
  if u.2.2.1 = 2 then (if j = 0 then dbv8 L z (tMid u) 0 else decide (j = 1))
  else thbit8 L z (thAddr8 u.1 u.2.1 (u.2.2.1 - 1) + j)

theorem tUpd8_fst (u : ℕ × ℕ × ℕ × ℕ) : (tUpd8 L u).1 = tAt8 u / 64 := rfl

theorem tUpd8_mask (u : ℕ × ℕ × ℕ × ℕ) : (tUpd8 L u).2.2.2.2 = low (tH u) <<< (tAt8 u % 64) := rfl

theorem kc_if_bit (up : ℕ) (mk : W) (y : ℕ) :
    ((kc (if up = 1 then mk else 0)).eval z).getLsbD y = (decide (up = 1) && mk.getLsbD y) := by
  by_cases h : up = 1 <;> simp [h]

theorem band_xor (D U M : Bool) : ((D && M) ^^ (U && M)) = (M && (D ^^ U)) := by
  cases D <;> cases U <;> cases M <;> rfl

theorem tUpd8_a (u : ℕ × ℕ × ℕ × ℕ) (hs : tAt8 u % 64 + tH u ≤ 64) (y : ℕ) (hy : y < 64) :
    ((tUpd8 L u).2.1.eval z).getLsbD y =
      (decide (tAt8 u % 64 ≤ y ∧ y < tAt8 u % 64 + tH u) && (dbv8 L z (tMid u) (u.2.2.1 - 1) ^^ decide (u.2.2.2 = 1))) := by
  have hm := mk_bit (tAt8 u % 64) (tH u) y hs hy
  simp only [tUpd8, dbit, gb_xor, gb_sp, kc_if_bit]
  simp only [tAt8, tH, tMid, dbv8] at hm ⊢
  rw [hm, band_xor]

theorem tUpd8_c (u : ℕ × ℕ × ℕ × ℕ) (hs : tAt8 u % 64 + tH u ≤ 64) (y : ℕ) (hy : y < 64) :
    ((tUpd8 L u).2.2.2.1.eval z).getLsbD y =
      (decide (tAt8 u % 64 ≤ y ∧ y < tAt8 u % 64 + tH u) && ((z (L.thW (tAt8 u / 64))).getLsbD y ^^ decide (u.2.2.2 = 1))) := by
  have hm := mk_bit (tAt8 u % 64) (tH u) y hs hy
  simp only [tUpd8, gb_xor, gb_mask, gb_wd, kc_if_bit]
  simp only [tAt8, tH] at hm ⊢
  rw [hm, band_xor]

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def tPrev8 (u : ℕ × ℕ × ℕ × ℕ) : WordExpr :=
  if u.2.2.1 = 2 then dbit L (tMid u) 0 1 ^^^ kc 2 else
    ((wd (L.thW (thAddr8 u.1 u.2.1 (u.2.2.1 - 1) / 64))).mask
      (low (tH u) <<< (thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64))).rot (-((thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64 : ℕ) : ℤ))

theorem tUpd8_b_eq (u : ℕ × ℕ × ℕ × ℕ) :
    (tUpd8 L u).2.2.1 = (tPrev8 L u).rot ((tAt8 u % 64 : ℕ) : ℤ) ^^^ kc (if u.2.2.2 = 1 then low (tH u) <<< (tAt8 u % 64) else 0) := rfl

theorem tPrev8_bit (u : ℕ × ℕ × ℕ × ℕ) (h2 : 2 ≤ u.2.2.1)
    (hq : u.2.2.1 ≠ 2 → thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64 + tH u ≤ 64) (j : ℕ) (hj : j < 64) :
    ((tPrev8 L u).eval z).getLsbD j = (decide (j < tH u) && prevBit8 L z u j) := by
  unfold tPrev8 prevBit8
  by_cases hl : u.2.2.1 = 2
  · have hh : tH u = 2 := by simp [tH, hl]
    simp only [hl, if_true, dbit, gb_xor, gb_sp, gb_kc, hh]
    rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j <;> simp [dbv8]
    · have e1 : (1#64).getLsbD j = false := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_false_of_lt (show 1 < 2 ^ j from Nat.one_lt_two_pow (by omega))]
      have e2 : (2#64).getLsbD j = false := by
        rw [BitVec.getLsbD_ofNat]
        simp [Nat.testBit_eq_false_of_lt (show 2 < 2 ^ j from by
          calc 2 < 4 := by norm_num
            _ = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h)]
      simp [e1, e2]; omega
  · have hq' := hq hl
    simp only [hl, if_false, gb_rot _ _ _ _ hj, gb_mask, gb_wd]
    set q := thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64 with hqdef
    rw [rotneg_idx q j (by omega), mk_bit q (tH u) _ hq' (Nat.mod_lt _ (by norm_num))]
    by_cases hjh : j < tH u
    · have e : (j + q) % 64 = q + j := by omega
      rw [e]
      simp only [hjh, decide_true, Bool.true_and, thbit8]
      have e2 : (thAddr8 u.1 u.2.1 (u.2.2.1 - 1) + j) / 64 = thAddr8 u.1 u.2.1 (u.2.2.1 - 1) / 64 := by omega
      have e3 : (thAddr8 u.1 u.2.1 (u.2.2.1 - 1) + j) % 64 = q + j := by omega
      rw [e2, e3]
      have : q ≤ q + j ∧ q + j < q + tH u := by omega
      simp [this]
    · have : ¬ (q ≤ (j + q) % 64 ∧ (j + q) % 64 < q + tH u) := by omega
      simp [this, hjh]

theorem tUpd8_b (u : ℕ × ℕ × ℕ × ℕ) (h2 : 2 ≤ u.2.2.1) (hs : tAt8 u % 64 + tH u ≤ 64)
    (hq : u.2.2.1 ≠ 2 → thAddr8 u.1 u.2.1 (u.2.2.1 - 1) % 64 + tH u ≤ 64) (y : ℕ) (hy : y < 64) :
    ((tUpd8 L u).2.2.1.eval z).getLsbD y =
      (decide (tAt8 u % 64 ≤ y ∧ y < tAt8 u % 64 + tH u) && (prevBit8 L z u (y - tAt8 u % 64) ^^ decide (u.2.2.2 = 1))) := by
  rw [tUpd8_b_eq, gb_xor, kc_if_bit, gb_rot _ _ _ _ hy, rot_idx _ _ (Nat.mod_lt _ (by norm_num)),
    tPrev8_bit L z u h2 hq _ (Nat.mod_lt _ (by norm_num)), mk_bit _ _ _ hs hy]
  set o := tAt8 u % 64
  by_cases hm : o ≤ y ∧ y < o + tH u
  · have e : (y + 64 - o) % 64 = y - o := by omega
    rw [e]
    have : y - o < tH u := by omega
    simp [hm, this]
  · have : ¬ ((y + 64 - o) % 64 < tH u) := by omega
    simp [hm, this]

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

theorem getLsbD_foldr_or {α : Type} (F : α → W) (y : ℕ) (a : α) :
    ∀ l : List α, a ∈ l → (F a).getLsbD y = true → (l.foldr (fun a m => F a ||| m) 0).getLsbD y = true
  | [], h, _ => by simp at h
  | x :: l, h, hF => by
      simp only [List.foldr_cons, BitVec.getLsbD_or]
      rcases List.mem_cons.1 h with rfl | h
      · simp [hF]
      · rw [getLsbD_foldr_or F y a l h hF]; simp

theorem twFinal8_spec (i : ℕ) (hi : i < 21) :
    ((twFinal8 L).getD i (kc 0, kc 0, kc 0, 0)).1.eval z =
        xorL ((tUpds8.filter fun a => (tUpd8 L a).1 = i).map fun a => (tUpd8 L a).2.1.eval z) ∧
      ((twFinal8 L).getD i (kc 0, kc 0, kc 0, 0)).2.1.eval z =
        xorL ((tUpds8.filter fun a => (tUpd8 L a).1 = i).map fun a => (tUpd8 L a).2.2.1.eval z) ∧
      ((twFinal8 L).getD i (kc 0, kc 0, kc 0, 0)).2.2.1.eval z =
        xorL ((tUpds8.filter fun a => (tUpd8 L a).1 = i).map fun a => (tUpd8 L a).2.2.2.1.eval z) ∧
      ((twFinal8 L).getD i (kc 0, kc 0, kc 0, 0)).2.2.2 =
        (tUpds8.filter fun a => (tUpd8 L a).1 = i).foldr (fun a m => (tUpd8 L a).2.2.2.2 ||| m) 0 := by
  have hrep : (List.replicate 21 (kc 0, kc 0, kc 0, (0 : W))).getD i (kc 0, kc 0, kc 0, 0) = (kc 0, kc 0, kc 0, 0) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  have H := fold_modify_and (fun u => (tUpd8 L u).1) (fun u => (tUpd8 L u).2) z tUpds8
    (List.replicate 21 (kc 0, kc 0, kc 0, 0)) i (by simp; omega)
  have zx : ∀ x : W, (0 : W) ^^^ x = x := fun x => by
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_; simp
  have zo : ∀ x : W, (0 : W) ||| x = x := fun x => by
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_; simp
  simp only [hrep, eval_kc, zx, zo] at H
  unfold twFinal8
  exact H

theorem tOwner8 {u : ℕ × ℕ × ℕ × ℕ} (hu : u ∈ tUpds8) {y : ℕ} (hy : tAt8 u % 64 ≤ y ∧ y < tAt8 u % 64 + tH u)
    {u' : ℕ × ℕ × ℕ × ℕ} (hu' : u' ∈ tUpds8) (hne : u' ≠ u) (hi : tAt8 u' / 64 = tAt8 u / 64) :
    ¬ (tAt8 u' % 64 ≤ y ∧ y < tAt8 u' % 64 + tH u') := by
  intro h
  rcases tUpds8_disjoint u hu u' hu' (Ne.symm hne) with h1 | h1 <;> omega

theorem tab_eq8 (h2 : ∀ x ∈ step2 L, x.Ok z) (u : ℕ × ℕ × ℕ × ℕ) (hu : u ∈ tUpds8) (j : ℕ) (hj : j < tH u) :
    ((dbv8 L z (tMid u) (u.2.2.1 - 1) ^^ decide (u.2.2.2 = 1)) && (prevBit8 L z u j ^^ decide (u.2.2.2 = 1))) =
      (thbit8 L z (tAt8 u + j) ^^ decide (u.2.2.2 = 1)) := by
  obtain ⟨-, -, hl2, -, -, -, hs, hi9, hq⟩ := tUpds8_shape u hu
  set i := tAt8 u / 64 with hidef
  have hlen := twFinal8_length L
  set x := (twFinal8 L).getD i (kc 0, kc 0, kc 0, 0) with hx
  have hmem : (x.1.mask x.2.2.2, x.2.1.mask x.2.2.2, x.2.2.1.mask x.2.2.2, x.2.2.2) ∈ step2 L := by
    rw [step2_eq8, hx, List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_map_of_mem (List.getElem_mem _)
  have hok := (AndW.ok_push_iff _ _ _ _ z).1 (h2 _ hmem)
  obtain ⟨ha, hb, hc, hm⟩ := twFinal8_spec L z i hi9
  set y := tAt8 u % 64 + j with hydef
  have hy : y < 64 := by omega
  have hyin : tAt8 u % 64 ≤ y ∧ y < tAt8 u % 64 + tH u := by omega
  set us := tUpds8.filter fun a => (tUpd8 L a).1 = i with hus
  have hund : us.Nodup := tUpds8_nodupB.filter _
  have huin : u ∈ us := by simp [hus, hu, tUpd8_fst, hidef]
  have hother : ∀ b ∈ us, b ≠ u → ¬ (tAt8 b % 64 ≤ y ∧ y < tAt8 b % 64 + tH b) := by
    intro b hb hne
    simp only [hus, List.mem_filter, tUpd8_fst, decide_eq_true_eq] at hb
    exact tOwner8 hu hyin hb.1 hne (by simpa [hidef] using hb.2)
  have shape_of : ∀ b ∈ us, 2 ≤ b.2.2.1 ∧ tAt8 b % 64 + tH b ≤ 64 ∧
      (b.2.2.1 ≠ 2 → thAddr8 b.1 b.2.1 (b.2.2.1 - 1) % 64 + tH b ≤ 64) := by
    intro b hb
    simp only [hus, List.mem_filter] at hb
    obtain ⟨-, -, h1, -, -, -, h2', -, h3⟩ := tUpds8_shape b hb.1
    exact ⟨h1, h2', h3⟩
  have hA : (x.1.eval z).getLsbD y = (dbv8 L z (tMid u) (u.2.2.1 - 1) ^^ decide (u.2.2.2 = 1)) := by
    rw [hx, ha, getLsbD_xorL_map_single _ _ u us hund huin, tUpd8_a L z u hs y hy]
    · simp [hyin]
    · intro b hb hne
      obtain ⟨_, hb2, _⟩ := shape_of b hb
      rw [tUpd8_a L z b hb2 y hy]; simp [hother b hb hne]
  have hB : (x.2.1.eval z).getLsbD y = (prevBit8 L z u j ^^ decide (u.2.2.2 = 1)) := by
    rw [hx, hb, getLsbD_xorL_map_single _ _ u us hund huin, tUpd8_b L z u hl2 hs hq y hy]
    · have : y - tAt8 u % 64 = j := by omega
      simp [hyin, this]
    · intro b hb hne
      obtain ⟨hb1, hb2, hb3⟩ := shape_of b hb
      rw [tUpd8_b L z b hb1 hb2 hb3 y hy]; simp [hother b hb hne]
  have hC : (x.2.2.1.eval z).getLsbD y = (thbit8 L z (tAt8 u + j) ^^ decide (u.2.2.2 = 1)) := by
    rw [hx, hc, getLsbD_xorL_map_single _ _ u us hund huin, tUpd8_c L z u hs y hy]
    · have e1 : (tAt8 u + j) / 64 = tAt8 u / 64 := by omega
      have e2 : (tAt8 u + j) % 64 = y := by omega
      simp [hyin, thbit8, e1, e2]
    · intro b hb hne
      obtain ⟨_, hb2, _⟩ := shape_of b hb
      rw [tUpd8_c L z b hb2 y hy]; simp [hother b hb hne]
  have hM : x.2.2.2.getLsbD y = true := by
    rw [hx, hm]
    refine getLsbD_foldr_or (fun u => (tUpd8 L u).2.2.2.2) y u us huin ?_
    simp only [tUpd8_mask, mk_bit _ _ _ hs hy, hyin, and_self, decide_true]
  have := hok y hy hM
  rw [hA, hB, hC] at this
  exact this

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def nval8 (m : ℕ) : ℕ := bval (fun b => !dbv8 L z m b) 8

theorem mem_tUpds8 {l blk lev up : ℕ} (h1 : 2 ≤ l) (h2 : l ≤ 7) (h3 : blk < 2 ^ (7 - l)) (h4 : 2 ≤ lev)
    (h5 : lev ≤ l) (h6 : up < 2) : (l, blk, lev, up) ∈ tUpds8 := by
  simp only [tUpds8, thLoop, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_range, Prod.mk.injEq]
  exact ⟨(l, blk, lev), ⟨l, ⟨by omega, by omega⟩, blk, h3, lev, ⟨by omega, by omega⟩, rfl⟩, up, h6, rfl, rfl, rfl, rfl⟩

theorem th_arith (N k D : ℕ) (hD : N / 2 ^ k % 2 = 1 ↔ D = 0) (up j : ℕ) (hup : up < 2) (hj : j < 2 ^ k) (P T : Bool)
    (hP : P = decide (N % 2 ^ k ≤ j))
    (hT : ((decide (D = 1) ^^ decide (up = 1)) && (P ^^ decide (up = 1))) = (T ^^ decide (up = 1)))
    (hD1 : D ≤ 1) : T = decide (N % 2 ^ (k + 1) ≤ up * 2 ^ k + j) := by
  rw [Nat.mod_pow_succ]
  have hb : N / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hNk : N % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  subst hP
  rcases Nat.lt_or_ge (N / 2 ^ k % 2) 1 with h0 | h0
  · have e : N / 2 ^ k % 2 = 0 := by omega
    have hD' : D = 1 := by omega
    rw [e, mul_zero, add_zero]
    subst hD'
    interval_cases up <;> simp at hT ⊢ <;> cases T <;> simp_all <;> omega
  · have e : N / 2 ^ k % 2 = 1 := by omega
    have hD' : D = 0 := hD.1 e
    rw [e, mul_one]
    subst hD'
    interval_cases up <;> simp at hT ⊢ <;> cases T <;> simp_all <;> omega

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

theorem nval8_bit (m k : ℕ) (hk : k < 8) :
    nval8 L z m / 2 ^ k % 2 = 1 ↔ (if dbv8 L z m k then 1 else 0) = 0 := by
  have := testBit_bval (fun b => !dbv8 L z m b) 8 k
  rw [Nat.testBit_eq_decide_div_mod_eq] at this
  unfold nval8
  by_cases hd : dbv8 L z m k <;> simp_all

theorem th_step8 (h2 : ∀ x ∈ step2 L, x.Ok z) (l blk lev : ℕ) (hl1 : 2 ≤ l) (hl2 : l ≤ 7)
    (hb : blk < 2 ^ (7 - l)) (hlev : 2 ≤ lev) (hlevl : lev ≤ l)
    (hprev : ∀ j < 2 ^ (lev - 1), prevBit8 L z (l, blk, lev, 0) j =
      decide (nval8 L z (blk * 2 ^ (l + 1) + 2 ^ l) % 2 ^ (lev - 1) ≤ j)) :
    ∀ y < 2 ^ lev, thbit8 L z (thAddr8 l blk lev + y) = decide (nval8 L z (blk * 2 ^ (l + 1) + 2 ^ l) % 2 ^ lev ≤ y) := by
  intro y hy
  obtain ⟨k, rfl⟩ : ∃ k, lev = k + 1 := ⟨lev - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev
  have hk : 0 < 2 ^ k := by positivity
  have hy2 : y < 2 * 2 ^ k := by rw [pow_succ] at hy; omega
  set up := y / 2 ^ k with hup
  set j := y % 2 ^ k with hj
  have hup2 : up < 2 := by rw [hup]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy2)
  have hjk : j < 2 ^ k := Nat.mod_lt _ hk
  have hyeq : y = up * 2 ^ k + j := by rw [hup, hj, mul_comm]; exact (Nat.div_add_mod y (2 ^ k)).symm
  have hu := mem_tUpds8 hl1 hl2 hb hlev hlevl hup2
  have e := tab_eq8 L z h2 (l, blk, k + 1, up) hu j (by simp [tH]; exact hjk)
  have hpb : prevBit8 L z (l, blk, k + 1, up) j = prevBit8 L z (l, blk, k + 1, 0) j := rfl
  rw [hpb, hprev j hjk] at e
  have hat : tAt8 (l, blk, k + 1, up) + j = thAddr8 l blk (k + 1) + y := by
    simp only [tAt8, Nat.add_sub_cancel]; omega
  rw [hat] at e
  simp only [tMid, Nat.add_sub_cancel] at e
  have hdd : decide ((if dbv8 L z (blk * 2 ^ (l + 1) + 2 ^ l) k then 1 else 0) = 1) =
      dbv8 L z (blk * 2 ^ (l + 1) + 2 ^ l) k := by
    cases dbv8 L z (blk * 2 ^ (l + 1) + 2 ^ l) k <;> simp
  have key := th_arith (nval8 L z (blk * 2 ^ (l + 1) + 2 ^ l)) k
    (if dbv8 L z (blk * 2 ^ (l + 1) + 2 ^ l) k then 1 else 0)
    (nval8_bit L z _ k (by omega)) up j hup2 hjk _ (thbit8 L z (thAddr8 l blk (k + 1) + y)) rfl
    (by rw [hdd]; exact e) (by split_ifs <;> omega)
  rw [← hyeq] at key
  exact key

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

theorem th_sem8 (h2 : ∀ x ∈ step2 L, x.Ok z) (l blk : ℕ) (hl1 : 2 ≤ l) (hl2 : l ≤ 7) (hb : blk < 2 ^ (7 - l)) :
    ∀ lev, 2 ≤ lev → lev ≤ l → ∀ y < 2 ^ lev,
      thbit8 L z (thAddr8 l blk lev + y) = decide (nval8 L z (blk * 2 ^ (l + 1) + 2 ^ l) % 2 ^ lev ≤ y) := by
  intro lev hlev
  induction lev, hlev using Nat.le_induction with
  | base =>
    intro hl
    refine th_step8 L z h2 l blk 2 hl1 hl2 hb le_rfl hl fun j hj => ?_
    have hbit := nval8_bit L z (blk * 2 ^ (l + 1) + 2 ^ l) 0 (by norm_num)
    simp only [pow_zero, Nat.div_one] at hbit
    simp only [prevBit8, if_true, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hj ⊢
    interval_cases j
    · simp only [if_true, tMid]
      cases hd : dbv8 L z (blk * 2 ^ (l + 1) + 2 ^ l) 0 <;> simp_all <;> omega
    · simp only [show (1 : ℕ) ≠ 0 from by norm_num, if_false, decide_true]
      symm; simp only [decide_eq_true_eq]; omega
  | succ n hn ih =>
    intro hl
    refine th_step8 L z h2 l blk (n + 1) hl1 hl2 hb (by omega) hl fun j hj => ?_
    have hne : n + 1 ≠ 2 := by omega
    simp only [prevBit8, hne, if_false, Nat.add_sub_cancel] at hj ⊢
    exact ih (by omega) j hj

end Aggregate.Circuit.Rounds.Circ.Ball8
