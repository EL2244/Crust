import DigestLedgerStamps.ModeFreeGadgets
import CellSpec.UpdateRelation
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClearedLeafRows.SharedGadgets
open TowerField RowChecker Leaf Cell
def dx (a b : Dg) : Dg := ⟨a.a ^^^ b.a, a.b ^^^ b.b, a.c ^^^ b.c, a.d ^^^ b.d⟩
@[simp] theorem dx_Z (a) : dx a Z = a := by simp [dx, Z]
@[simp] theorem Z_dx (a) : dx Z a = a := by simp [dx, Z]
theorem dx_can (a b c) : dx a c = dx b c ↔ a = b := by simp [dx, D.ext_iff]
theorem dx_eqZ (a b) : dx a b = Z ↔ a = b := by simp [dx, D.ext_iff, Z]
@[simp] theorem e_xd (a b w) : (xd a b).e w = dx (a.e w) (b.e w) := by simp [xd, dx, D.e]
theorem tb_dx (a b t) : tb (dx a b) t = (tb a t ^^ tb b t) := by
  unfold tb; rw [← Nat.testBit_xor]; simp only [D.nat, dx, ← BitVec.toNat_xor, BitVec.xor_append]
def gt (b : Bool) (x : Dg) : Dg := if b then x else Z
@[simp] theorem gt_t (x) : gt true x = x := rfl
@[simp] theorem gt_f (x) : gt false x = Z := rfl
def dg (a b c : Bool) : Nat := 4 * a.toNat + 2 * b.toNat + c.toNat
theorem digit_lt (k i) : digit k i < 8 := by unfold digit; split <;> omega
theorem dg_bit : ∀ a b c : Bool, (dg a b c).testBit 2 = a ∧ (dg a b c).testBit 1 = b ∧ (dg a b c).testBit 0 = c := by decide
section
variable (P : Cell.Par)
theorem R_small (f i L) (h : L.length ≤ 3) : R P f i L = hL P (L.getD 0 Z, L.getD 1 Z, L.getD 2 Z) := by cases f <;> simp [R, h]
theorem R_chain (f i k0 k1 k2 k) (h0 : digit k0 i = digit k i) (h1 : digit k1 i = digit k i) (h2 : digit k2 i = digit k i) :
    up P (digit k i) (E P 0, E P 1, E P 2) (R P f (i + 1) [k0, k1, k2, k]) = R P (f + 1) i [k0, k1, k2, k] := by
  have := digit_lt k i; have e : R P f (i + 1) [] = Zl P := R_small P _ _ _ (by simp)
  rw [R, if_neg (by simp)]; simp only [oct, List.filter_cons, List.filter_nil, h0, h1, h2]; generalize digit k i = j at *
  interval_cases j <;> simp [e] <;> rfl
theorem child_ok (f i j : Nat) (k0 k1 k2 k x : Dg) (e01 e02 e03 e12 e13 e23 : Bool) (D0 D1 D2 D3 : Nat) (d0 : digit k0 i = D0) (d1 : digit k1 i = D1) (d2 : digit k2 i = D2) (d3 : digit k i = D3)
    (a1 : e01 = decide (D0 = D1)) (a2 : e02 = decide (D0 = D2)) (a3 : e03 = decide (D0 = D3)) (a4 : e12 = decide (D1 = D2)) (a5 : e13 = decide (D1 = D3)) (a6 : e23 = decide (D2 = D3))
    (df : ¬ (D0 = D3 ∧ D1 = D3 ∧ D2 = D3))
    (h : dx x (Zl P) = dx (gt (true && decide (j = D0)) (dx (hL P (k0, dx (gt e01 k1) (dx (gt (e02 ^^ (e01 && e02)) k2) (dx (gt (e03 ^^ ((e01 ^^ e02) && e03)) k) Z)), dx (gt (e01 && e02) k2) (dx (gt ((e01 ^^ e02) && e03) k) Z))) (Zl P)))
      (dx (gt (!e01 && decide (j = D1)) (dx (hL P (k1, dx (gt e12 k2) (dx (gt (e13 ^^ (e12 && e13)) k) Z), dx (gt (e12 && e13) k) Z)) (Zl P)))
      (dx (gt ((!e02 && !e12) && decide (j = D2)) (dx (hL P (k2, dx (gt e23 k) Z, Z)) (Zl P)))
      (dx (gt (((!e03 && !e13) && !e23) && decide (j = D3)) (dx (hL P (k, Z, Z)) (Zl P))) Z)))) :
    x = R P f (i + 1) ([k0, k1, k2, k].filter (digit · i = j)) := by
  simp only [List.filter_cons, List.filter_nil, d0, d1, d2, d3]; subst a1 a2 a3 a4 a5 a6; clear d0 d1 d2 d3
  by_cases c0 : D0 = j <;> by_cases c1 : D1 = j <;> by_cases c2 : D2 = j <;> by_cases c3 : D3 = j <;>
    first | exact absurd (by omega) df | (simp [c0, c1, c2, c3, eq_comm (a := j), dx_can, dx_eqZ] at h ⊢; rw [R_small P _ _ _ (by simp)]; exact h)
end
variable [X : Ctx]
def mixv (w : Wv) : List (Bit × D Kv) → Dg
  | [] => Z
  | p :: l => dx (gt (p.1.b w) (p.2.e w)) (mixv w l)
def mixG (t : List (Bit × D Kv)) (o : D Kv) : C fun w => o.e w = mixv w t := do
  let ⟨a⟩ ← req (t.map fun p => (p.1.v, p.2.a)) o.a; let ⟨b⟩ ← req (t.map fun p => (p.1.v, p.2.b)) o.b; let ⟨c⟩ ← req (t.map fun p => (p.1.v, p.2.c)) o.c; let ⟨d⟩ ← req (t.map fun p => (p.1.v, p.2.d)) o.d
  pure ⟨by
    sp; simp only [D.e, ← a, ← b, ← c, ← d]; generalize t = s; induction s with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, dot, mixv, ← ih, p.1.h w hw]; cases p.1.b w <;> simp [dx, bitK, Z, D.e]⟩
def zG (z : Kv) (k : D Kv) : G Bit fun r w => r.b w = decide (k.e w = Z) := do
  let ⟨a⟩ ← zeroOr z k (cd Z); let ⟨b⟩ ← nzG k (z ^^^ ck 1)
  pure ⟨⟨z, fun w => decide (k.e w = Z), by
    sp; simp only [e_cd, e_xor, e_ck, BitVec.ofNat_eq_ofNat, xz] at *; by_cases c : k.e w = Z
    · simp [c, b c, bitK]
    · simp [c, a.resolve_right c, bitK]⟩, fun _ _ => rfl⟩
def dgK (a b c : Bit) : Kv := a.v.sc 4 ^^^ b.v.sc 2 ^^^ c.v
theorem dgK_z {w} (hw : V w) (a b c : Bit) : (dgK a b c).e w = 0#64 ↔ a.b w = false ∧ b.b w = false ∧ c.b w = false := by
  simp only [dgK, e_xor, e_sc, Bit.h _ w hw]; cases a.b w <;> cases b.b w <;> cases c.b w <;> decide +kernel
def prs (st β : Nat → Bit) (lo n : Nat) : List (Kv × Kv) := (List.range' lo n).map fun l => ((st l).v, (β l).v)
theorem dot_prs {w} (hw : V w) (st β : Nat → Bit) (m n) : ∀ lo, (∀ l < lo + n, (st l).b w = decide (l = m)) → dot w (prs st β lo n) = bitK (decide (lo ≤ m ∧ m < lo + n) && (β m).b w) := by
  induction n with
  | zero => intro lo _; rw [decide_eq_false (by omega)]; rfl
  | succ n ih =>
    intro lo h; have := ih (lo + 1) fun l a => h l (by omega); simp only [prs, List.range'_succ, List.map_cons, dot, Bit.h _ w hw] at this ⊢; rw [this, h lo (by omega)]
    by_cases c : lo = m
    · subst c; simp [bitK]
    · have : (lo + 1 ≤ m ∧ m < lo + 1 + n) ↔ (lo ≤ m ∧ m < lo + (n + 1)) := by omega
      simp only [this]; simp [c, bitK]
/-- the three bits at the level m picked by st -/
def digG (nl : Nat) (st b : Nat → Bit) (m : Wv → Nat) (hm : ∀ w, V w → ∀ l < nl, (st l).b w = decide (l = m w)) : G (Nat → Bit) fun g w => ∀ i < 3, (g i).b w = (decide (m w < nl) && (b (3 * m w + i)).b w) := do
  let x ← many nw 3
  let ⟨a, ha⟩ ← fold (fun q (a : Nat → Kv) w => ∀ i < 3, (a i).e w = (x i).e w ^^^ bitK (decide (m w < min (8 * q) (nl - 8)) && (b (3 * m w + i)).b w)) x (fun q a => do
    let o ← many nw 3; let ⟨h⟩ ← allC _ (fun i => req (prs st (fun l => b (3 * l + i)) (min (8 * q) (nl - 8)) (min 8 (nl - 8 - 8 * q))) (o i ^^^ a i)) 3
    pure ⟨o, fun w hw ih i hi => by
      have := h w hw i hi; rw [dot_prs hw _ _ (m w) _ _ (fun l a => hm w hw l (by omega)), e_xor, ih i hi] at this
      have e : ∀ x y z : K, x = y ^^^ z → y = z ^^^ x := by intro x y z h; rw [h, BitVec.xor_comm y, ← BitVec.xor_assoc]; simp
      rw [e _ _ _ this, BitVec.xor_assoc]; congr 1
      by_cases c1 : m w < min (8 * q) (nl - 8)
      · rw [decide_eq_true c1, decide_eq_false (by omega), decide_eq_true (by omega)]; simp [bitK]
      · rw [decide_eq_false c1]; by_cases c2 : m w < min (8 * (q + 1)) (nl - 8)
        · rw [decide_eq_true c2, decide_eq_true (by omega)]; simp [bitK]
        · rw [decide_eq_false c2, decide_eq_false (by omega)]; simp [bitK]⟩) ((nl - 1) / 8)
  let ⟨h⟩ ← allC _ (fun i => req (prs st (fun l => b (3 * l + i)) (nl - 8) (nl - (nl - 8))) (a i)) 3
  pure ⟨fun i => if hi : i < 3 then ⟨x i, fun w => decide (m w < nl) && (b (3 * m w + i)).b w, fun w hw => by
      have := h w hw i hi; rw [dot_prs hw _ _ (m w) _ _ (fun l a => hm w hw l (by omega)), ha w hw (by simp [bitK]) i hi] at this
      have e : ∀ x y z : K, x = y ^^^ z → y = z ^^^ x := by intro x y z h; rw [h, BitVec.xor_comm y, ← BitVec.xor_assoc]; simp
      rw [e _ _ _ this]
      by_cases c1 : m w < nl - 8
      · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; simp [bitK]
      · rw [decide_eq_false (by omega)]; by_cases c2 : m w < nl
        · rw [decide_eq_true c2, decide_eq_true (by omega)]; simp [bitK]
        · rw [decide_eq_false c2, decide_eq_false (by omega)]; simp [bitK]⟩ else bz, fun w hw i hi => by simp [hi]⟩
def dv (g : Nat → Bit) (w : Wv) : Nat := dg ((g 0).b w) ((g 1).b w) ((g 2).b w)
def eqG (a b : Nat → Bit) : G Bit fun r w => r.b w = decide (dv a w = dv b w) := do
  let ⟨m, h⟩ ← andB ((a 0).xor (b 0)).not ((a 1).xor (b 1)).not; let ⟨r, hr⟩ ← andB m ((a 2).xor (b 2)).not
  pure ⟨r, by sp; unfold dv; simp only [hr, h, not_b, xor_b]; cases (a 0).b w <;> cases (a 1).b w <;> cases (a 2).b w <;> cases (b 0).b w <;> cases (b 1).b w <;> cases (b 2).b w <;> decide⟩
def hotG (f m : Bit) (g : Nat → Bit) : G (Nat → Bit) fun h w => m.b w = (f.b w && (g 0).b w) → ∀ j < 8, (h j).b w = (f.b w && decide (j = dv g w)) := do
  let u := f.xor m; let ⟨a, ha⟩ ← andB u (g 1); let ⟨b, hb⟩ ← andB m (g 1)
  let ⟨p, hp⟩ ← andB (u.xor a) (g 2); let ⟨q, hq⟩ ← andB a (g 2); let ⟨r, hr⟩ ← andB (m.xor b) (g 2); let ⟨s, hs⟩ ← andB b (g 2)
  pure ⟨fun j => [(u.xor a).xor p, p, a.xor q, q, (m.xor b).xor r, r, b.xor s, s].getD j bz, by
    sp; intro hm j hj; unfold dv
    interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ, u, xor_b, hp, hq, hr, hs, ha, hb, hm] <;> cases f.b w <;> cases (g 0).b w <;> cases (g 1).b w <;> cases (g 2).b w <;> decide⟩
variable (P : Cell.Par)
def hLG (x : D3) : G (D Kv) fun r w => r.e w = hL P (e3 x w) := do let ⟨r, h⟩ ← HG P "qt" (x.1.l ++ x.2.1.l ++ x.2.2.l); pure ⟨r, h⟩
def hNG (a b : D Kv) : G (D Kv) fun r w => r.e w = hN P (a.e w) (b.e w) := do let ⟨r, h⟩ ← HG P "qt" (a.l ++ b.l); pure ⟨r, h⟩
def nodeG (b : Bit) (cur : D Kv) : G D3 fun r w => r.2.2.e w = hN P (r.1.e w) (r.2.1.e w) ∧ cur.e w = if b.b w then r.2.1.e w else r.1.e w := do
  let p ← nd; let q ← nd; let ⟨r, h⟩ ← selG (ck 0) (ck 12 ^^^ b.v.sc 60) (cd (kd P "qt")) p q cur
  pure ⟨(p, q, r), by
    sp; simp only [e_xor, e_sc, e_ck, e_cd, b.h w hw] at h; revert h; cases b.b w <;> intro h
    · have := h 12 (by simp) (by decide +kernel); exact ⟨this.1.trans (H64 ..), this.2.2.1 rfl⟩
    · have := h 48 (by simp) (by decide +kernel); exact ⟨this.1.trans (H64 ..), this.2.2.2.1 rfl⟩⟩
omit X in theorem dx_can' (a b) : (dx a b = a → b = Z) ∧ (dx a b = b → a = Z) := by
  have c : dx a b = dx b a := by simp [dx, BitVec.xor_comm]
  exact ⟨fun h => (dx_can _ _ a).1 (by rw [← c, h, Z_dx]), fun h => (dx_can _ _ b).1 (by rw [h, Z_dx])⟩
/-- the old and the new path take one binary step over the same sibling -/
def twoG (b : Bit) (x y : D Kv) : G (D Kv × D Kv × (Wv → Dg)) fun r w => r.1.e w = step P (b.b w) (x.e w) (r.2.2 w) ∧ r.2.1.e w = step P (b.b w) (y.e w) (r.2.2 w) := do
  let ⟨a, ha⟩ ← nodeG P b x; let ⟨e, he⟩ ← nodeG P b y; let ⟨s⟩ ← eqd (xd (xd a.1 e.1) (xd a.2.1 e.2.1)) (xd x y)
  pure ⟨(a.2.2, e.2.2, fun w => if b.b w then a.1.e w else a.2.1.e w), by
    sp; simp only [e_xd] at s; rw [ha.1, he.1, ha.2, he.2]; rw [ha.2, he.2] at s; revert s; cases b.b w <;> intro s
    · exact ⟨rfl, congrArg (hN P _) ((dx_eqZ ..).1 ((dx_can' ..).1 s)).symm⟩
    · exact ⟨rfl, congrArg (hN P · _) ((dx_eqZ ..).1 ((dx_can' ..).2 s)).symm⟩⟩
end ClearedLeafRows.SharedGadgets
