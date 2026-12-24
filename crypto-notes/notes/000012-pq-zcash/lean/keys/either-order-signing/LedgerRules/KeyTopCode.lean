import LedgerRules.CircuitSpec
import LedgerRules.SigBytesAddress
import LedgerRules.KeyTopPlanes
import Mathlib.Data.ZMod.Basic
/-! The code of a key top (12 planes) is a bijection onto lists of 96 words: what the lane must prove is an equation on the decoded planes. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits ChainSigSet
theorem bit_of {n k} (f : Nat → Bool) (h : k < n) : (num n f).testBit k = f k := by
  have := congrArg (·[k]?) (low_bits ((List.range n).map f)); simpa [ChainSigSet.low, num, h] using this
theorem num_lt (n f) : num n f < 2 ^ n := by simpa [num] using bits_lt ((List.range n).map f)
theorem num_eq {n x f} (h : x < 2 ^ n) (e : ∀ k < n, f k = x.testBit k) : num n f = x := Nat.eq_of_testBit_eq fun k => by
  by_cases g : k < n
  · rw [bit_of f g, e k g]
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.1 g)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (num_lt n f) this), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h this)]
theorem w4_lt (x : W4) : x.toNat < 2 ^ 256 ∧ W4.ofNat x.toNat = x := by
  obtain ⟨a, b, c, d⟩ := x; have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  simp only [W4.toNat, W4.ofNat, limbs, W4.mk.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
theorem w4_nat {n} (h : n < 2 ^ 256) : (W4.ofNat n).toNat = n := by simp only [W4.toNat, W4.ofNat, limbs, UInt64.toNat_ofNat']; omega
theorem enc_dec {l : List W4} (h : l.length = 96) {g} (e : ∀ j < 8, ∀ n < 256, g j n = decP l j n) : encP g = l := List.ext_getElem (by simp [encP, h]) fun i _ b => by
  simp only [encP, List.getElem_map, List.getElem_range]
  refine (congrArg _ (num_eq (w4_lt _).1 fun k m => ?_)).trans (w4_lt _).2
  rw [e _ (by omega) _ (by omega), decP, bit_of _ (by omega), show 8 * (i / 8) + (32 * (i % 8) + k / 8) / 32 = i by omega, show 8 * ((32 * (i % 8) + k / 8) % 32) + k % 8 = k by omega]; simp [b]
theorem dec_enc {g j n} (a : j < 8) (b : n < 256) (h : g j n < 2 ^ 12) : decP (encP g) j n = g j n := num_eq h fun p m => by
  have : 8 * p + n / 32 < 96 := by omega
  simp only [encP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some, w4_nat (num_lt ..)]
  rw [bit_of _ (by omega), show (8 * (n % 32) + j) % 8 = j by omega, show 32 * ((8 * p + n / 32) % 8) + (8 * (n % 32) + j) / 8 = n by omega, show (8 * p + n / 32) / 8 = p by omega]
/-- on the class's type of key tops, Vec 8 (Fin 4096) -/
def enc12 (h : Fin 8 × ZMod 256 → Fin 4096) : List W4 := encP fun j n => h (.ofNat 8 j, n)
def dec12 (l : List W4) : Fin 8 × ZMod 256 → Fin 4096 := fun p => ⟨decP l p.1 p.2.val, num_lt 12 _⟩
theorem enc12_dec12 (l : List W4) (h : l.length = 96) : enc12 (dec12 l) = l := enc_dec h fun j a n b => by simp [dec12, Nat.mod_eq_of_lt a, ZMod.val_natCast, Nat.mod_eq_of_lt b]
theorem dec12_enc12 (h) : dec12 (enc12 h) = h := funext fun p => Fin.ext ((dec_enc p.1.2 p.2.val_lt (Fin.isLt _)).trans (by simp))
/-- Prof.enc and Clean.enc for this code -/
theorem enc12_inj (a b) (e : enc12 a = enc12 b) : a = b := by rw [← dec12_enc12 a, e, dec12_enc12]
open TowerField RowChecker Leaf in
/-- ord_cell with the key tops read off the assignment (dec = dec12 for enc = enc12): the lane need only prove the ring equation and the ranges on the decoded planes -/
theorem ord_dec {E : Env W4} {G : Cls W4} {I : Inst} {net chid} (o : E.o = I.o) (cv : I.cv DomainTagNumber.ak = encW (tagCv net chid DomainTagNumber.ak)) (hk : ∀ l, I.o.H DomainTagNumber.ak l = hashT net chid DomainTagNumber.ak l) {P : LedgerRules.ChainCircuits.Par} (hP : P.Ok) (on : ∀ r, G.off r = false) (M : G.M = false) (C : G.C = P.C) (al : G.alg = 1)
    (t16 : G.T < 2 ^ 16) (d64 : G.d ≤ 64) {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {ex n p Ly gs xb} (k : checkW P G.T G.d I.cv ex n p Ly gs xb = true)
    {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) {dec : List W4 → E.Hh} (ed : ∀ l, l.length = 96 → E.enc (dec l) = l) {x : Nat → E.X} {vk}
    (lane : ∀ j < G.T, E.lift (vk j) = E.up (dec (planes w (xb.getD j []))) + E.f (x j) ∧ E.P (x j)) : ∃ y, ok G (EitherOrderSigning.L E G (decW (Leaf.d4 w 169)) vk y) = true ∧ ∀ j, (y.row j).h = dec (planes w (xb.getD j [])) ∧ (y.row j).x = x j :=
  ⟨_, ord_cell o cv hk hP on M C al t16 d64 hL k one bk rows (fun j b e => by simp only [List.getD_eq_getElem?_getD, e, Option.getD_some]; exact ed _ (by simp [planes])) lane, fun _ => ⟨rfl, rfl⟩⟩
#print axioms enc12_dec12
#print axioms enc12_inj
#print axioms ord_dec
end EitherOrderSigning
