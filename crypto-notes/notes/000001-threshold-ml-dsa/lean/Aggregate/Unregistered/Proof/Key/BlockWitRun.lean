import Aggregate.Circuit.Statement.Gates
import Aggregate.Unregistered.Proof.Key.Shake

namespace Aggregate.Circuit.Unregistered.Wit

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Unregistered.Sh

abbrev Lw := Fin 5 → Fin 5 → W

def bitsOf (a : Lw) : St := fun x y s => (a x y).getLsbD s.val
def colW (a : Lw) (x : Fin 5) : W := a x 0 ^^^ (a x 1 ^^^ (a x 2 ^^^ (a x 3 ^^^ a x 4)))
def thetaW (a : Lw) : Lw := fun x y => a x y ^^^ (colW a (x - 1) ^^^ (colW a (x + 1)).rotateLeft 1)
def rhoW (a : Lw) : Lw := fun x y => (a x y).rotateLeft (rhoOff y x).val
def piW (a : Lw) : Lw := fun x y => a (x + 3 * y) x
def chiW (a : Lw) : Lw := fun x y => a x y ^^^ (~~~(a (x + 1) y) &&& a (x + 2) y)
def iotaW (rc : W) (a : Lw) : Lw := fun x y => a x y ^^^ (if x = 0 ∧ y = 0 then rc else 0)
def rndW (a : Lw) (rc : W) : Lw := iotaW rc (chiW (piW (rhoW (thetaW a))))

theorem rot_bit (w : W) (r s : Fin 64) : (w.rotateLeft r.val).getLsbD s.val = w.getLsbD (s - r).val := by
  rw [getLsbD_rotl _ _ _ s.isLt, Fin.sub_def]
  have := r.isLt
  have := s.isLt
  congr 1
  simp only
  omega

theorem bits_rnd (a : Lw) (rc : W) : bitsOf (rndW a rc) = rnd (bitsOf a) rc := by
  have h1 : ∀ a, bitsOf (thetaW a) = theta (bitsOf a) := fun a => by
    funext x y s
    have h1 : ∀ w : W, (w.rotateLeft 1).getLsbD s.val = w.getLsbD (s - 1).val := fun w => rot_bit w 1 s
    simp only [bitsOf, thetaW, theta, colW, colPar, BitVec.getLsbD_xor, h1]
  have h2 : ∀ a, bitsOf (rhoW a) = rho (bitsOf a) := fun a => by
    funext x y s
    simp only [bitsOf, rhoW, rho, rot_bit]
  have h3 : ∀ a, bitsOf (piW a) = piStep (bitsOf a) := fun a => (piStep_form (bitsOf a)).symm
  have h4 : ∀ a, bitsOf (chiW a) = chiStep (bitsOf a) := fun a => by
    funext x y s
    simp only [bitsOf, chiW, chiStep, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, s.isLt, decide_true,
      Bool.true_and]
  have h5 : ∀ a, bitsOf (iotaW rc a) = iota rc (bitsOf a) := fun a => by
    funext x y s
    simp only [bitsOf, iotaW, iota, rcBit, BitVec.getLsbD_xor]
    by_cases h : x = 0 ∧ y = 0
    · rw [if_pos h, decide_eq_true h, Bool.true_and]
    · rw [if_neg h, decide_eq_false h, Bool.false_and]; simp
  rw [rndW, h5, h4, h3, h2, h1]; rfl

def view (s : ℕ) : Lw := fun x y => BitVec.ofNat 64 (s >>> (64 * (x.val + 5 * y.val)))

def packL : List W → ℕ
  | [] => 0
  | w :: l => 2 ^ 64 * packL l + w.toNat

def pack (a : Lw) : ℕ := packL ((List.range 25).map fun l => a (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)))

theorem packL_get : ∀ (l : List W) (i : ℕ), BitVec.ofNat 64 (packL l >>> (64 * i)) = l.getD i 0
  | [], i => by simp [packL]
  | w :: l, 0 => by
      apply BitVec.eq_of_toNat_eq
      rw [packL, Nat.mul_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mul_add_mod, List.getD_cons_zero,
        Nat.mod_eq_of_lt w.isLt]
  | w :: l, i + 1 => by
      rw [List.getD_cons_succ, ← packL_get l i, packL, show 64 * (i + 1) = 64 + 64 * i by ring, Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 64, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt w.isLt, Nat.add_zero]

theorem view_pack (a : Lw) : view (pack a) = a := by
  funext x y
  have hx := x.isLt; have hy := y.isLt
  rw [view, pack, packL_get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some]
  congr 1 <;> exact Fin.ext (by simp only [Fin.val_ofNat]; omega)

def force (n : ℕ) (k : ℕ → ℕ) : ℕ := Nat.casesOn n (k 0) fun m => k (m + 1)

theorem force_eq (n : ℕ) (k : ℕ → ℕ) : force n k = k n := by cases n <;> rfl

def roundsN : List W → ℕ → ℕ
  | [], s => s
  | rc :: l, s => force (pack (rndW (view s) rc)) (roundsN l)

theorem roundsN_eq : ∀ (l : List W) (s : ℕ), bitsOf (view (roundsN l s)) = l.foldl rnd (bitsOf (view s))
  | [], _ => rfl
  | rc :: l, s => by rw [roundsN, force_eq, roundsN_eq l, view_pack, bits_rnd, List.foldl_cons]

theorem keccak_eq {s t : ℕ} (h : roundsN RC s = t) : keccakF (bitsOf (view s)) = bitsOf (view t) := by
  rw [← h, roundsN_eq, keccakF]

theorem view_bit (s : ℕ) (x y : Fin 5) (b : Fin 64) :
    bitsOf (view s) x y b = s.testBit (64 * (5 * y.val + x.val) + b.val) := by
  rw [bitsOf, view, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, decide_eq_true b.isLt, Bool.true_and, Nat.add_comm x.val]

def sbitN (st : List ℕ) (i : ℕ) : Bool := (st.getD (i / 1344 + 1) 0).testBit (i % 1344)

def dnumN (st : List ℕ) (a : ℕ) : ℕ := ((List.range 23).map fun e => (sbitN st (24 * a + e)).toNat * 2 ^ e).sum

def drawN (st : List ℕ) (a : ℕ) : Option ℕ := if 8380417 ≤ dnumN st a then none else some (dnumN st a)

attribute [local irreducible] keccakF draw

theorem draw_of_states (seed : List Octet) (hl : seed.length = 34) (st : List ℕ)
    (h0 : ∀ i < 1600, padBit seed i = (st.getD 0 0).testBit i)
    (hs : ∀ u < 5, roundsN RC (st.getD u 0) = st.getD (u + 1) 0) : ∀ a < 280, draw seed a = drawN st a := by
  have hf : first seed = bitsOf (view (st.getD 0 0)) := by
    funext x y b
    have hx := x.isLt; have hy := y.isLt; have hb := b.isLt
    rw [view_bit, first, h0 _ (by omega)]
  have hst : ∀ u < 5, stAt seed u = bitsOf (view (st.getD (u + 1) 0)) := by
    intro u
    induction u with
    | zero => intro _; rw [← keccak_eq (hs 0 (by omega)), ← hf]; rfl
    | succ u ih =>
      intro g
      rw [← keccak_eq (hs _ g), ← ih (by omega), stAt, Function.iterate_succ_apply']
      rfl
  have hb : ∀ i < 6720, sbit seed i = sbitN st i := fun i hi => by
    rw [sbit, hst _ (by omega), Shake.ofState_getD, if_pos (by omega), view_bit, sbitN]
    simp only [Fin.val_ofNat]
    congr 1
    omega
  intro a ha
  have e : dnum (sbit seed) a = dnumN st a := by
    rw [dnum, dnumN, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl fun e he => by rw [hb _ (by have := Finset.mem_range.1 he; omega)]
  rw [draw_eq seed hl, e, drawN]

end Aggregate.Circuit.Unregistered.Wit
