import Aggregate.Circuit.Proof.Slot.Sib

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Zerocheck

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

theorem bits_theta (a : Lw) : bitsOf (thetaW a) = theta (bitsOf a) := by
  funext x y s
  have h1 : ∀ w : W, (w.rotateLeft 1).getLsbD s.val = w.getLsbD (s - 1).val := fun w => rot_bit w 1 s
  simp only [bitsOf, thetaW, theta, colW, colPar, BitVec.getLsbD_xor, h1]

theorem bits_rho (a : Lw) : bitsOf (rhoW a) = rho (bitsOf a) := by
  funext x y s
  simp only [bitsOf, rhoW, rho, rot_bit]

theorem bits_pi (a : Lw) : bitsOf (piW a) = piStep (bitsOf a) := (piStep_form (bitsOf a)).symm

theorem bits_chi (a : Lw) : bitsOf (chiW a) = chiStep (bitsOf a) := by
  funext x y s
  simp only [bitsOf, chiW, chiStep, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, s.isLt, decide_true,
    Bool.true_and]

theorem bits_iota (rc : W) (a : Lw) : bitsOf (iotaW rc a) = iota rc (bitsOf a) := by
  funext x y s
  simp only [bitsOf, iotaW, iota, rcBit, BitVec.getLsbD_xor]
  by_cases h : x = 0 ∧ y = 0
  · rw [if_pos h, decide_eq_true h, Bool.true_and]
  · rw [if_neg h, decide_eq_false h, Bool.false_and]; simp

theorem bits_rnd (a : Lw) (rc : W) : bitsOf (rndW a rc) = rnd (bitsOf a) rc := by
  rw [rndW, bits_iota, bits_chi, bits_pi, bits_rho, bits_theta]; rfl

def eqW (a b : W) : Bool := Nat.beq a.toNat b.toNat

theorem eqW_eq {a b : W} (h : eqW a b = true) : a = b := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)

def stW (z : ℕ → W) (t : ℕ) : Lw := fun x y => z ((x.val + 5 * y.val) * 2 ^ tl + t)
def prevW (u : Call) (z : ℕ → W) (r : ℕ) : Lw :=
  if r = 0 then fun x y => (u.input (lane x y)).eval z else stW z (u.t0 + r - 1)

def roundB (u : Call) (z : ℕ → W) (r : ℕ) : Bool :=
  (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    eqW (stW z (u.t0 + r) x y) (rndW (prevW u z r) (u.rc.getD r 0) x y)

def unitB (u : Call) (z : ℕ → W) : Bool := (List.range u.rc.length).all (roundB u z)

theorem unitB_ok (u : Call) (z : ℕ → W) (h : unitB u z = true) : u.Ok tl z := by
  intro r hr
  have h1 := List.all_eq_true.1 h r (List.mem_range.2 hr)
  have h2 : stW z (u.t0 + r) = rndW (prevW u z r) (u.rc.getD r 0) := by
    funext x y
    exact eqW_eq (List.all_eq_true.1 (List.all_eq_true.1 h1 x (List.mem_finRange x)) y (List.mem_finRange y))
  have h3 : state tl z (u.t0 + r) = bitsOf (stW z (u.t0 + r)) := rfl
  have h4 : u.prev tl z r = bitsOf (prevW u z r) := by
    unfold Call.prev prevW
    split_ifs <;> rfl
  rw [h3, h4, h2, bits_rnd, List.getD_eq_getElem _ _ hr]

def andB (z : ℕ → W) (x : AndW) : Bool := eqW (x.1.eval z &&& x.2.1.eval z) (x.2.2.1.eval z)

theorem andB_ok {z : ℕ → W} {l : List AndW} (h : l.all (andB z) = true) : ∀ x ∈ l, x.Ok z :=
  fun x hx => eqW_eq (List.all_eq_true.1 h x hx)

theorem check_of_parts (m : List Octet) (z : ℕ → W)
    (hu : ∀ u ∈ u0 m ++ [u1 m] ++ u2 ++ u3, u.Ok tl z)
    (h0 : ∀ x ∈ row0 m ++ glueAnds ++ selAnds ++ sibAnds8 sL, x.Ok z)
    (hcol : (linCol sL.proj).eval z &&& low 49 = 0) (hsp : (linSp sL.proj).eval z &&& low 49 = 0)
    (hsign : (linSign sL.proj).eval z &&& low 49 = 0)
    (hd : ∀ x ∈ decodeAnds, x.Ok z) (hc : ∀ x ∈ countAnds, x.Ok z) : (slotCirc m).check z := by
  refine ⟨by rw [slotCirc_units, slotCirc_tl]; exact hu, ?_⟩
  rw [slotCirc_rows]
  refine (pairUp_ok z (ands m)).2 fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨m1, e1⟩ := linear_spec _ (pre_masked m) (linCol sL.proj) 49 (by norm_num)
    obtain ⟨m2, e2⟩ := linear_spec _ m1 (linSp sL.proj) 49 (by norm_num)
    obtain ⟨-, e3⟩ := linear_spec _ m2 (linSign sL.proj) 49 (by norm_num)
    exact (e3 z).2 ⟨(e2 z).2 ⟨(e1 z).2 ⟨h0, hcol⟩, hsp⟩, hsign⟩ x hx
  · rcases List.mem_append.1 hx with hx | hx
    · exact hd x hx
    · exact hc x hx

def ofLanes32 (ls : List ℕ) (j : ℕ) : W := BitVec.ofNat 64 (Nat.shiftRight (ls.getD (j / 256) 0) (64 * (j % 256)))

end Aggregate.Circuit.Rounds.Circ.Slot
