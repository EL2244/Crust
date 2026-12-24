import Frm.EvKey
import Frm.AdExtQuad
import Frm.MacDefs
namespace Frm.Ev
open Skel Comp Lean.Grind Frm.Ad.Ext
attribute [local instance] Ring.intCast
variable {F K M Ct Pr Pb HX HY : Type} [CommRing F] [CommRing K]

/-- φ is a homomorphism of rings. -/
structure Scalars (φ : F → K) : Prop where
  add : ∀ r s, φ (r + s) = φ r + φ s
  mul : ∀ r s, φ (r * s) = φ r * φ s
  int : ∀ z : Int, φ z = z
variable {φ : F → K} (h : Scalars φ)
/-- K as a module over F, where r acts as φ r. -/
@[reducible] def Scalars.mod : Mod F K where
  toAdd := inferInstance
  toZero := inferInstance
  smul r a := φ r * a
  add_comm a b := by grind
  add_assoc a b c := by grind
  zero_add a := by grind
  smul_add r a b := by grind
  add_smul r s a := by rw [h.add]; grind
  mul_smul r s a := by rw [h.mul]; grind
  one_smul a := by have := h.int 1; rw [Ring.intCast_one, Ring.intCast_one] at this; rw [this]; grind
  zero_smul a := by have := h.int 0; rw [Ring.intCast_zero, Ring.intCast_zero] at this; rw [this]; grind
/-- **Module LWE with the scalars F**: the request is linear over F, and noise, bound on the error and opened value are those over K. -/
theorem ring_scalars {x : K} {N l w B b : Nat} {lo gen} {pub : _ → Pb} {enc : M → K} {dec} {guard : Pb → _ × _ × Pr → HP HX HY Bool} :
    letI := h.mod
    let L := ring x N l w B b lo gen pub enc dec guard
    L.Linear F ∧ L.gev F = L.gev K := by
  letI := h.mod
  have a : ∀ lo B (l : List K), spread F lo B l = spread K lo B l := fun lo B l => by
    induction l with
    | nil => rfl
    | cons β l ih =>
      simp only [spread, ih]
      exact congrArg _ (funext fun u => congrArg (Dist.map · _) (funext fun y => congrArg (· * β + y) (h.int u)))
  have s : ∀ b (l : List K), Small F b l = Small K b l := fun b l => by
    induction l with
    | nil => rfl
    | cons β l ih =>
      funext e
      simp only [Small, ih]
      exact congrArg _ (funext fun z => congrArg _ (funext fun e' => congrArg (fun c => _ ∧ _ ∧ e = c * β + e') (h.int z)))
  have m : φ (-1) = -1 := by
    have := h.int (-1); rwa [Ring.intCast_neg, Ring.intCast_neg, Ring.intCast_one, Ring.intCast_one] at this
  have d : ∀ y z : K, Key.sub F y z = Key.sub K y z := fun y z => congrArg (y + · * z) m
  exact ⟨fun a s u r => inner_lin a s u (φ r), by simp only [Lat.gev, a, s, funext fun y => funext (d y)]⟩
omit h

/-- F[x] / (x^(2^k) + 1) with its element x, by k square roots: x is −1 in F, and each step adjoins a root of the previous x. -/
def cyc (F : Type) [CommRing F] : Nat → (K : Type) × CommRing K × K
  | 0 => ⟨F, inferInstance, -1⟩
  | k + 1 => letI := (cyc F k).2.1; ⟨Quad (0 : (cyc F k).1) (cyc F k).2.2, inferInstance, ⟨0, 1⟩⟩
def Cyc (F : Type) [CommRing F] (k : Nat) : Type := (cyc F k).1
namespace Cyc
instance (k : Nat) : CommRing (Cyc F k) := (cyc F k).2.1
def x (F : Type) [CommRing F] (k : Nat) : Cyc F k := (cyc F k).2.2
def mk {k : Nat} (a b : Cyc F k) : Cyc F (k + 1) := (⟨a, b⟩ : Quad (0 : Cyc F k) (x F k))
def re {k : Nat} (z : Cyc F (k + 1)) : Cyc F k := Quad.re (a := 0) (b := x F k) z
def im {k : Nat} (z : Cyc F (k + 1)) : Cyc F k := Quad.im (a := 0) (b := x F k) z
/-- The element with the coefficients f, the coefficient of x^i, and the constants. -/
def of : (k : Nat) → (Nat → F) → Cyc F k
  | 0, f => f 0
  | k + 1, f => mk (of k fun i => f (2 * i)) (of k fun i => f (2 * i + 1))
def co : (k : Nat) → Nat → Cyc F k → F
  | 0, _, z => z
  | k + 1, i, z => co k (i / 2) (if i % 2 = 0 then re z else im z)
def const : (k : Nat) → F → Cyc F k
  | 0, r => r
  | k + 1, r => mk (const k r) 0

variable {k : Nat}
theorem mk_add (a b c d : Cyc F k) : mk a b + mk c d = mk (a + c) (b + d) := rfl
theorem mk_mul (a b c d : Cyc F k) : mk a b * mk c d = mk (a * c + x F k * (b * d)) (a * d + b * c) :=
  (rfl : _ = mk (a * c + x F k * (b * d)) (a * d + b * c + 0 * (b * d))).trans (by congr 1; grind)
theorem x_pow (j : Nat) : x F (k + 1) ^ (2 * j) = mk (x F k ^ j) 0 ∧ x F (k + 1) ^ (2 * j + 1) = mk 0 (x F k ^ j) := by
  have s : ∀ a b : Cyc F k, mk a b * x F (k + 1) = mk (x F k * b) a := fun a b => (mk_mul a b 0 1).trans (by congr 1 <;> grind)
  induction j with
  | zero =>
    have : x F (k + 1) ^ (2 * 0) = mk (x F k ^ 0) 0 := by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
    exact ⟨this, by rw [Semiring.pow_succ, this, s]; congr 1; grind⟩
  | succ j ih =>
    have : x F (k + 1) ^ (2 * (j + 1)) = mk (x F k ^ (j + 1)) 0 := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, Semiring.pow_succ, ih.2, s]; congr 1; grind
    exact ⟨this, by rw [Semiring.pow_succ, this, s]; congr 1; grind⟩
theorem const_hom : ∀ k, Scalars (const (F := F) k)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | k + 1 => ⟨fun r s => by simp only [const, mk_add, (const_hom k).add]; congr 1; grind,
      fun r s => by simp only [const, mk_mul, (const_hom k).mul]; congr 1 <;> grind, fun z => by simp only [const, (const_hom k).int]; rfl⟩
theorem co_lin : ∀ k i (y z : Cyc F k) (r : F), co k i (y + const k r * z) = co k i y + r * co k i z
  | 0, _, _, _, _ => rfl
  | k + 1, i, y, z, r => by
    have : y + const (k + 1) r * z = mk (re y + const k r * re z) (im y + const k r * im z) :=
      (congrArg (mk (re y) (im y) + ·) (mk_mul (const k r) 0 (re z) (im z))).trans (by rw [mk_add]; congr 1 <;> grind)
    rw [this]; simp only [co]
    split <;> exact co_lin k _ _ _ r
theorem co_zero : ∀ k i, co k i (0 : Cyc F k) = 0
  | 0, _ => rfl
  | k + 1, i => by simp only [co]; split <;> exact co_zero k _
theorem co_pow : ∀ k i j, i < 2 ^ k → j < 2 ^ k → co k i (x F k ^ j) = if i = j then 1 else 0
  | 0, i, j, hi, hj => by rw [show j = 0 by omega, show i = 0 by omega, Semiring.pow_zero]; rfl
  | k + 1, i, j, hi, hj => by
    have ih := co_pow k (i / 2) (j / 2) (by omega) (by omega)
    have p := x_pow (F := F) (k := k) (j / 2)
    by_cases c : j % 2 = 0
    · rw [show 2 * (j / 2) = j by omega] at p
      rw [p.1]; simp only [co]; split
      · exact ih.trans (by congr 1; exact propext (by omega))
      · exact (co_zero k _).trans (if_neg (by omega)).symm
    · rw [show 2 * (j / 2) + 1 = j by omega] at p
      rw [p.2]; simp only [co]; split
      · exact (co_zero k _).trans (if_neg (by omega)).symm
      · exact ih.trans (by congr 1; exact propext (by omega))
theorem co_of : ∀ k (f : Nat → F) i, i < 2 ^ k → co k i (of k f) = f i
  | 0, f, i, hi => by rw [show i = 0 by omega]; rfl
  | k + 1, f, i, hi => by
    simp only [co, of]; split
    · exact (co_of k _ _ (by omega)).trans (congrArg f (by omega))
    · exact (co_of k _ _ (by omega)).trans (congrArg f (by omega))
theorem co_ext : ∀ k (y z : Cyc F k), (∀ i, i < 2 ^ k → co k i y = co k i z) → y = z
  | 0, _, _, e => e 0 Nat.one_pos
  | k + 1, y, z, e => Quad.ext (a := (0 : Cyc F k)) (b := x F k)
      (co_ext k _ _ fun i hi => by
        have := e (2 * i) (by omega)
        simp only [co, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left i Nat.two_pos] at this; exact this)
      (co_ext k _ _ fun i hi => by
        have := e (2 * i + 1) (by omega)
        simp only [co, show (2 * i + 1) % 2 = 1 by omega, Nat.one_ne_zero, if_false, show (2 * i + 1) / 2 = i by omega] at this; exact this)
theorem x_order : ∀ k, x F k ^ 2 ^ k = -1
  | 0 => by show (-1 : F) ^ 1 = -1; grind
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, (x_pow _).1, x_order k]
    exact Quad.ext (a := (0 : Cyc F k)) (b := x F k) rfl (by show (0 : Cyc F k) = -0; grind)
/-- **The ring is F[x] / (x^N + 1) for N = 2^k**: x^N = −1, and N coefficients, which are linear over F and read the powers 1, x, …,
x^(N−1) as unit vectors, take all values and determine an element. -/
theorem basis (k : Nat) : x F k ^ 2 ^ k = -1 ∧ Scalars (const (F := F) k) ∧
    (∀ i (y z : Cyc F k) (r : F), co k i (y + const k r * z) = co k i y + r * co k i z) ∧
    (∀ i j, i < 2 ^ k → j < 2 ^ k → co k i (x F k ^ j) = if i = j then 1 else 0) ∧
    (∀ (f : Nat → F) i, i < 2 ^ k → co k i (of k f) = f i) ∧ ∀ y z : Cyc F k, (∀ i, i < 2 ^ k → co k i y = co k i z) → y = z :=
  ⟨x_order k, const_hom k, co_lin k, co_pow k, co_of k, co_ext k⟩
/-- **The ring has zero divisors** for N ≥ 4 if 2 is a square in F, so it fails the condition that a setting with MACs puts on its scalars. -/
theorem not_free {c : F} (hc : c * c = 2) (h1 : (1 : F) ≠ 0) (k : Nat) : ¬ Mac.Free (Cyc F (k + 2)) (Cyc F (k + 2)) := fun h => by
  have H := const_hom (F := F) (k + 2)
  have p := Nat.two_pow_pos k
  have q : 2 ^ (k + 2) = 2 ^ k * 4 := Nat.pow_add 2 k 2
  let v : F → Cyc F (k + 2) := fun c => x F _ ^ 0 + const _ c * x F _ ^ 2 ^ k + const _ 1 * x F _ ^ (2 ^ k + 2 ^ k)
  have ne : ∀ c, v c ≠ 0 := fun c e => by
    have := congrArg (co (k + 2) 0) e
    rw [co_lin, co_lin, co_zero, co_pow _ _ _ (by omega) (by omega), co_pow _ _ _ (by omega) (by omega), co_pow _ _ _ (by omega) (by omega),
      if_pos rfl, if_neg (by omega), if_neg (by omega)] at this
    exact h1 (by grind)
  refine (h (v c) (v (-c)) ?_).elim (ne c) (ne (-c))
  have o := x_order (F := F) (k + 2)
  have one : const (k + 2) (1 : F) = 1 := by have := H.int 1; rwa [Ring.intCast_one, Ring.intCast_one] at this
  have zero : const (k + 2) (0 : F) = 0 := by have := H.int 0; rwa [Ring.intCast_zero, Ring.intCast_zero] at this
  have two := H.add 1 1
  have sq := H.mul c c
  have ng := H.add c (-c)
  rw [show c + -c = 0 by grind, zero] at ng
  rw [hc, show (2 : F) = 1 + 1 by grind, two, one] at sq
  rw [show 2 ^ (k + 2) = 2 ^ k + 2 ^ k + (2 ^ k + 2 ^ k) by omega, Semiring.pow_add, Semiring.pow_add] at o
  show v c * v (-c) = 0
  simp only [v, one, Semiring.pow_add, Semiring.pow_zero]
  generalize x F (k + 2) ^ 2 ^ k = y at o
  generalize const (k + 2) c = s at sq ng
  generalize const (k + 2) (-c) = s' at ng
  grind
end Cyc

end Frm.Ev
