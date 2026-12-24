import Model.Base
import Model.Quad
namespace Fields
open Lean.Grind
/-- K[∛a]: triples x + y Y + z Y². -/
structure Cube (K : Type) (a : K) where
  x : K
  y : K
  z : K

namespace Cube
variable {K : Type} {a : K}

theorem ext' {u v : Cube K a} (h1 : u.x = v.x) (h2 : u.y = v.y) (h3 : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

section Ring
variable [CommRing K]
attribute [local instance] Semiring.natCast Ring.intCast

protected def add (u v : Cube K a) : Cube K a := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
protected def mul (u v : Cube K a) : Cube K a :=
  ⟨u.x * v.x + a * (u.y * v.z + u.z * v.y), u.x * v.y + u.y * v.x + a * (u.z * v.z), u.x * v.z + u.y * v.y + u.z * v.x⟩
protected def neg (u : Cube K a) : Cube K a := ⟨-u.x, -u.y, -u.z⟩
protected def sub (u v : Cube K a) : Cube K a := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
protected def npow (u : Cube K a) : Nat → Cube K a
  | 0 => ⟨1, 0, 0⟩
  | n + 1 => Cube.mul (Cube.npow u n) u

instance : CommRing (Cube K a) where
  add := Cube.add
  mul := Cube.mul
  neg := Cube.neg
  sub := Cube.sub
  natCast := ⟨fun n => ⟨(n : K), 0, 0⟩⟩
  ofNat := fun n => ⟨⟨OfNat.ofNat n, 0, 0⟩⟩
  nsmul := ⟨fun n u => Cube.mul ⟨(n : K), 0, 0⟩ u⟩
  npow := ⟨Cube.npow⟩
  intCast := ⟨fun i => ⟨(i : K), 0, 0⟩⟩
  zsmul := ⟨fun i u => Cube.mul ⟨(i : K), 0, 0⟩ u⟩
  add_zero u := show Cube.add u ⟨0, 0, 0⟩ = u by refine ext' ?_ ?_ ?_ <;> simp only [Cube.add] <;> grind
  add_comm u v := show Cube.add u v = Cube.add v u by refine ext' ?_ ?_ ?_ <;> simp only [Cube.add] <;> grind
  add_assoc u v w := show Cube.add (Cube.add u v) w = Cube.add u (Cube.add v w) by
    refine ext' ?_ ?_ ?_ <;> simp only [Cube.add] <;> grind
  mul_assoc u v w := show Cube.mul (Cube.mul u v) w = Cube.mul u (Cube.mul v w) by
    refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul] <;> grind
  mul_comm u v := show Cube.mul u v = Cube.mul v u by refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul] <;> grind
  mul_one u := show Cube.mul u ⟨1, 0, 0⟩ = u by refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul] <;> grind
  one_mul u := show Cube.mul ⟨1, 0, 0⟩ u = u by refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul] <;> grind
  mul_zero u := show Cube.mul u ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ by refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul] <;> grind
  right_distrib u v w := show Cube.mul (Cube.add u v) w = Cube.add (Cube.mul u w) (Cube.mul v w) by
    refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul, Cube.add] <;> grind
  left_distrib u v w := show Cube.mul u (Cube.add v w) = Cube.add (Cube.mul u v) (Cube.mul u w) by
    refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul, Cube.add] <;> grind
  zero_mul u := show Cube.mul ⟨0, 0, 0⟩ u = ⟨0, 0, 0⟩ by refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ext' (Semiring.ofNat_succ n) (by show (0 : K) = 0 + 0; grind) (by show (0 : K) = 0 + 0; grind)
  ofNat_eq_natCast n := ext' (Semiring.ofNat_eq_natCast n) rfl rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel u := show Cube.add (Cube.neg u) u = ⟨0, 0, 0⟩ by refine ext' ?_ ?_ ?_ <;> simp only [Cube.add, Cube.neg] <;> grind
  sub_eq_add_neg u v := show Cube.sub u v = Cube.add u (Cube.neg v) by
    refine ext' ?_ ?_ ?_ <;> simp only [Cube.add, Cube.neg, Cube.sub] <;> grind
  neg_zsmul i u := show Cube.mul ⟨((-i : Int) : K), 0, 0⟩ u = Cube.neg (Cube.mul ⟨((i : Int) : K), 0, 0⟩ u) by
    rw [Ring.intCast_neg]; generalize ((i : Int) : K) = c
    refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul, Cube.neg] <;> grind
  zsmul_natCast_eq_nsmul n u := by
    show Cube.mul ⟨((n : Int) : K), 0, 0⟩ u = Cube.mul ⟨(n : K), 0, 0⟩ u
    rw [Ring.intCast_natCast]
  intCast_ofNat n := ext' (Ring.intCast_ofNat n) rfl rfl
  intCast_neg i := ext' (Ring.intCast_neg i) (by show (0 : K) = -0; grind) (by show (0 : K) = -0; grind)

theorem add_def (u v : Cube K a) : u + v = Cube.add u v := rfl
theorem mul_def (u v : Cube K a) : u * v = Cube.mul u v := rfl

/-- The embedding of K, and the adjoined root. -/
def emb (a : K) (c : K) : Cube K a := ⟨c, 0, 0⟩
def root (a : K) : Cube K a := ⟨0, 1, 0⟩

theorem emb_add (b c : K) : emb a (b + c) = emb a b + emb a c := by
  refine ext' ?_ ?_ ?_ <;> simp only [add_def, Cube.add, emb] <;> grind
theorem emb_mul (b c : K) : emb a (b * c) = emb a b * emb a c := by
  refine ext' ?_ ?_ ?_ <;> simp only [mul_def, Cube.mul, emb] <;> grind
theorem emb_one : emb a 1 = 1 := rfl
theorem root_cube : root a * root a * root a = emb a a := by
  refine ext' ?_ ?_ ?_ <;> simp only [mul_def, Cube.mul, emb, root] <;> grind
theorem root_pow (j : Nat) : root a ^ (3 * j) = emb a (a ^ j) := by
  induction j with
  | zero => rw [Semiring.pow_zero a]; rfl
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih, Semiring.pow_succ a,
      emb_mul, ← root_cube, Semiring.mul_assoc, Semiring.mul_assoc, Semiring.mul_assoc]

/-- The norm, and the element whose product with u is the norm. -/
def norm (u : Cube K a) : K := u.x * u.x * u.x + a * (u.y * u.y * u.y) + a * a * (u.z * u.z * u.z) - 3 * a * (u.x * u.y * u.z)
def adj (u : Cube K a) : Cube K a := ⟨u.x * u.x - a * (u.y * u.z), a * (u.z * u.z) - u.x * u.y, u.y * u.y - u.x * u.z⟩

theorem norm_mul (u v : Cube K a) : norm (u * v) = norm u * norm v := by
  simp only [mul_def, Cube.mul, norm]; grind
theorem norm_root : norm (root a) = a := by simp only [norm, root]; grind
theorem mul_adj (u : Cube K a) : u * adj u = emb a (norm u) := by
  refine ext' ?_ ?_ ?_ <;> simp only [mul_def, Cube.mul, emb, adj, norm] <;> grind
theorem adj_adj (u : Cube K a) : adj (adj u) = emb a (norm u) * u := by
  refine ext' ?_ ?_ ?_ <;> simp only [mul_def, Cube.mul, emb, adj, norm] <;> grind
theorem root_not_square (ha : ∀ x : K, x * x ≠ a) (u : Cube K a) : u * u ≠ root a := fun h =>
  ha (norm u) (by rw [← norm_mul, h, norm_root])

end Ring

section Field
variable [Field K]

theorem adj_ne_zero (ha : ∀ x : K, x * x * x ≠ a) (u : Cube K a) (hu : u ≠ 0) : adj u ≠ 0 := by
  intro h
  have h1 : u.x * u.x - a * (u.y * u.z) = 0 := congrArg Cube.x h
  have h2 : a * (u.z * u.z) - u.x * u.y = 0 := congrArg Cube.y h
  have h3 : u.y * u.y - u.x * u.z = 0 := congrArg Cube.z h
  by_cases hz : u.z = 0
  · have e1 : u.x * u.x = 0 := by grind
    have e2 : u.y * u.y = 0 := by grind
    have hx : u.x = 0 := by rcases Field.of_mul_eq_zero e1 with h | h <;> exact h
    have hy : u.y = 0 := by rcases Field.of_mul_eq_zero e2 with h | h <;> exact h
    exact hu (ext' hx hy hz)
  · apply ha (u.y * u.z⁻¹)
    have e := Field.mul_inv_cancel hz
    generalize u.z⁻¹ = w at e
    have : u.y * w * (u.y * w) * (u.y * w) - a =
        w * w * w * u.y * (u.y * u.y - u.x * u.z) - w * w * w * u.z * (a * (u.z * u.z) - u.x * u.y) +
          a * (u.z * w * (u.z * w) * (u.z * w) - 1) := by grind
    rw [h2, h3, e] at this
    grind

theorem norm_ne_zero (ha : ∀ x : K, x * x * x ≠ a) (u : Cube K a) (hu : u ≠ 0) : norm u ≠ 0 := fun h =>
  adj_ne_zero ha _ (adj_ne_zero ha u hu) (by rw [adj_adj, h]; exact Semiring.zero_mul u)

protected def inv (u : Cube K a) : Cube K a := adj u * emb a (norm u)⁻¹

/-- K a field and a not a cube: K[∛a] is a field. -/
@[reducible] def field (ha : ∀ x : K, x * x * x ≠ a) : Field (Cube K a) :=
  fieldOfInv Cube.inv
    (fun h => Field.zero_ne_one (α := K) (congrArg Cube.x h))
    (show Cube.mul (adj ⟨0, 0, 0⟩) _ = ⟨0, 0, 0⟩ by refine ext' ?_ ?_ ?_ <;> simp only [Cube.mul, adj, emb] <;> grind)
    (fun u hu => by rw [Cube.inv, ← Semiring.mul_assoc, mul_adj, ← emb_mul, Field.mul_inv_cancel (norm_ne_zero ha u hu), emb_one])

end Field
end Cube

theorem not_cube {n a : Nat} (hf : ∀ x, x % n ≠ 0 → x ^ (n - 1) % n = 1) (h3 : 3 * ((n - 1) / 3) = n - 1) (h0 : a % n ≠ 0)
    (ha : a ^ ((n - 1) / 3) % n ≠ 1) (x : Nat) : x * x * x % n ≠ a % n := by
  intro hx
  by_cases hx0 : x % n = 0
  · rw [Nat.mul_mod, hx0, Nat.mul_zero, Nat.zero_mod] at hx; exact h0 hx.symm
  · apply ha
    rw [Nat.pow_mod, ← hx, ← Nat.pow_mod, show x * x * x = x ^ 3 by rw [Nat.pow_succ, Nat.pow_two], ← Nat.pow_mul, h3]
    exact hf x hx0
theorem not_cube_17_P : ∀ x, x * x * x % P ≠ 17 % P :=
  not_cube fermat_P (by decide +kernel) (by decide +kernel) (by pow_mod_decide)
end Fields
namespace MM
open Lean.Grind Fields

instance (p : Nat) : FinT (Zp p) := inferInstanceAs (FinT (Fin p))
theorem card_Zp (p : Nat) : card (Zp p) = p := card_fin p

instance {K : Type} [FinT K] (a : K) : FinT (Quad K a) where
  elems := (univ (K × K)).map fun x => ⟨x.1, x.2⟩
  nodup := nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e =>
    Prod.ext (congrArg Quad.re e) (congrArg Quad.im e)
  complete := fun x => List.mem_map.2 ⟨(x.re, x.im), mem_univ _, rfl⟩

theorem lsum_range_two_mul {R : Type} [CommRing R] (d : Nat) (g : Nat → R) :
    lsum (List.range (2 * d)) g = lsum (List.range d) fun j => g (2 * j) + g (2 * j + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by omega, lsum_range_succ, lsum_range_succ, ih, lsum_range_succ]
    grind

theorem quad_hom {L : Type} [Field L] (g : L) (hg : ∀ x : L, x * x ≠ g) :
    @IsHom L (Quad L g) _ (Quad.field hg).toCommRing (Quad.emb g) :=
  @IsHom.mk L (Quad L g) _ (Quad.field hg).toCommRing _ Quad.emb_add Quad.emb_mul Quad.emb_one

theorem quad_sum {K L : Type} [Field K] [Field L] (X : Ext K L) (c : Nat → K) :
    lsum (List.range (2 * X.dim)) (fun k => Quad.emb X.Z (X.emb (c k)) * Quad.root X.Z ^ k)
      = (⟨X.ofCoords fun j => c (2 * j), X.ofCoords fun j => c (2 * j + 1)⟩ : Quad L X.Z) := by
  rw [lsum_range_two_mul]
  unfold Ext.ofCoords
  have hp : ∀ j : Nat, Quad.root X.Z ^ (2 * j) = Quad.emb X.Z (X.Z ^ j) := by
    intro j
    induction j with
    | zero => rw [Semiring.pow_zero X.Z]; rfl
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, ih,
        Semiring.mul_assoc, Quad.root_mul_root, ← Quad.emb_mul, Semiring.pow_succ]
  generalize List.range X.dim = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [lsum_cons, ih, Semiring.pow_succ, hp]
    refine Quad.ext' ?_ ?_
    · simp only [Quad.add_re, Quad.mul_re, Quad.mul_im, Quad.emb, Quad.root, lsum_cons]; grind
    · simp only [Quad.add_im, Quad.mul_im, Quad.mul_re, Quad.emb, Quad.root, lsum_cons]; grind

/-- One quadratic step on an extension whose generator is no square: the degree doubles, and the new generator
is a square root of the old one. -/
def Ext.step {K L : Type} [Field K] [Field L] (X : Ext K L) (hg : ∀ x : L, x * x ≠ X.Z) :
    @Ext K (Quad L X.Z) _ (Quad.field hg) :=
  letI := Quad.field hg
  { dim := 2 * X.dim
    emb := fun c => Quad.emb X.Z (X.emb c)
    hom := X.hom.comp (quad_hom X.Z hg)
    Z := Quad.root X.Z
    coord := fun e k => if k % 2 = 0 then X.coord e.re (k / 2) else X.coord e.im (k / 2)
    span := fun e => by
      refine (quad_sum X _).trans (Quad.ext' ?_ ?_)
      · show X.ofCoords _ = e.re
        rw [X.ofCoords_congr (c' := X.coord e.re) fun k _ => by
          rw [if_pos (by omega)]; congr 1; omega, X.ofCoords_coord]
      · show X.ofCoords _ = e.im
        rw [X.ofCoords_congr (c' := X.coord e.im) fun k _ => by
          rw [if_neg (by omega)]; congr 1; omega, X.ofCoords_coord]
    indep := fun c h k hk => by
      have h' := (quad_sum X c).symm.trans h
      have h1 := X.indep _ (congrArg Quad.re h') (k / 2) (by omega)
      have h2 := X.indep _ (congrArg Quad.im h') (k / 2) (by omega)
      by_cases e : k % 2 = 0
      · rwa [show 2 * (k / 2) = k by omega] at h1
      · rwa [show 2 * (k / 2) + 1 = k by omega] at h2 }

/-- A finite field L = K[Z] with Z ^ dim = a, Z no square and -1 a square. -/
structure Lvl (K : Type) [Field K] (a : K) where
  L : Type
  fld : Field L
  fin : FinT L
  X : Ext K L
  hZ : ∀ x : L, x * x ≠ X.Z
  i : L
  hi : i * i = -1
  Zpow : X.Z ^ X.dim = X.emb a

namespace Lvl
variable {K : Type} [Field K] {a : K}
instance (T : Lvl K a) : Field T.L := T.fld
instance (T : Lvl K a) : FinT T.L := T.fin

def base [FinT K] (ha : ∀ x : K, x * x ≠ a) (i : K) (hi : i * i = -1) : Lvl K a where
  L := K
  fld := inferInstance
  fin := inferInstance
  X := { Ext.refl K with Z := a
                         span := fun e => by simp only [Ext.refl, List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil]; grind
                         indep := fun c h k hk => by
                           simp only [Ext.refl, List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil] at h hk
                           have : k = 0 := by omega
                           subst this; grind }
  hZ := ha
  i := i
  hi := hi
  Zpow := Semiring.pow_one a

def step (T : Lvl K a) : Lvl K a where
  L := Quad T.L T.X.Z
  fld := Quad.field T.hZ
  fin := inferInstance
  X := T.X.step T.hZ
  hZ := Quad.root_not_square T.hZ T.hi
  i := Quad.emb T.X.Z T.i
  hi := by
    show Quad.emb T.X.Z T.i * Quad.emb T.X.Z T.i = -1
    rw [← Quad.emb_mul, T.hi]
    exact Quad.ext' rfl (by show (0 : T.L) = -0; grind)
  Zpow := by
    show Quad.root T.X.Z ^ (2 * T.X.dim) = Quad.emb T.X.Z (T.X.emb a)
    rw [← T.Zpow]
    generalize T.X.dim = j
    induction j with
    | zero => rw [Semiring.pow_zero T.X.Z]; rfl
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, ih,
        Semiring.mul_assoc, Quad.root_mul_root, ← Quad.emb_mul, Semiring.pow_succ]

def tower (B : Lvl K a) : Nat → Lvl K a
  | 0 => B
  | n + 1 => (tower B n).step

theorem dim_tower (B : Lvl K a) (n : Nat) : (tower B n).X.dim = 2 ^ n * B.X.dim := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    show 2 * (tower B n).X.dim = _
    rw [ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2]

end Lvl

theorem Zp.not_square {p : Nat} [FermatPrime p] (a : Nat) (h : ∀ x, x * x % p ≠ a % p) (x : Zp p) :
    x * x ≠ (OfNat.ofNat a : Zp p) := fun e => h x.val (by rw [← Zp.val_mul, e, Zp.val_lit])

theorem Zp.sq_neg_one {p : Nat} [FermatPrime p] (i : Nat) (h : i * i % p = p - 1) :
    Zp.ofNat p i * Zp.ofNat p i = -1 :=
  Zp.ext (by rw [Zp.val_mul, Zp.val_ofNat, Zp.val_neg_one, ← Nat.mul_mod, h])

/-- The towers over (F_P, 17) and (F_q, 5). -/
def towerP (n : Nat) : Lvl FP 17 :=
  (Lvl.base (Zp.not_square 17 not_square_17) (Zp.ofNat P iP) (Zp.sq_neg_one iP neg_one_square.1)).tower n
def towerQ (n : Nat) : Lvl Fq 5 :=
  (Lvl.base (Zp.not_square 5 five_not_square) (Zp.ofNat q iq) (Zp.sq_neg_one iq neg_one_square.2)).tower n

theorem dim_towerP (n : Nat) : (towerP n).X.dim = 2 ^ n := (Lvl.dim_tower _ n).trans (Nat.mul_one _)
theorem dim_towerQ (n : Nat) : (towerQ n).X.dim = 2 ^ n := (Lvl.dim_tower _ n).trans (Nat.mul_one _)

theorem card_towerP (n : Nat) : card (towerP n).L = P ^ 2 ^ n := by
  rw [(towerP n).X.card_eq, card_Zp, dim_towerP]
theorem card_towerQ (n : Nat) : card (towerQ n).L = q ^ 2 ^ n := by
  rw [(towerQ n).X.card_eq, card_Zp, dim_towerQ]

instance {K : Type} [FinT K] (a : K) : FinT (Cube K a) where
  elems := (univ (K × K × K)).map fun x => ⟨x.1, x.2.1, x.2.2⟩
  nodup := nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e =>
    Prod.ext (congrArg Cube.x e) (Prod.ext (congrArg Cube.y e) (congrArg Cube.z e))
  complete := fun u => List.mem_map.2 ⟨(u.x, u.y, u.z), mem_univ _, rfl⟩

theorem lsum_range_three_mul {R : Type} [CommRing R] (d : Nat) (g : Nat → R) :
    lsum (List.range (3 * d)) g = lsum (List.range d) fun j => g (3 * j) + g (3 * j + 1) + g (3 * j + 1 + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 3 * (d + 1) = 3 * d + 1 + 1 + 1 by omega, lsum_range_succ, lsum_range_succ, lsum_range_succ, ih, lsum_range_succ]
    grind

theorem cube_hom {L : Type} [Field L] (g : L) (hg : ∀ x : L, x * x * x ≠ g) :
    @IsHom L (Cube L g) _ (Cube.field hg).toCommRing (Cube.emb g) :=
  @IsHom.mk L (Cube L g) _ (Cube.field hg).toCommRing _ Cube.emb_add Cube.emb_mul Cube.emb_one

theorem cube_sum {K L : Type} [Field K] [Field L] (X : Ext K L) (c : Nat → K) :
    lsum (List.range (3 * X.dim)) (fun k => Cube.emb X.Z (X.emb (c k)) * Cube.root X.Z ^ k)
      = (⟨X.ofCoords fun j => c (3 * j), X.ofCoords fun j => c (3 * j + 1), X.ofCoords fun j => c (3 * j + 1 + 1)⟩ : Cube L X.Z) := by
  rw [lsum_range_three_mul]
  unfold Ext.ofCoords
  generalize List.range X.dim = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [lsum_cons, ih, Semiring.pow_succ _ (3 * j + 1), Semiring.pow_succ _ (3 * j), Cube.root_pow]
    refine Cube.ext' ?_ ?_ ?_ <;>
      simp only [Cube.add_def, Cube.mul_def, Cube.add, Cube.mul, Cube.emb, Cube.root, lsum_cons] <;> grind

/-- One cubic step on an extension whose generator is no cube: the degree triples, and the new generator is a cube root of the old one. -/
def Ext.cube {K L : Type} [Field K] [Field L] (X : Ext K L) (hg : ∀ x : L, x * x * x ≠ X.Z) :
    @Ext K (Cube L X.Z) _ (Cube.field hg) :=
  letI := Cube.field hg
  { dim := 3 * X.dim
    emb := fun c => Cube.emb X.Z (X.emb c)
    hom := X.hom.comp (cube_hom X.Z hg)
    Z := Cube.root X.Z
    coord := fun e k => X.coord (if k % 3 = 0 then e.x else if k % 3 = 1 then e.y else e.z) (k / 3)
    span := fun e => by
      refine (cube_sum X _).trans (Cube.ext' ?_ ?_ ?_)
      · show X.ofCoords _ = e.x
        rw [X.ofCoords_congr (c' := X.coord e.x) fun k _ => by
          rw [if_pos (by omega)]; congr 1; omega, X.ofCoords_coord]
      · show X.ofCoords _ = e.y
        rw [X.ofCoords_congr (c' := X.coord e.y) fun k _ => by
          rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega, X.ofCoords_coord]
      · show X.ofCoords _ = e.z
        rw [X.ofCoords_congr (c' := X.coord e.z) fun k _ => by
          rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega, X.ofCoords_coord]
    indep := fun c h k hk => by
      have h' := (cube_sum X c).symm.trans h
      have h1 := X.indep _ (congrArg Cube.x h') (k / 3) (by omega)
      have h2 := X.indep _ (congrArg Cube.y h') (k / 3) (by omega)
      have h3 := X.indep _ (congrArg Cube.z h') (k / 3) (by omega)
      by_cases e : k % 3 = 0
      · rwa [show 3 * (k / 3) = k by omega] at h1
      · by_cases e' : k % 3 = 1
        · rwa [show 3 * (k / 3) + 1 = k by omega] at h2
        · rwa [show 3 * (k / 3) + 1 + 1 = k by omega] at h3 }

def Lvl.cube {K : Type} [Field K] {a : K} (T : Lvl K a) (h : ∀ x : T.L, x * x * x ≠ T.X.Z) : Lvl K a where
  L := Cube T.L T.X.Z
  fld := Cube.field h
  fin := inferInstance
  X := T.X.cube h
  hZ := Cube.root_not_square T.hZ
  i := Cube.emb T.X.Z T.i
  hi := by
    show Cube.emb T.X.Z T.i * Cube.emb T.X.Z T.i = -1
    rw [← Cube.emb_mul, T.hi]
    exact Cube.ext' rfl (by show (0 : T.L) = -0; grind) (by show (0 : T.L) = -0; grind)
  Zpow := by
    show Cube.root T.X.Z ^ (3 * T.X.dim) = Cube.emb T.X.Z (T.X.emb a)
    rw [← T.Zpow, Cube.root_pow]

theorem Zp.not_cube {p : Nat} [FermatPrime p] (a : Nat) (h : ∀ x, x * x * x % p ≠ a % p) (x : Zp p) :
    x * x * x ≠ (OfNat.ofNat a : Zp p) := fun e => h x.val (by rw [← Nat.mod_mul_mod, ← Zp.val_mul, ← Zp.val_mul, e, Zp.val_lit])

/-- The tower of degree 3 2^n over (F_P, 17). -/
def towerP3 (n : Nat) : Lvl FP 17 := ((towerP 0).cube (Zp.not_cube 17 not_cube_17_P)).tower n
theorem dim_towerP3 (n : Nat) : (towerP3 n).X.dim = 2 ^ n * 3 := Lvl.dim_tower _ n
theorem card_towerP3 (n : Nat) : card (towerP3 n).L = P ^ (2 ^ n * 3) := by
  rw [(towerP3 n).X.card_eq, card_Zp, dim_towerP3]

/-- The fields of the check, F_P[Z]/(Z^12 - 17) and F_q[Z]/(Z^32 - 5); degrees 16, 32 for resharing; degrees 4, 8 are not used. -/
abbrev EP := (towerP3 2).L
abbrev EQ := (towerQ 5).L
abbrev EP' := (towerP 4).L
abbrev EQ' := (towerQ 5).L
abbrev KP := (towerP 2).L
abbrev KQ := (towerQ 3).L
def XP : Ext FP EP := (towerP3 2).X
def XQ : Ext Fq EQ := (towerQ 5).X
def XP' : Ext FP EP' := (towerP 4).X
def XQ' : Ext Fq EQ' := (towerQ 5).X
def YP : Ext FP KP := (towerP 2).X
def YQ : Ext Fq KQ := (towerQ 3).X

theorem spec_fields :
    (XP.dim = 12 ∧ XP.Z ^ 12 = XP.emb 17 ∧ card EP = P ^ 12) ∧
    (XQ.dim = 32 ∧ XQ.Z ^ 32 = XQ.emb 5 ∧ card EQ = q ^ 32) ∧
    (XP'.dim = 16 ∧ XP'.Z ^ 16 = XP'.emb 17 ∧ card EP' = P ^ 16) ∧
    (XQ'.dim = 32 ∧ XQ'.Z ^ 32 = XQ'.emb 5 ∧ card EQ' = q ^ 32) ∧
    (YP.dim = 4 ∧ YP.Z ^ 4 = YP.emb 17 ∧ card KP = P ^ 4) ∧
    (YQ.dim = 8 ∧ YQ.Z ^ 8 = YQ.emb 5 ∧ card KQ = q ^ 8) :=
  ⟨⟨dim_towerP3 2, (towerP3 2).Zpow, card_towerP3 2⟩, ⟨dim_towerQ 5, (towerQ 5).Zpow, card_towerQ 5⟩,
   ⟨dim_towerP 4, (towerP 4).Zpow, card_towerP 4⟩, ⟨dim_towerQ 5, (towerQ 5).Zpow, card_towerQ 5⟩,
   ⟨dim_towerP 2, (towerP 2).Zpow, card_towerP 2⟩, ⟨dim_towerQ 3, (towerQ 3).Zpow, card_towerQ 3⟩⟩

/-- The residue of a natural number. -/
def nat {p : Nat} [FermatPrime p] (n : Nat) : Zp p := Zp.ofNat p n

theorem nat_inj {p : Nat} [FermatPrime p] {a b : Nat} (ha : a < p) (hb : b < p) (h : (nat a : Zp p) = nat b) :
    a = b := by
  have := congrArg Zp.val h
  rwa [nat, nat, Zp.val_ofNat, Zp.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem nat_zero {p : Nat} [FermatPrime p] : (nat 0 : Zp p) = 0 := rfl

theorem nat_ne_zero {p : Nat} [FermatPrime p] {a : Nat} (h0 : 0 < a) (ha : a < p) : (nat a : Zp p) ≠ 0 :=
  fun e => by have := nat_inj ha (by omega) (e.trans nat_zero.symm); omega

theorem distinct_nat {p : Nat} [FermatPrime p] {S : List Nat} (hS : S.Nodup) (h : ∀ i ∈ S, i < p) :
    Distinct (nat : Nat → Zp p) S :=
  Distinct.of_inj hS fun i hi j hj => nat_inj (h i hi) (h j hj)

/-- ζ of the first fold, M1 = 972: its powers below 1944 are distinct. -/
def zetaL : FP := nat eps
/-- The root of order 648 for slots. -/
def omL : FP := nat omN

theorem pow_inj_of_order {x k : Nat} (h : HasOrder P x k) {a b : Nat} (ha : a < k) (hb : b < k)
    (e : (nat x : FP) ^ a = (nat x : FP) ^ b) : a = b := by
  have := congrArg Zp.val e
  rw [Zp.val_pow, Zp.val_pow, nat, Zp.val_ofNat, ← Nat.pow_mod, ← Nat.pow_mod] at this
  exact h.inj ha hb this
theorem pow_one_of_order {x k : Nat} (h : HasOrder P x k) : (nat x : FP) ^ k = 1 :=
  Zp.ext (by rw [Zp.val_pow, nat, Zp.val_ofNat, ← Nat.pow_mod, h.2.1, Zp.val_one])
theorem zetaL_pow_inj (a b : Nat) (ha : a < 1944) (hb : b < 1944) (h : zetaL ^ a = zetaL ^ b) : a = b :=
  pow_inj_of_order eps_order ha hb h
theorem omL_pow_inj (a b : Nat) (ha : a < 648) (hb : b < 648) (h : omL ^ a = omL ^ b) : a = b :=
  pow_inj_of_order om_order ha hb h
theorem zetaL_pow : zetaL ^ 1944 = 1 := pow_one_of_order eps_order
theorem omL_pow : omL ^ 648 = 1 := pow_one_of_order om_order

instance : FermatPrime 7 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 7 → r ≠ 0 → r ^ 6 % 7 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩
instance : FermatPrime 11 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 11 → r ≠ 0 → r ^ 10 % 11 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩
instance : FermatPrime 13 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 13 → r ≠ 0 → r ^ 12 % 13 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩

end MM
