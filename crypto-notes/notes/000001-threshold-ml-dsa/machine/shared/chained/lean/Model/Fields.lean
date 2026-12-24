import Model.Base
import Model.Quad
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

/-- 𝔼, 𝔼_q are the fields of the check, 𝔽_P[Z]/(Z^8 − 17) and 𝔽_q[Z]/(Z^16 − 5); 𝔼', 𝔼'_q and 𝕂, 𝕂_q are the same with
twice the degree (16, 32), for resharing, and with half the degree (4, 8), for one-time MACs. -/
abbrev EP := (towerP 3).L
abbrev EQ := (towerQ 4).L
abbrev EP' := (towerP 4).L
abbrev EQ' := (towerQ 5).L
abbrev KP := (towerP 2).L
abbrev KQ := (towerQ 3).L
def XP : Ext FP EP := (towerP 3).X
def XQ : Ext Fq EQ := (towerQ 4).X
def XP' : Ext FP EP' := (towerP 4).X
def XQ' : Ext Fq EQ' := (towerQ 5).X
def YP : Ext FP KP := (towerP 2).X
def YQ : Ext Fq KQ := (towerQ 3).X

theorem spec_fields :
    (XP.dim = 8 ∧ XP.Z ^ 8 = XP.emb 17 ∧ card EP = P ^ 8) ∧
    (XQ.dim = 16 ∧ XQ.Z ^ 16 = XQ.emb 5 ∧ card EQ = q ^ 16) ∧
    (XP'.dim = 16 ∧ XP'.Z ^ 16 = XP'.emb 17 ∧ card EP' = P ^ 16) ∧
    (XQ'.dim = 32 ∧ XQ'.Z ^ 32 = XQ'.emb 5 ∧ card EQ' = q ^ 32) ∧
    (YP.dim = 4 ∧ YP.Z ^ 4 = YP.emb 17 ∧ card KP = P ^ 4) ∧
    (YQ.dim = 8 ∧ YQ.Z ^ 8 = YQ.emb 5 ∧ card KQ = q ^ 8) :=
  ⟨⟨dim_towerP 3, (towerP 3).Zpow, card_towerP 3⟩, ⟨dim_towerQ 4, (towerQ 4).Zpow, card_towerQ 4⟩,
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
