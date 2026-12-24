import Frm.UovOil
namespace Frm.Oil
open Skel Lean.Grind Arith
variable {K Key Pk Sa Vn U V J I I' ι : Type} [CommRing K]

def sum (I : Type) [FinT I] (f : I → K) : K := Arith.lsum (univ I) f
/-- xᵀ M y. -/
def bil [FinT I] [FinT I'] (M : I → I' → K) (x : I → K) (y : I' → K) : K := sum I fun a => sum I' fun b => x a * M a b * y b
/-- The upper triangular matrix with the quadratic form of M. -/
def upper {o : Nat} (M : Fin o → Fin o → K) (a b : Fin o) : K := if a < b then M a b + M b a else if a = b then M a a else 0

abbrev Mat (K : Type) (a b : Nat) := Fin a → Fin b → K
/-- O, P⁽¹⁾, P⁽²⁾. -/
abbrev UKey (K : Type) (v o m : Nat) := Mat K v o × (Fin m → Mat K v v) × (Fin m → Mat K v o)
/-- P⁽¹⁾, P⁽²⁾, P⁽³⁾. -/
abbrev UPk (K : Type) (v o m : Nat) := (Fin m → Mat K v v) × (Fin m → Mat K v o) × (Fin m → Mat K o o)
/-- **Oil and vinegar** with v vinegar variables, o oil variables and m equations. UOV is the case o = m. The oil space is spanned
by the columns of (O; I), and P⁽³⁾ = Upper(−Oᵀ P⁽¹⁾ O − Oᵀ P⁽²⁾). -/
noncomputable def uov {v o m : Nat} (gen : Dist (UKey K v o m)) (salt : Dist Sa) :
    Oil K (UKey K v o m) (UPk K v o m) Sa (Fin v → K) (Fin o → K) ((Fin v → K) × (Fin o → K)) (Fin m) where
  gen := gen
  pub k := (k.2.1, k.2.2, fun j => upper fun a b => -bil (k.2.1 j) (k.1 · a) (k.1 · b) - sum (Fin v) fun i => k.1 i a * k.2.2 j i b)
  salt := salt
  P p s j := bil (p.1 j) s.1 s.1 + bil (p.2.1 j) s.1 s.2 + bil (p.2.2 j) s.2 s.2
  vin x := (x, fun _ => 0)
  oil k y := (fun i => sum (Fin o) fun a => k.1 i a * y a, y)

/-- **The whipped map of MAYO** on κ copies: P*(s) = Σ_a E_aa P(s_a) + Σ_{a<b} E_ab P'(s_a, s_b), for matrices E_ab. -/
noncomputable def whip [Mod K V] [FinT J] (S : Oil K Key Pk Sa Vn U V J) (κ : Nat) (E : Fin κ → Fin κ → J → J → K) :
    Oil K Key Pk Sa (Fin κ → Vn) (Fin κ → U) (Fin κ → V) J where
  gen := S.gen
  pub := S.pub
  salt := S.salt
  P p s j := sum (Fin κ) fun a => sum (Fin κ) fun b => sum J fun l =>
    E a b j l * if a = b then S.P p (s a) l else if a < b then polar (S.P p) (s a) (s b) l else 0
  vin x a := S.vin (x a)
  oil k y a := S.oil k (y a)

theorem lsum_lc (l : List ι) {f g h : ι → K} (r : K) (e : ∀ i, h i = f i + r * g i) :
    Arith.lsum l h = Arith.lsum l f + r * Arith.lsum l g := by
  induction l with
  | nil => simp only [Arith.lsum_nil]; grind
  | cons i l ih => simp only [Arith.lsum_cons, ih, e]; grind
theorem lsum_swap {κ : Type} (l : List ι) (l' : List κ) (f : ι → κ → K) :
    Arith.lsum l (fun a => Arith.lsum l' (f a)) = Arith.lsum l' fun b => Arith.lsum l (f · b) := by
  induction l with
  | nil => exact (Arith.lsum_zero _).symm
  | cons i l ih => simp only [Arith.lsum_cons, ih, Arith.lsum_add]
section bil
variable [FinT I] [FinT I'] (M : I → I' → K)
theorem bil_l {x x' z : I → K} (r : K) (e : ∀ i, z i = x i + r * x' i) (y) : bil M z y = bil M x y + r * bil M x' y :=
  lsum_lc _ r fun a => lsum_lc _ r fun b => by rw [e]; grind
theorem bil_r (x) {y y' z : I' → K} (r : K) (e : ∀ i, z i = y i + r * y' i) : bil M x z = bil M x y + r * bil M x y' :=
  lsum_lc _ r fun a => lsum_lc _ r fun b => by rw [e]; grind
theorem bil_zero_l (y) : bil M (fun _ => 0) y = 0 := lsum_eq_zero fun a _ => lsum_eq_zero fun b _ => by grind
theorem bil_zero_r (x) : bil M x (fun _ => 0) = 0 := lsum_eq_zero fun a _ => lsum_eq_zero fun b _ => by grind
theorem bil_sum_l (l : List ι) (c : I → ι → K) (y : ι → K) (z) :
    bil M (fun i => Arith.lsum l fun a => c i a * y a) z = Arith.lsum l fun a => y a * bil M (c · a) z := by
  induction l with
  | nil => exact bil_zero_l M z
  | cons a l ih =>
    rw [Arith.lsum_cons, ← ih, bil_l M (x := fun i => Arith.lsum l fun a => c i a * y a) (x' := (c · a)) (y a) fun i => by
      rw [Arith.lsum_cons]; grind]
    grind
theorem bil_sum_r (l : List ι) (c : I' → ι → K) (y : ι → K) (z) :
    bil M z (fun i => Arith.lsum l fun a => c i a * y a) = Arith.lsum l fun a => y a * bil M z (c · a) := by
  induction l with
  | nil => exact bil_zero_r M z
  | cons a l ih =>
    rw [Arith.lsum_cons, ← ih, bil_r M z (y := fun i => Arith.lsum l fun a => c i a * y a) (y' := (c · a)) (y a) fun i => by
      rw [Arith.lsum_cons]; grind]
    grind
end bil
theorem lsum_mul (l : List ι) (r : K) (f : ι → K) : r * Arith.lsum l f = Arith.lsum l fun i => r * f i := by
  induction l with
  | nil => simp only [Arith.lsum_nil]; grind
  | cons i l ih => simp only [Arith.lsum_cons, ← ih]; grind
theorem bil_upper {o : Nat} (M : Mat K o o) (y : Fin o → K) : bil (upper M) y y = bil M y y := by
  have s := lsum_swap (univ (Fin o)) (univ (Fin o)) fun a b => if a < b then y a * M b a * y b else 0
  have a : bil (upper M) y y = Arith.lsum (univ (Fin o)) (fun a => Arith.lsum (univ (Fin o)) fun b => if b < a then 0 else y a * M a b * y b) +
      1 * Arith.lsum (univ (Fin o)) fun a => Arith.lsum (univ (Fin o)) fun b => if a < b then y a * M b a * y b else 0 :=
    lsum_lc _ 1 fun a => lsum_lc _ 1 fun b => by unfold upper; grind
  rw [a, s]
  exact (lsum_lc _ 1 fun a => lsum_lc _ 1 fun b => by grind).symm

section quad
variable [Mod K V]
def Quad (f : V → K) : Prop := ∀ a b c (r : K),
  f (a + (b + Mod.smul r c)) - f a - f (b + Mod.smul r c) = f (a + b) - f a - f b + r * (f (a + c) - f a - f c)
theorem Quad.of_bil {B : V → V → K} (l : ∀ a b c (r : K), B (a + Mod.smul r b) c = B a c + r * B b c)
    (r : ∀ a b c (r : K), B c (a + Mod.smul r b) = B c a + r * B c b) : Quad fun x => B x x := fun a b c s => by
  have e : ∀ d, B (a + d) (a + d) = B a a + B a d + B d a + B d d := fun d => by
    have l1 := l a d (a + d) 1; have r1 := r a d a 1; have r2 := r a d d 1
    rw [Mod.one_smul] at l1 r1 r2; grind
  have := l b c a s; have := r b c a s
  simp only [e]; grind
theorem Quad.lsum {l : List ι} {f : ι → V → K} (h : ∀ i, Quad (f i)) : Quad fun x => Arith.lsum l (f · x) := by
  induction l with
  | nil => intro a b c r; simp only [Arith.lsum_nil]; grind
  | cons i l ih => intro a b c r; have := h i a b c r; have := ih a b c r; simp only [Arith.lsum_cons]; grind
theorem Quad.mul {f : V → K} (h : Quad f) (e : K) : Quad fun x => e * f x := fun a b c r => by have := h a b c r; grind
theorem polar_comm (P : V → J → K) (a b j) : polar P a b j = polar P b a j := by
  unfold polar; rw [Mod.add_comm (K := K)]; grind
end quad

/-- **The public map of oil and vinegar is quadratic and vanishes on the oil space**, for every key. -/
theorem uov_ok {v o m : Nat} (gen : Dist (UKey K v o m)) (salt : Dist Sa) : (uov gen salt).Ok where
  quad p a b c r j := Quad.of_bil (B := fun s t : (Fin v → K) × (Fin o → K) => bil (p.1 j) s.1 t.1 + bil (p.2.1 j) s.1 t.2 + bil (p.2.2 j) s.2 t.2)
    (fun a b c r => by
      rw [bil_l _ (z := (a + Mod.smul r b).1) (x := a.1) (x' := b.1) r fun _ => rfl,
        bil_l (p.2.1 j) (z := (a + Mod.smul r b).1) (x := a.1) (x' := b.1) r fun _ => rfl,
        bil_l (p.2.2 j) (z := (a + Mod.smul r b).2) (x := a.2) (x' := b.2) r fun _ => rfl]; grind)
    (fun a b c r => by
      rw [bil_r _ _ (z := (a + Mod.smul r b).1) (y := a.1) (y' := b.1) r fun _ => rfl,
        bil_r (p.2.1 j) _ (z := (a + Mod.smul r b).2) (y := a.2) (y' := b.2) r fun _ => rfl,
        bil_r (p.2.2 j) _ (z := (a + Mod.smul r b).2) (y := a.2) (y' := b.2) r fun _ => rfl]; grind) a b c r
  lin k x y r := Prod.ext (funext fun i => lsum_lc _ r fun a => show k.1 i a * (x a + r * y a) = _ by grind) rfl
  vanish k y j := by
    have e1 : bil (k.2.1 j) (fun i => sum (Fin o) fun a => k.1 i a * y a) (fun i => sum (Fin o) fun a => k.1 i a * y a) =
        bil (fun a b => bil (k.2.1 j) (k.1 · a) (k.1 · b)) y y :=
      (bil_sum_l ..).trans (lsum_congr fun a _ => by
        rw [show (fun i => sum (Fin o) fun a => k.1 i a * y a) = fun i => Arith.lsum _ fun a => k.1 i a * y a from rfl, bil_sum_r,
          lsum_mul]
        exact lsum_congr fun b _ => by grind)
    have e2 : bil (k.2.2 j) (fun i => sum (Fin o) fun a => k.1 i a * y a) y =
        bil (fun a b => sum (Fin v) fun i => k.1 i a * k.2.2 j i b) y y :=
      (bil_sum_l ..).trans (lsum_congr fun a _ => by
        unfold bil sum
        rw [lsum_swap, lsum_mul]
        refine lsum_congr fun b _ => ?_
        rw [show ∀ s, y a * s * y b = y a * y b * s by grind, lsum_mul, lsum_mul]
        exact lsum_congr fun i _ => by grind)
    have e3 : bil (fun a b => -bil (k.2.1 j) (k.1 · a) (k.1 · b) - sum (Fin v) fun i => k.1 i a * k.2.2 j i b) y y + 1 *
        (bil (fun a b => bil (k.2.1 j) (k.1 · a) (k.1 · b)) y y + 1 * bil (fun a b => sum (Fin v) fun i => k.1 i a * k.2.2 j i b) y y) = 0 := by
      refine Eq.trans (congrArg (_ + 1 * ·) (lsum_lc _ 1 fun a => lsum_lc _ 1 fun b => rfl).symm) ?_
      exact (lsum_lc _ 1 fun a => lsum_lc _ 1 fun b => rfl).symm.trans (lsum_eq_zero fun a _ => lsum_eq_zero fun b _ => by grind)
    simp only [uov]
    rw [e1, e2, bil_upper]; grind

/-- **Whipping keeps both properties**, for all matrices E_ab. -/
theorem whip_ok [Mod K U] [Mod K V] [FinT J] {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) (κ E) : (S.whip κ E).Ok where
  quad p a b c r j := (Quad.lsum (f := fun a (s : Fin κ → V) => sum (Fin κ) fun b => sum J fun l =>
      E a b j l * if a = b then S.P p (s a) l else if a < b then polar (S.P p) (s a) (s b) l else 0)
    fun x => Quad.lsum fun y => Quad.lsum fun l => Quad.mul (e := E x y j l) (by
      by_cases e : x = y
      · simp only [if_pos e]; exact fun a b c r => h.quad p (a x) (b x) (c x) r l
      by_cases e' : x < y
      · simp only [if_neg e, if_pos e']
        exact Quad.of_bil (B := fun s t : Fin κ → V => polar (S.P p) (s x) (t y) l)
          (fun a b c r => by
            rw [polar_comm, polar_comm _ (a x), polar_comm _ (b x)]; exact h.quad p (c y) (a x) (b x) r l)
          fun a b c r => h.quad p (c x) (a y) (b y) r l
      · simp only [if_neg e, if_neg e']; exact fun _ _ _ _ => by grind)) a b c r
  lin k x y r := funext fun a => h.lin k (x a) (y a) r
  vanish k y j := lsum_eq_zero fun a _ => lsum_eq_zero fun b _ => lsum_eq_zero fun l _ => by
    have := h.vanish k (y a) l; have := h.vanish k (y b) l; have := h.vanish k (y a + y b) l
    rw [lin_add (h.lin k)] at this
    simp only [whip, polar]; grind
end Frm.Oil
