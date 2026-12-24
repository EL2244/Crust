import TagTreeLabels
/-! Key encoding: identity and norm, over any commutative ring R (Z_Q). -/
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace KeyEquation
open Matrix TagTreeLabels Finset
variable {R : Type} [CommRing R] {K n m a b c : Type}
theorem up_mul [Fintype b] (X : Matrix a b ℤ) (Y : Matrix b c ℤ) :
    (up (X*Y) : Matrix a c R) = up X * up Y := by ext; simp [up, mul_apply]
theorem col_mono [Fintype a] {X : Matrix a b ℤ} {x y} (h : Col X x) (g : x ≤ y) : Col X y :=
  fun j => (h j).trans g
theorem col_mul [Fintype a] [Fintype b] {X : Matrix a b ℤ} {Y : Matrix b c ℤ} {x y}
    (hx : Col X x) (hy : Col Y y) (h0 : 0 ≤ x) : Col (X*Y) (x*y) := fun j =>
  calc ∑ i, |(X*Y) i j| ≤ ∑ i, ∑ k, |X i k| * |Y k j| := sum_le_sum fun i _ => by
        rw [mul_apply]; exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ k, (∑ i, |X i k|) * |Y k j| := by rw [sum_comm]; simp [sum_mul]
    _ ≤ ∑ k, x * |Y k j| := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hx k) (abs_nonneg _)
    _ ≤ x * y := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hy j) h0
/-- H opens M: it is integral, of column l1 norm at most B, and M = Z H -/
def Rel [Fintype a] (Z : Matrix K a R) (M : Matrix K b R) (B : ℤ) (H : Matrix a b ℤ) : Prop :=
  Col H B ∧ M = Z * up H
section
variable [Fintype a] {Z : Matrix K a R}
theorem Rel.mono {M : Matrix K b R} {x y H} (h : Rel Z M x H) (g : x ≤ y) : Rel Z M y H :=
  ⟨col_mono h.1 g, h.2⟩
theorem Rel.congr {M M' : Matrix K b R} {x H} (h : Rel Z M x H) (e : M' = M) : Rel Z M' x H :=
  e ▸ h
/-- if M = Z H and z encodes Z with noise bz, then z H encodes M with noise bz * B -/
theorem Rel.enc [Fintype K] {M : Matrix K b R} {B : ℤ} {H} {s : K → R} {z : a → R} {bz : ℤ}
    (h : Rel Z M B H) (hz : Enc s Z z bz) (h0 : 0 ≤ bz) : Enc s M (z ᵥ* up H) (bz * B) := by
  obtain ⟨h1, rfl⟩ := h
  exact hz.mul h0 h1
theorem Rel.zero : Rel Z (0 : Matrix K b R) 0 0 := ⟨fun _ => by simp, by ext; simp [up, mul_apply]⟩
theorem Rel.add {M N : Matrix K b R} {x y H J} (h : Rel Z M x H) (g : Rel Z N y J) :
    Rel Z (M+N) (x+y) (H+J) := by
  obtain ⟨h1, rfl⟩ := h; obtain ⟨g1, rfl⟩ := g
  refine ⟨fun j => le_trans ?_ (add_le_add (h1 j) (g1 j)), ?_⟩
  · rw [← sum_add_distrib]; exact sum_le_sum fun i _ => abs_add_le _ _
  · rw [← Matrix.mul_add]; congr 1; ext; simp [up]
theorem Rel.neg {M : Matrix K b R} {x H} (h : Rel Z M x H) : Rel Z (-M) x (-H) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨fun j => by simpa using h1 j, by rw [← Matrix.mul_neg]; congr 1; ext; simp [up]⟩
theorem Rel.mul [Fintype b] {M : Matrix K b R} {Y : Matrix b c ℤ} {x y H} (h : Rel Z M x H)
    (hy : Col Y y) (h0 : 0 ≤ x) : Rel Z (M * up Y) (x*y) (H*Y) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨col_mul h1 hy h0, by rw [up_mul, Matrix.mul_assoc]⟩
end
variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
/-- public key; v = m × n, t = Bool × v; E picks n columns, Et pads back; gi = G^-1 -/
structure PK (R K n m : Type) [CommRing R] [Fintype n] [Fintype m] [DecidableEq n] where
  G : Matrix K n R
  W : Bool × m × n → Matrix K m R
  Rm : Bool × m × n → Matrix m n ℤ
  V : Bool → Matrix (m × n) (m × n) ℤ
  hV : ∀ β c x μ, ∑ p, G x p * (V β (μ,p) c : R) = W (β,c) x μ
  κ : ℤ
  ρ : ℤ
  hR : ∀ j μ p, |Rm j μ p| ≤ ρ
  hρ : 1 ≤ ρ
  hκ : (Fintype.card (Bool × m × n) : ℤ) * ρ ≤ κ
  h2 : 2 ≤ κ
  hVc : ∀ β, Col (V β) κ
  E : Matrix (m × n) n ℤ
  Et : Matrix n (m × n) ℤ
  hE : Et * E = 1
  cE : Col E 1
  cEt : Col Et 1
  gi : Matrix K (m × n) R → Matrix n (m × n) ℤ
  hgi : ∀ C, G * up (gi C) = C
  cgi : ∀ C, Col (gi C) κ
namespace PK
variable (k : PK R K n m)
/-- Z_ij = W_i R_j - [i=j] G, all blocks side by side -/
def Z : Matrix K ((Bool × m × n) × (Bool × m × n) × n) R := fun x u =>
  (∑ μ, k.W u.1 x μ * k.Rm u.2.1 μ u.2.2) - if u.1 = u.2.1 then k.G x u.2.2 else 0
def h (X : Bool → Matrix n (m × n) ℤ) (μ : m) : ℤ :=
  ∑ j : Bool × m × n, ∑ p, k.Rm j μ p * X j.1 p j.2
def L (X : Bool → Matrix n (m × n) ℤ) : Matrix n (m × n) ℤ := fun p c =>
  if p = c.2 then k.h X c.1 else 0
theorem colL {X : Bool → Matrix n (m × n) ℤ} {x} (hx : ∀ β, Col (X β) x) (h0 : 0 ≤ x) :
    Col (k.L X) (k.κ * x) := fun c => by
  have : ∑ p, |k.L X p c| = |k.h X c.1| := by simp [L, apply_ite abs]
  rw [this]
  calc |k.h X c.1| ≤ ∑ j : Bool × m × n, k.ρ * x := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
        calc _ ≤ ∑ p, k.ρ * |X j.1 p j.2| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (k.hR _ _ _) (abs_nonneg _))
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hx _ _) (by linarith [k.hρ]))
    _ ≤ _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right k.hκ h0
/-- the opening of one step: column c holds the columns of X in block (β, c) -/
def Hstep (X : Bool → Matrix n (m × n) ℤ) (β : Bool) :
    Matrix ((Bool × m × n) × (Bool × m × n) × n) (m × n) ℤ :=
  Matrix.of fun u c => if u.1 = (β,c) then X u.2.1.1 u.2.2 u.2.1.2 else 0
theorem step {X : Bool → Matrix n (m × n) ℤ} {x} (hx : ∀ β, Col (X β) x) (h0 : 0 ≤ x) (β : Bool) :
    Rel k.Z (k.G * up (k.L X * k.V β) - k.G * up (X β)) (k.κ * x) (Hstep X β) := by
  unfold Hstep
  refine ⟨fun c => ?_, ?_⟩
  · rw [Fintype.sum_prod_type, sum_eq_single (β,c) (fun i _ hi => by simp [hi]) (by simp),
      Fintype.sum_prod_type]
    simp only [of_apply, ite_true]
    calc _ ≤ ∑ j : Bool × m × n, x := sum_le_sum fun j _ => hx _ _
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have := k.hκ; have := k.hρ
        have : (0:ℤ) ≤ Fintype.card (Bool × m × n) := by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith) h0
  · ext x c
    have e1 : (k.G * up (R := R) (k.L X * k.V β)) x c = ∑ μ, (k.h X μ : R) * k.W (β,c) x μ := by
      simp only [mul_apply, up, map_apply, Fintype.sum_prod_type, L, ite_mul, zero_mul, sum_ite_eq,
        mem_univ, ite_true, ← k.hV, mul_sum, Int.cast_sum, Int.cast_mul]
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [Matrix.sub_apply, e1, mul_apply (M := k.Z), Fintype.sum_prod_type,
      sum_eq_single (β,c) (fun i _ hi => by simp [up, hi]) (by simp), Fintype.sum_prod_type]
    simp only [Z, up, map_apply, of_apply, ite_true, sub_mul, sum_sub_distrib, ite_mul, zero_mul, h,
      Int.cast_sum, Int.cast_mul, sum_mul, mul_apply]
    congr 1
    · rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]; exact sum_congr rfl fun _ _ => by simp

def P : List Bool → Matrix (m × n) (m × n) ℤ | [] => 1 | β :: a => k.V β * P a
def node : ℕ → (List Bool → Matrix n (m × n) ℤ) → Matrix n (m × n) ℤ
  | 0, f => f [] | d+1, f => k.L fun β => node d fun a => f (β :: a)
theorem k0 : 0 ≤ k.κ := by linarith [k.h2]
theorem k1 : 1 ≤ k.κ := by linarith [k.h2]
theorem colP : ∀ a : List Bool, Col (k.P a) (k.κ ^ a.length)
  | [] => fun j => by simp [P, one_apply, apply_ite abs]
  | β :: a => by rw [List.length_cons, pow_succ']; exact col_mul (k.hVc β) (colP a) k.k0
theorem colN {x} (h0 : 0 ≤ x) : ∀ d f, (∀ a : List Bool, a.length = d → Col (f a) x) →
    Col (k.node d f) (k.κ^d * x)
  | 0, f, h => by simpa [node] using h [] rfl
  | d+1, f, h => by
      rw [pow_succ', mul_assoc]
      exact k.colL (fun β => colN h0 d _ fun a ha => h _ (by simp [ha])) (mul_nonneg (pow_nonneg k.k0 _) h0)
/-- the opening of the path a in the tree with leaves f -/
def Hpath : List Bool → (List Bool → Matrix n (m × n) ℤ) →
    Matrix ((Bool × m × n) × (Bool × m × n) × n) (m × n) ℤ
  | [], _ => 0
  | β :: a, f => Hstep (fun β => k.node a.length fun u => f (β :: u)) β * k.P a +
      Hpath a fun u => f (β :: u)
/-- path lemma: G X_root P_a = G X_a + Z H -/
theorem path {x} (h0 : 0 ≤ x) : ∀ (a : List Bool) f, (∀ u : List Bool, u.length = a.length → Col (f u) x) →
    Rel k.Z (k.G * up (R := R) (k.node a.length f) * up (R := R) (k.P a) - k.G * up (R := R) (f a)) (a.length * k.κ^(2*a.length) * x)
      (k.Hpath a f)
  | [], f, _ => by
      have : (up (1 : Matrix (m × n) (m × n) ℤ) : Matrix _ _ R) = 1 := by ext; simp [up, one_apply]
      simpa [node, P, this, Hpath] using Rel.zero
  | β :: a, f, h => by
      have p0 := pow_nonneg k.k0
      have s := (k.step (fun β => k.colN h0 a.length (fun u => f (β :: u)) fun u hu => h _ (by simp [hu]))
        (mul_nonneg (p0 _) h0) β).mul (k.colP a) (mul_nonneg k.k0 (mul_nonneg (p0 _) h0))
      have := s.add (path h0 a (fun u => f (β :: u)) fun u hu => h _ (by simp [hu]))
      refine Rel.mono (this.congr (by simp [node, P, up_mul, Matrix.sub_mul, Matrix.mul_assoc])) ?_
      have e1 : k.κ^(2*a.length) ≤ k.κ^(2*(a.length+1)) := pow_le_pow_right₀ k.k1 (by omega)
      have e2 : k.κ^(2*a.length+1) ≤ k.κ^(2*(a.length+1)) := pow_le_pow_right₀ k.k1 (by omega)
      have e3 : k.κ * (k.κ^a.length * x) * k.κ^a.length = k.κ^(2*a.length+1) * x := by ring
      rw [e3, List.length_cons]; push_cast
      have := mul_le_mul_of_nonneg_right e2 h0
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 h0) (Nat.cast_nonneg (α := ℤ) a.length)
      nlinarith
/-- the product tree is a bilinear recursion (so a tensor of polynomial size) -/
def be : ℕ → Matrix n (m × n) ℤ → Matrix n (m × n) ℤ → Matrix n (m × n) ℤ
  | 0, U, U' => U * k.E * (U' * k.E) * k.Et | d+1, U, U' => k.L fun β => be d (U * k.V β) (U' * k.V β)
theorem be_eq : ∀ d U U', k.be d U U' = k.node d fun a => U * k.P a * k.E * (U' * k.P a * k.E) * k.Et
  | 0, U, U' => by simp [be, node, P]
  | d+1, U, U' => by simp [be, node, P, be_eq d, Matrix.mul_assoc]
theorem L_add (X Y) : k.L (fun β => X β + Y β) = k.L X + k.L Y := by
  ext p c; simp only [L, h, Matrix.add_apply, mul_add, sum_add_distrib]; split_ifs <;> simp
theorem be_add : ∀ d U U' Y, k.be d (U+U') Y = k.be d U Y + k.be d U' Y ∧
    k.be d Y (U+U') = k.be d Y U + k.be d Y U'
  | 0, U, U', Y => by simp [be, Matrix.add_mul, Matrix.mul_add]
  | d+1, U, U', Y => by
      simp only [be, Matrix.add_mul, (be_add d _ _ _).1, (be_add d _ _ _).2, L_add, and_self]
end PK
inductive Fm | inp (i : ℕ) | nand (f g : Fm)
def Fm.ev (a : List Bool) : Fm → Bool | inp i => a.getD i false | nand f g => !(f.ev a && g.ev a)
def Fm.dep : Fm → ℕ | inp _ => 0 | nand f g => max f.dep g.dep + 1
namespace PK
variable (k : PK R K n m)
def C (d : ℕ) : Fm → Matrix K (m × n) R
  | .inp i => k.G * up (R := R) (k.node d fun a => if a.getD i false then k.Et else 0)
  | .nand f g => k.G * up (R := R) (k.node d fun _ => k.Et) - k.G * up (R := R) (k.be d (k.gi (C d f)) (k.gi (C d g)))
def B (d δ : ℕ) : ℤ := d * k.κ^(4*d+2) * (k.κ^(d+1) + 3)^δ
theorem colM (X) (a : List Bool) : Col (k.gi X * k.P a * k.E) (k.κ^(a.length+1)) := by
  simpa [pow_succ'] using col_mul (col_mul (k.cgi X) (k.colP a) k.k0) k.cE
    (mul_nonneg k.k0 (pow_nonneg k.k0 _))
def HpathE (a : List Bool) (f : List Bool → Matrix n n ℤ) :
    Matrix ((Bool × m × n) × (Bool × m × n) × n) n ℤ := k.Hpath a (fun u => f u * k.Et) * k.E
theorem pathE (a : List Bool) (f : List Bool → Matrix n n ℤ)
    (h : ∀ u : List Bool, u.length = a.length → Col (f u) (k.κ^(2*a.length+2))) :
    Rel k.Z (k.G * up (R := R) (k.node a.length fun u => f u * k.Et) * up (R := R) (k.P a * k.E) - k.G * up (R := R) (f a))
      (k.B a.length 0) (k.HpathE a f) := by
  have p0 := pow_nonneg k.k0
  have := (k.path (p0 (2*a.length+2)) a (fun u => f u * k.Et) fun u hu => by
    simpa using col_mul (h u hu) k.cEt (p0 _)).mul k.cE (by have := p0 (2*a.length); have := p0 (2*a.length+2); positivity)
  refine Rel.mono (this.congr (by
    rw [Matrix.sub_mul, Matrix.mul_assoc k.G (up (f a * _)), ← up_mul (f a * _), Matrix.mul_assoc (f a), k.hE]
    simp [up_mul, Matrix.mul_assoc])) (le_of_eq (by unfold B; ring))
theorem up1 : (up (1 : Matrix n n ℤ) : Matrix n n R) = 1 := by ext; simp [up, one_apply]
theorem col1 (j : ℕ) : Col (1 : Matrix n n ℤ) (k.κ^j) := fun c => by
  simpa [one_apply, apply_ite abs] using one_le_pow₀ k.k1
theorem Bmono (d : ℕ) {i j : ℕ} (h : i ≤ j) : k.B d i ≤ k.B d j := by
  have := pow_nonneg k.k0 (d+1); have := pow_nonneg k.k0 (4*d+2)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) (by positivity)
theorem B0 (d i : ℕ) : 0 ≤ k.B d i := by
  have := pow_nonneg k.k0 (d+1); have := pow_nonneg k.k0 (4*d+2); unfold B; positivity
/-- the opening of a formula's commitment at the input a -/
def Henc (a : List Bool) : Fm → Matrix ((Bool × m × n) × (Bool × m × n) × n) n ℤ
  | .inp i => k.HpathE a fun u => if u.getD i false then 1 else 0
  | .nand f g => k.HpathE a (fun _ => 1) +
      -(k.HpathE a (fun u => k.gi (k.C a.length f) * k.P u * k.E * (k.gi (k.C a.length g) * k.P u * k.E)) +
        (Henc a f * (k.gi (k.C a.length g) * k.P a * k.E) + if f.ev a then Henc a g else 0))
/-- C_f encodes the bit f(a) on every input -/
theorem enc (a : List Bool) : ∀ f : Fm, Rel k.Z (k.C a.length f * up (R := R) (k.P a * k.E) -
    if f.ev a then k.G else 0) (k.B a.length f.dep) (k.Henc a f)
  | .inp i => by
      have := k.pathE a (fun u => if u.getD i false then 1 else 0) fun u _ => by
        split_ifs; exact k.col1 _; exact fun _ => by simpa using pow_nonneg k.k0 _
      refine this.congr ?_
      congr 1
      · simp only [C]; congr; ext1 u; split_ifs <;> simp
      · show (if a.getD i false = true then k.G else 0) = _
        by_cases h : a.getD i false = true
        · rw [if_pos h, if_pos h, up1, Matrix.mul_one]
        · rw [if_neg h, if_neg h]; ext; simp [up, mul_apply]
  | .nand f g => by
      set δ := max f.dep g.dep
      have hf := ((enc a f).mono (k.Bmono _ (le_max_left _ g.dep))).mul (k.colM (k.C a.length g) a) (k.B0 _ _)
      have hg := (enc a g).mono (k.Bmono _ (le_max_right f.dep _))
      have hg' : Rel k.Z (if f.ev a then k.C a.length g * up (R := R) (k.P a * k.E) - if g.ev a then k.G else 0 else 0)
          (k.B a.length δ) (if f.ev a then k.Henc a g else 0) := by
        by_cases h : f.ev a = true
        · rw [if_pos h, if_pos h]; exact hg
        · rw [if_neg h, if_neg h]; exact Rel.zero.mono (k.B0 _ _)
      have h1 := k.pathE a (fun _ => 1) fun _ _ => k.col1 _
      have h2 := k.pathE a (fun u => k.gi (k.C a.length f) * k.P u * k.E * (k.gi (k.C a.length g) * k.P u * k.E))
        fun u hu => by
          have := col_mul (k.colM (k.C a.length f) u) (k.colM (k.C a.length g) u) (pow_nonneg k.k0 _)
          rwa [← pow_add, hu, show a.length+1+(a.length+1) = 2*a.length+2 by ring] at this
      refine Rel.mono ((h1.add (h2.add (hf.add hg')).neg).congr (by
        simp only [C, be_eq, Fm.ev, Matrix.one_mul, up1, Matrix.mul_one, Matrix.sub_mul, up_mul,
          ← Matrix.mul_assoc, k.hgi]
        by_cases u : f.ev a = true <;> by_cases v : g.ev a = true <;> simp [u, v, k.hgi] <;> abel)) ?_
      have := k.Bmono a.length (Nat.zero_le δ)
      have e : k.B a.length (Fm.dep (.nand f g)) = k.B a.length δ * (k.κ^(a.length+1) + 3) := by
        simp only [B, Fm.dep, δ]; ring
      rw [e]; linarith
/-- the commitment M_g to g(a) = Σ_i f_i(a) G D_i (output bits placed by D_i), for inputs of length d -/
def commit {ι : Type} (s : Finset ι) (f : ι → Fm) (D : ι → Matrix n (m × n) ℤ) (d : ℕ) :
    Matrix K (m × n) R :=
  ∑ i ∈ s, k.G * up (R := R) (k.node d fun u => k.gi (k.C d (f i)) * k.P u * k.E * D i)
/-- its opening H_a at the input a -/
def opening {ι : Type} (s : Finset ι) (f : ι → Fm) (D : ι → Matrix n (m × n) ℤ) (a : List Bool) :
    Matrix ((Bool × m × n) × (Bool × m × n) × n) (m × n) ℤ :=
  ∑ i ∈ s, (k.Hpath a (fun u => k.gi (k.C a.length (f i)) * k.P u * k.E * D i) + k.Henc a (f i) * D i)
theorem ke {ι : Type} (s : Finset ι) (f : ι → Fm) (D : ι → Matrix n (m × n) ℤ) (hD : ∀ i, Col (D i) 1)
    (δ : ℕ) (hδ : ∀ i, (f i).dep ≤ δ) (a : List Bool) :
    Rel k.Z (k.commit s f D a.length * up (R := R) (k.P a)
      - ∑ i ∈ s, if (f i).ev a then k.G * up (R := R) (D i) else 0) (s.card * (2 * k.B a.length δ))
      (k.opening s f D a) := by
  unfold commit opening
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero
  | insert i s hi ih =>
      have p0 := pow_nonneg k.k0
      have h1 := k.path (p0 (2*a.length+2)) a (fun u => k.gi (k.C a.length (f i)) * k.P u * k.E * D i)
        fun u hu => col_mono (col_mul (k.colM _ u) (hD i) (p0 _))
          (by rw [mul_one]; exact pow_le_pow_right₀ k.k1 (by omega))
      have h2 := ((k.enc a (f i)).mono (k.Bmono _ (hδ i))).mul (hD i) (k.B0 _ _)
      rw [sum_insert hi (f := fun i => k.Hpath a _ + k.Henc a (f i) * D i)]
      refine Rel.mono (((h1.add h2).add ih).congr (by
        simp only [sum_insert hi, Matrix.add_mul, Matrix.sub_mul, up_mul, ← Matrix.mul_assoc, k.hgi]
        by_cases u : (f i).ev a = true <;> simp [u] <;> abel)) ?_
      have := k.Bmono a.length (Nat.zero_le δ)
      have e : k.B a.length 0 = a.length * k.κ^(2*a.length) * k.κ^(2*a.length+2) := by unfold B; ring
      rw [card_insert_of_notMem hi]; push_cast; linarith
/-- norm bound of the key equation: c · 2 B d δ ≤ κ^((d+2)(δ+5)) -/
theorem bound (d δ c : ℕ) (hd : 1 ≤ d) (hc : 2 * (c:ℤ) ≤ k.κ^2) : c * (2 * k.B d δ) ≤ k.κ^((d+2)*(δ+5)) := by
  have h2 := k.h2; have p0 := pow_nonneg k.k0
  have a1 : (d:ℤ) ≤ k.κ^d := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le)
    (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) h2 d)
  have a0 : k.κ^2 ≤ k.κ^(d+1) := pow_le_pow_right₀ k.k1 (by omega)
  have a2 : k.κ^(d+1) + 3 ≤ k.κ^(d+2) := by rw [pow_succ k.κ (d+1)]; nlinarith
  have := p0 (d+1); have := p0 2; have := p0 d; have := p0 (4*d+2)
  calc _ = (2*(c:ℤ)) * d * k.κ^(4*d+2) * (k.κ^(d+1) + 3)^δ := by unfold B; ring
    _ ≤ k.κ^2 * k.κ^d * k.κ^(4*d+2) * (k.κ^(d+2))^δ := by gcongr
    _ = k.κ^(5*d+4+(d+2)*δ) := by ring
    _ ≤ _ := pow_le_pow_right₀ k.k1 (by nlinarith)
/-- Lemma 3: the commitment, which depends on the length of a only, and the opening at a satisfy the key
equation with the page's norm bound. -/
theorem ke_joined {ι : Type} (s : Finset ι) (f : ι → Fm) (D : ι → Matrix n (m × n) ℤ)
    (hD : ∀ i, Col (D i) 1) (δ : ℕ) (hδ : ∀ i, (f i).dep ≤ δ) (d : ℕ) (hd : 1 ≤ d)
    (hs : 2 * (s.card : ℤ) ≤ k.κ^2) (a : List Bool) (ha : a.length = d) :
    Rel k.Z (k.commit s f D d * up (R := R) (k.P a)
      - ∑ i ∈ s, if (f i).ev a then k.G * up (R := R) (D i) else 0)
      (k.κ^((d+2)*(δ+5))) (k.opening s f D a) := by
  subst ha
  exact (k.ke s f D hD δ hδ a).mono (k.bound _ δ s.card hd hs)
end PK
end KeyEquation
#print axioms KeyEquation.PK.bound
#print axioms KeyEquation.PK.be_eq
#print axioms KeyEquation.PK.ke
#print axioms KeyEquation.PK.be_add
#print axioms KeyEquation.PK.ke_joined
#print axioms KeyEquation.Rel.enc
