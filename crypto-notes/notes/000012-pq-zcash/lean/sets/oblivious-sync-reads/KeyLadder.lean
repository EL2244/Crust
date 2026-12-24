import KeyEquation
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
/-! Key ladder: step, path, product with offsets. S b stands for the key of rung b; S is arbitrary, so
taking block injections makes H independent of the keys. -/
namespace KeyEquation.PK
open Matrix TagTreeLabels Finset
variable {R : Type} [CommRing R] {K K' n m : Type} [Fintype K] [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m] (k : PK R K n m)
def IG : Matrix K ((Bool × m × n) × (Bool × m × n) × n) R := fun x u => if u.1 = u.2.1 then k.G x u.2.2 else 0
theorem step' (X : Bool → Matrix n (m × n) ℤ) (β : Bool) :
    k.G * up (R := R) (X β) = k.IG * up (R := R) (Hstep X β) := by
  unfold Hstep
  · ext x c
    rw [mul_apply (M := k.IG), Fintype.sum_prod_type,
      sum_eq_single (β,c) (fun i _ hi => by simp [up, hi]) (by simp), Fintype.sum_prod_type, sum_comm]
    simp [IG, up, mul_apply]
/-- H is integral, of column l1 norm at most B, and M S = Z S * H for every key family S -/
def RelS {a b : Type} [Fintype a] (Z : (ℕ → Matrix K' K R) → Matrix K' a R)
    (M : (ℕ → Matrix K' K R) → Matrix K' b R) (B : ℤ) (H : Matrix a b ℤ) : Prop :=
  Col H B ∧ ∀ S, M S = Z S * up H
section
variable {a b c : Type} [Fintype a] {Z : (ℕ → Matrix K' K R) → Matrix K' a R}
theorem RelS.rel {M : (ℕ → Matrix K' K R) → Matrix K' b R} {x H} (h : RelS Z M x H) (S) :
    Rel (Z S) (M S) x H := ⟨h.1, h.2 S⟩
theorem RelS.mono {M : (ℕ → Matrix K' K R) → Matrix K' b R} {x y H} (h : RelS Z M x H) (g : x ≤ y) :
    RelS Z M y H := ⟨col_mono h.1 g, h.2⟩
theorem RelS.congr {M M' : (ℕ → Matrix K' K R) → Matrix K' b R} {x H} (h : RelS Z M x H)
    (e : ∀ S, M' S = M S) : RelS Z M' x H := ⟨h.1, fun S => (e S).trans (h.2 S)⟩
theorem RelS.zero : RelS Z (fun _ => (0 : Matrix K' b R)) 0 0 :=
  ⟨fun _ => by simp, fun S => by show (0 : Matrix K' b R) = _; ext; simp [up, mul_apply]⟩
theorem RelS.add {M₁ M₂ : (ℕ → Matrix K' K R) → Matrix K' b R} {x y H J} (h : RelS Z M₁ x H)
    (g : RelS Z M₂ y J) : RelS Z (fun S => M₁ S + M₂ S) (x+y) (H+J) :=
  ⟨((h.rel 0).add (g.rel 0)).1, fun S => ((h.rel S).add (g.rel S)).2⟩
theorem RelS.neg {M : (ℕ → Matrix K' K R) → Matrix K' b R} {x H} (h : RelS Z M x H) :
    RelS Z (fun S => -M S) x (-H) := ⟨(h.rel 0).neg.1, fun S => (h.rel S).neg.2⟩
theorem RelS.mul [Fintype b] {M : (ℕ → Matrix K' K R) → Matrix K' b R} {Y : Matrix b c ℤ} {x y H}
    (h : RelS Z M x H) (hy : Col Y y) (h0 : 0 ≤ x) : RelS Z (fun S => M S * up Y) (x*y) (H*Y) :=
  ⟨((h.rel 0).mul hy h0).1, fun S => ((h.rel S).mul hy h0).2⟩
end
variable (N : ℕ)
/-- rung b: S (b+1) W_i R_j - [i=j] S b G (W R = Z + IG) -/
def ZZ (S : ℕ → Matrix K' K R) (N : ℕ) : Matrix K' (Fin N × (Bool × m × n) × (Bool × m × n) × n) R := fun x u =>
  (S (u.1+1) * (k.Z + k.IG) - S u.1 * k.IG) x u.2
/-- the opening of one step, placed in rung b -/
def HstepL (X : Bool → Matrix n (m × n) ℤ) (β : Bool) (b : ℕ) : Matrix (Fin N × (Bool × m × n) × (Bool × m × n) × n) (m × n) ℤ :=
  Matrix.of fun u c => if u.1.val = b then Hstep X β u.2 c else 0
theorem stepLadder {X : Bool → Matrix n (m × n) ℤ} {x} (hx : ∀ β, Col (X β) x) (h0 : 0 ≤ x) (β : Bool)
    (b : ℕ) (hb : b < N) : RelS (fun S : ℕ → Matrix K' K R => k.ZZ S N)
      (fun S => S (b+1) * (k.G * up (R := R) (k.L X * k.V β))
      - S b * (k.G * up (R := R) (X β))) (k.κ * x) (HstepL N X β b) := by
  obtain ⟨h1, h2⟩ := k.step hx h0 β
  have h3 := k.step' X β
  have eH : HstepL N X β b = Matrix.of fun u c => if u.1 = ⟨b, hb⟩ then Hstep X β u.2 c else 0 := by
    ext u c; simp [HstepL, Fin.ext_iff]
  rw [eH]
  generalize Hstep X β = H at h1 h2 h3 ⊢
  refine ⟨fun c => ?_, fun S => ?_⟩
  · rw [Fintype.sum_prod_type, sum_eq_single ⟨b, hb⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simpa using h1 c
  · beta_reduce
    rw [sub_eq_iff_eq_add.1 h2, h3, ← Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    ext x c
    rw [mul_apply (M := k.ZZ S N), Fintype.sum_prod_type,
      sum_eq_single ⟨b, hb⟩ (fun i _ hi => by simp [up, hi]) (by simp), mul_apply]
    simp only [ZZ, up, map_apply, of_apply, ite_true]
/-- the opening of the path a, in the rungs from o on -/
def HpathL (o : ℕ) : List Bool → (List Bool → Matrix n (m × n) ℤ) → Matrix (Fin N × (Bool × m × n) × (Bool × m × n) × n) (m × n) ℤ
  | [], _ => 0
  | β :: a, f => HstepL N (fun β => k.node a.length fun u => f (β :: u)) β (o + a.length) * k.P a +
      HpathL o a fun u => f (β :: u)
/-- a path spends d rungs, at any offset o (also the linear recommit used for padding) -/
theorem pathLadder {x} (h0 : 0 ≤ x) (o : ℕ) : ∀ (a : List Bool) f, o + a.length ≤ N →
    (∀ u : List Bool, u.length = a.length → Col (f u) x) →
    RelS (fun S : ℕ → Matrix K' K R => k.ZZ S N) (fun S => S (o + a.length) * (k.G * up (R := R) (k.node a.length f) * up (R := R) (k.P a))
      - S o * (k.G * up (R := R) (f a))) (a.length * k.κ^(2*a.length) * x) (k.HpathL N o a f)
  | [], f, _, _ => by
      have : (up (1 : Matrix (m × n) (m × n) ℤ) : Matrix _ _ R) = 1 := by ext; simp [up, one_apply]
      exact (RelS.zero.congr fun S => by simp [node, P, this]).mono (by simp)
  | β :: a, f, ho, h => by
      have p0 := pow_nonneg k.k0
      have hl : o + a.length < N := by simp at ho; omega
      have s := (k.stepLadder (K' := K') N (fun β => k.colN h0 a.length (fun u => f (β :: u)) fun u hu => h _ (by simp [hu]))
        (mul_nonneg (p0 _) h0) β _ hl).mul (k.colP a) (mul_nonneg k.k0 (mul_nonneg (p0 _) h0))
      have := s.add (pathLadder h0 o a (fun u => f (β :: u)) hl.le fun u hu => h _ (by simp [hu]))
      refine (this.congr fun S => by
        simp [node, P, up_mul, Matrix.sub_mul, Matrix.mul_assoc, add_assoc]).mono ?_
      have e1 : k.κ^(2*a.length) ≤ k.κ^(2*(a.length+1)) := pow_le_pow_right₀ k.k1 (by omega)
      have e2 : k.κ^(2*a.length+1) ≤ k.κ^(2*(a.length+1)) := pow_le_pow_right₀ k.k1 (by omega)
      have e3 : k.κ * (k.κ^a.length * x) * k.κ^a.length = k.κ^(2*a.length+1) * x := by ring
      rw [e3, List.length_cons]; push_cast
      have := mul_le_mul_of_nonneg_right e2 h0
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 h0) (Nat.cast_nonneg (α := ℤ) a.length)
      nlinarith
/-- two-key product: f stacked on g -/
theorem prod2 {z : Type} [Fintype z] {Y : (ℕ → Matrix K' K R) → Matrix K' z R}
    {G2 G1 G0 : (ℕ → Matrix K' K R) → Matrix K' n R} {U U' : Matrix n n ℤ}
    {f g : Bool} {x y γ Hf Hg} (hf : RelS Y (fun S => G2 S * up (R := R) U - if f then G1 S else 0) x Hf)
    (hg : RelS Y (fun S => G1 S * up (R := R) U' - if g then G0 S else 0) y Hg) (hU : Col U' γ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    RelS Y (fun S => G2 S * up (R := R) (U * U') - if f && g then G0 S else 0) (x*γ + y)
      (Hf * U' + if f then Hg else 0) := by
  have h := hf.mul hU hx
  cases f
  · rw [if_neg (show ¬ false = true by simp), add_zero]
    exact (h.congr fun S => by simp [up_mul, Matrix.mul_assoc]).mono (by linarith)
  · exact (h.add hg).congr fun S => by simp [up_mul, Matrix.mul_assoc, Matrix.sub_mul]
def HpathLE (o : ℕ) (a : List Bool) (f : List Bool → Matrix n n ℤ) : Matrix (Fin N × (Bool × m × n) × (Bool × m × n) × n) n ℤ :=
  k.HpathL N o a (fun u => f u * k.Et) * k.E
theorem pathLadderE (o : ℕ) (a : List Bool) (ho : o + a.length ≤ N) (f : List Bool → Matrix n n ℤ)
    (h : ∀ u : List Bool, u.length = a.length → Col (f u) (k.κ^(2*a.length+2))) :
    RelS (fun S : ℕ → Matrix K' K R => k.ZZ S N) (fun S => S (o + a.length) * (k.G * up (R := R) (k.node a.length fun u => f u * k.Et) *
      up (R := R) (k.P a * k.E)) - S o * k.G * up (R := R) (f a)) (k.B a.length 0)
      (k.HpathLE N o a f) := by
  have p0 := pow_nonneg k.k0
  have e : up (R := R) k.Et * up (R := R) k.E = 1 := by rw [← up_mul, k.hE, up1]
  have := (k.pathLadder (K' := K') N (p0 (2*a.length+2)) o a (fun u => f u * k.Et) ho fun u hu => by
    simpa using col_mul (h u hu) k.cEt (p0 _)).mul k.cE (by have := p0 (2*a.length); have := p0 (2*a.length+2); positivity)
  exact (this.congr fun S => by simp [Matrix.sub_mul, up_mul, Matrix.mul_assoc, e]).mono
    (le_of_eq (by unfold B; ring))
theorem eU (Y : Matrix K' K R) (C) (a) : Y * k.G * up (R := R) (k.gi C * k.P a * k.E) = Y * (C * up (R := R) (k.P a * k.E)) := by
  rw [Matrix.mul_assoc (k.gi C), up_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.G, k.hgi]
/-- the constant 1 at length (u+1) d, padded by linear recommits -/
def one (d : ℕ) : ℕ → Matrix K (m × n) R
  | 0 => k.G * up (R := R) (k.node d fun _ => (1 : Matrix n n ℤ) * k.Et)
  | u+1 => k.G * up (R := R) (k.node d fun a => k.gi (one d u) * k.P a * k.E * k.Et)
def HoneL (a : List Bool) (o : ℕ) : ℕ → Matrix (Fin N × (Bool × m × n) × (Bool × m × n) × n) n ℤ
  | 0 => k.HpathLE N o a fun _ => 1
  | u+1 => k.HpathLE N (o + (u+1) * a.length) a (fun v => k.gi (k.one a.length u) * k.P v * k.E) +
      HoneL a o u
theorem one_enc (a : List Bool) (o : ℕ) : ∀ u, o + (u+1) * a.length ≤ N →
    RelS (fun S : ℕ → Matrix K' K R => k.ZZ S N)
    (fun S => S (o + (u+1) * a.length) * (k.one a.length u * up (R := R) (k.P a * k.E)) - S o * k.G)
      ((u+1) * k.B a.length 0) (k.HoneL N a o u)
  | 0, h => ((k.pathLadderE (K' := K') N o a (by simpa using h) (fun _ => 1) fun _ _ => k.col1 _).congr
      fun S => by simp [one, up1]).mono (by simp)
  | u+1, h => by
      have e : o + (u+1+1) * a.length = o + (u+1) * a.length + a.length := by ring
      have := (k.pathLadderE (K' := K') N (o + (u+1) * a.length) a (by omega) (fun v => k.gi (k.one a.length u) * k.P v * k.E)
        fun v hv => col_mono (k.colM _ v) (pow_le_pow_right₀ k.k1 (by omega))).add (one_enc a o u (by omega))
      refine (this.congr fun S => ?_).mono (le_of_eq ?_)
      · beta_reduce
        rw [k.eU _ (k.one a.length u) a, sub_add_sub_cancel, ← e] <;> rfl
      · push_cast; ring
def len : Fm → ℕ | .inp _ => 1 | .nand f g => len g + len f + 1
theorem len_le : ∀ f : Fm, len f + 1 ≤ 2^(f.dep+1)
  | .inp _ => by simp [len, Fm.dep]
  | .nand f g => by
      have := len_le f; have := len_le g
      have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ (le_max_left f.dep g.dep))
      have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ (le_max_right f.dep g.dep))
      simp only [len, Fm.dep, pow_succ 2 (max _ _ + 1), Nat.succ_eq_add_one] at *; omega
def C2 (d : ℕ) : Fm → Matrix K (m × n) R
  | .inp i => k.G * up (R := R) (k.node d fun a => (if a.getD i false then (1 : Matrix n n ℤ) else 0) * k.Et)
  | .nand f g => k.one d (len g + len f) - k.G * up (R := R) (k.be d (k.gi (C2 d f)) (k.gi (C2 d g)))
/-- the opening of a formula's laddered commitment at the input a, in the rungs from o on -/
def HencL (a : List Bool) : Fm → ℕ → Matrix (Fin N × (Bool × m × n) × (Bool × m × n) × n) n ℤ
  | .inp i, o => k.HpathLE N o a fun u => if u.getD i false then 1 else 0
  | .nand f g, o => k.HoneL N a o (len g + len f) +
      -(k.HpathLE N (o + len g * a.length + len f * a.length) a
          (fun u => k.gi (k.C2 a.length f) * k.P u * k.E * (k.gi (k.C2 a.length g) * k.P u * k.E)) +
        (HencL a f (o + len g * a.length) * (k.gi (k.C2 a.length g) * k.P a * k.E) +
          if f.ev a then HencL a g o else 0))
/-- laddered encoding of a NAND formula, at any offset, len·d rungs, norm len times that of the single-key encoding -/
theorem encLadder (a : List Bool) : ∀ (f : Fm) (o : ℕ), o + len f * a.length ≤ N →
    RelS (fun S : ℕ → Matrix K' K R => k.ZZ S N)
    (fun S => S (o + len f * a.length) * k.G * up (R := R) (k.gi (k.C2 a.length f) * k.P a * k.E) -
      if f.ev a then S o * k.G else 0) (len f * k.B a.length f.dep) (k.HencL N a f o)
  | .inp i, o, h => by
      have := k.pathLadderE (K' := K') N o a (by simpa [len] using h) (fun u => if u.getD i false then 1 else 0) fun u _ => by
        split_ifs; exact k.col1 _; exact fun _ => by simpa using pow_nonneg k.k0 _
      refine (this.congr fun S => ?_).mono (by simp [len, Fm.dep])
      beta_reduce
      rw [k.eU _ (k.C2 a.length (.inp i)) a]
      congr 1
      · simp only [len, one_mul, C2]
      · show (if a.getD i false = true then _ else 0) = _
        by_cases h : a.getD i false = true
        · rw [if_pos h, if_pos h, up1, Matrix.mul_one]
        · rw [if_neg h, if_neg h]; ext; simp [up, mul_apply]
  | .nand f g, o, h => by
      have e : o + len (.nand f g) * a.length = o + len g * a.length + len f * a.length + a.length := by
        simp only [len]; ring
      have b0 := k.B0 a.length
      have h3 := prod2 (G2 := fun S : ℕ → Matrix K' K R => S (o + len g * a.length + len f * a.length) * k.G)
        (G1 := fun S : ℕ → Matrix K' K R => S (o + len g * a.length) * k.G)
        (G0 := fun S : ℕ → Matrix K' K R => S o * k.G)
        (encLadder a f (o + len g * a.length) (by omega)) (encLadder a g o (by omega)) (k.colM _ a)
        (by have := b0 f.dep; positivity) (by have := b0 g.dep; positivity)
      have h1 := k.one_enc (K' := K') N a o (len g + len f) h
      have h2 := k.pathLadderE (K' := K') N (o + len g * a.length + len f * a.length) a (by omega)
        (fun u => k.gi (k.C2 a.length f) * k.P u * k.E * (k.gi (k.C2 a.length g) * k.P u * k.E)) fun u hu => by
          have := col_mul (k.colM (k.C2 a.length f) u) (k.colM (k.C2 a.length g) u) (pow_nonneg k.k0 _)
          rwa [← pow_add, hu, show a.length+1+(a.length+1) = 2*a.length+2 by ring] at this
      rw [← e] at h2
      refine ((h1.add (h2.add h3).neg).congr fun S => ?_).mono ?_
      · beta_reduce
        rw [k.eU _ (k.C2 a.length (.nand f g)) a]
        simp only [C2, be_eq, Fm.ev, Matrix.sub_mul, Matrix.mul_sub, len]
        by_cases u : f.ev a = true <;> by_cases v : g.ev a = true <;> simp [u, v] <;> abel
      have m0 := k.Bmono a.length (Nat.zero_le (max f.dep g.dep))
      have m1 := k.Bmono a.length (le_max_left f.dep g.dep)
      have m2 := k.Bmono a.length (le_max_right f.dep g.dep)
      have e2 : k.B a.length (Fm.dep (.nand f g)) = k.B a.length (max f.dep g.dep) * (k.κ^(a.length+1) + 3) := by
        simp only [B, Fm.dep]; ring
      have p := pow_nonneg k.k0 (a.length+1); have q := b0 (max f.dep g.dep)
      rw [e2]; simp only [len]; push_cast
      generalize k.B a.length (max f.dep g.dep) = y at *; generalize k.κ^(a.length+1) = c at *
      have x0 : (0:ℤ) ≤ len f := by positivity
      have x1 : (0:ℤ) ≤ len g := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1 x0) p
      have := mul_le_mul_of_nonneg_left m2 x1
      have := mul_le_mul_of_nonneg_left m0 x0
      have := mul_le_mul_of_nonneg_left m0 x1
      have := mul_nonneg x1 (mul_nonneg q p); have := mul_nonneg q p
      have := mul_nonneg x0 q; have := mul_nonneg x1 q
      nlinarith
/-- len f · B d δ is at most κ^((d+3)(δ+5)) -/
theorem ladder_bound (d : ℕ) (f : Fm) : (len f : ℤ) * k.B d f.dep ≤ k.κ^((d+3)*(f.dep+5)) := by
  have h2 := k.h2; have p0 := pow_nonneg k.k0
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e : k.B 0 f.dep = 0 := by simp [B]
    rw [e, mul_zero]; exact p0 _
  · have a1 : (d:ℤ) ≤ k.κ^d := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le)
      (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) h2 d)
    have a0 : k.κ^2 ≤ k.κ^(d+1) := pow_le_pow_right₀ k.k1 (by omega)
    have a4 : (4:ℤ) ≤ k.κ^2 := by nlinarith
    have := p0 (d+1); have := p0 2; have := p0 d; have := p0 (4*d+2); have := p0 (f.dep+1)
    have a2 : k.κ^(d+1) + 3 ≤ k.κ^(d+2) := by rw [pow_succ k.κ (d+1)]; nlinarith
    have a3 : (len f : ℤ) ≤ k.κ^(f.dep+1) := by
      have l1 := len_le f
      have l2 : (len f : ℤ) + 1 ≤ 2^(f.dep+1) := by exact_mod_cast l1
      have l3 := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) h2 (f.dep+1)
      linarith
    have x0 : (0:ℤ) ≤ len f := by positivity
    have x1 : (0:ℤ) ≤ k.κ^(d+1) + 3 := by linarith
    calc (len f : ℤ) * k.B d f.dep = (len f : ℤ) * d * k.κ^(4*d+2) * (k.κ^(d+1) + 3)^f.dep := by
          unfold B; ring
      _ ≤ k.κ^(f.dep+1) * k.κ^d * k.κ^(4*d+2) * (k.κ^(d+2))^f.dep := by gcongr
      _ = k.κ^(5*d+3+(d+3)*f.dep) := by ring
      _ ≤ _ := pow_le_pow_right₀ k.k1 (by nlinarith)
/-- laddered encoding with norm bound κ^((d+3)(δ+5)) -/
theorem encLadder_bound (a : List Bool) (f : Fm) (o : ℕ) (h : o + len f * a.length ≤ N) :
    RelS (fun S : ℕ → Matrix K' K R => k.ZZ S N)
    (fun S => S (o + len f * a.length) * k.G * up (R := R) (k.gi (k.C2 a.length f) * k.P a * k.E) -
      if f.ev a then S o * k.G else 0) (k.κ^((a.length+3)*(f.dep+5))) (k.HencL N a f o) :=
  (k.encLadder (K' := K') N a f o h).mono (k.ladder_bound a.length f)
end KeyEquation.PK
#print axioms KeyEquation.PK.encLadder
#print axioms KeyEquation.PK.ladder_bound
#print axioms KeyEquation.PK.encLadder_bound
#print axioms KeyEquation.PK.len_le
#print axioms KeyEquation.PK.pathLadder
#print axioms KeyEquation.PK.prod2
#print axioms KeyEquation.PK.stepLadder
#print axioms KeyEquation.PK.pathLadderE
#print axioms KeyEquation.PK.one_enc
#print axioms KeyEquation.PK.RelS.rel
#print axioms KeyEquation.PK.RelS.mono
#print axioms KeyEquation.PK.RelS.congr
#print axioms KeyEquation.PK.RelS.zero
#print axioms KeyEquation.PK.RelS.add
#print axioms KeyEquation.PK.RelS.neg
#print axioms KeyEquation.PK.RelS.mul
