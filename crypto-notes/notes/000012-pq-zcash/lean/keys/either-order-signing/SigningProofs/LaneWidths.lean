import SigningProofs.SealLaneProofs
/-! split_sum_mod_q' (slots of degree 2); the stage equations give the link for k 6, l 10, with the norm cap, and conversely. -/
namespace EitherOrderSigning.RingIntegerLemmas
open Finset OneMessageSigner RoundingExtraction QuadraticAlgebra
section
variable {F : Type} [Field F] {w : F}
/-- a_c(Y) for a = a_0(X^2) + X a_1(X^2) -/
def part (Y : F) (a : N → F) (c : ℕ) : F := ∑ n ∈ range 128, a (2 * n + c : ℕ) * Y ^ n
theorem part_nm {Y : F} (h : Y ^ 128 = -1) (a b : N → F) : part Y (nm a b) 0 = part Y a 0 * part Y b 0 + part Y a 1 * Y * part Y b 1 ∧
    part Y (nm a b) 1 = part Y a 1 * part Y b 0 + part Y a 0 * part Y b 1 := by
  let g := algebraMap F (QuadraticAlgebra F Y 0)
  have p : (ω : QuadraticAlgebra F Y 0) ^ 2 = g Y := by rw [sq, omega_mul_omega_eq_mk]; rfl
  have e : ∀ a : N → F, ∑ n, g (a n) * ω ^ n.val = g (part Y a 0) + g (part Y a 1) * ω := fun a => by
    rw [← SignatureRows.sum_N' fun u n => g (a n) * ω ^ u, show 2 ^ 8 = 128 * 2 from rfl, RoundByRound.sum_two]
    simp only [part, map_sum, map_mul, map_pow, sum_mul, pow_succ _ (2 * _), pow_mul, p, add_zero, mul_assoc]
  have := nm_ev (ω : QuadraticAlgebra F Y 0) (by rw [show 256 = 2 * 128 from rfl, pow_mul, p, ← map_pow, h]; simp) (g ∘ a) (g ∘ b)
  rw [show nm (g ∘ a) (g ∘ b) = g ∘ nm a b from funext fun j => by simp [nm]] at this
  simp only [Function.comp, e] at this
  exact ⟨by have := congrArg re this; simp [g] at this; rw [this]; ring, by have := congrArg im this; simp [g] at this; rw [this]; ring⟩
variable (hw : w ^ 128 = -1) (two : (2 : F) ≠ 0)
include hw
theorem pw256 (a k : ℕ) : w ^ (a + 256 * k) = w ^ a := by
  rw [pow_add, pow_mul, show w ^ 256 = 1 by rw [show 256 = 128 * 2 from rfl, pow_mul, hw]; ring]; ring
include two
theorem orth2 {n n' : ℕ} (l : n < 128) (l' : n' < 128) : ∑ h : H, ∑ s : Fin 8,
    (w ^ (2 * (h.val + 16 * s.val) + 1)) ^ n' * w⁻¹ ^ ((2 * (h.val + 16 * s.val) + 1) * n) = if n' = n then 128 else 0 := by
  have z : w ≠ 0 := fun e => by simp [e] at hw
  set ρ := w ^ n' * w⁻¹ ^ n with hρ
  have e : ∀ k, (w ^ (2 * k + 1)) ^ n' * w⁻¹ ^ ((2 * k + 1) * n) = ρ * (ρ ^ 2) ^ k := fun k => by rw [hρ]; ring
  simp only [e]
  rw [sum_comm, show ∑ s : Fin 8, ∑ h : H, ρ * (ρ ^ 2) ^ (h.val + 16 * s.val) = ρ * ∑ k ∈ range (16 * 8), (ρ ^ 2) ^ k by
    simp only [SignatureRows.sum_mul_range 8 16, mul_sum, Finset.sum_range (n := 8), Finset.sum_range (n := 16), add_comm]]
  split
  · next q => rw [show ρ = 1 by rw [hρ, q, ← mul_pow, mul_inv_cancel₀ z, one_pow]]; simp
  · next q =>
    have o : orderOf w = 2 ^ (7 + 1) := orderOf_eq_prime_pow (fun c => two (by
      rw [show w ^ 2 ^ 7 = -1 from hw] at c; linear_combination -c)) (by simpa using pw256 hw 0 1)
    have r1 : ρ ^ 2 ≠ 1 := fun c => q (by
      have : w ^ (2 * n') = w ^ (2 * n) := by
        rw [hρ, inv_pow, ← div_eq_mul_inv, div_pow, div_eq_one_iff_eq (by positivity), ← pow_mul, ← pow_mul] at c; simpa [mul_comm] using c
      have := pow_injOn_Iio_orderOf (by simp [o]; omega) (by simp [o]; omega) this
      omega)
    have r2 : (ρ ^ 2) ^ (16 * 8) = 1 := by
      have a := pw256 hw 0 n'; have b := pw256 hw 0 n
      rw [hρ, inv_pow, ← pow_mul, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n', mul_comm n]; simp_all
    rw [geom_sum_eq r1, r2]; simp
omit hw two in
def ix (h : H) (m : Fin 8) (c : Fin 2) : N := (2 * (8 * h.val + m.val) + c.val : ℕ)
omit hw two in
/-- the third stage's table at dg = 2 -/
def tab3 (w : F) (a : N → F) (h : H) (s : Fin 8) (c c' : Fin 2) : F := let Y := w ^ (2 * (h.val + 16 * s.val) + 1)
  part Y a (c.val ^^^ c'.val) * 128⁻¹ * if c < c' then Y else 1
/-- mod q; z = w^8 -/
theorem split_sum_mod_q' {I J : Type} [Fintype J] (A : I → J → N → F) (x : J → N → F) (y : I → N → F) (u : J → H → Fin 8 → Fin 2 → F)
    (r : J → H → Fin 2 → Fin 8 → F) (v : I → H → Fin 2 → Fin 8 → F) (u' : I → H → Fin 8 → Fin 2 → F)
    (s1 : ∀ j s m c, ∑ h : H, w ^ (8 * (2 * s.val + 1) * h.val) * x j (ix h m c) = u j s m c)
    (s2 : ∀ j h c s, ∑ m : Fin 8, w ^ ((2 * h.val + 1 + 32 * s.val) * m.val) * u j h m c = r j h c s)
    (s3 : ∀ i h c s, ∑ p : J × Fin 2, tab3 w (A i p.1) h s c p.2 * r p.1 h p.2 s = v i h c s)
    (s4 : ∀ i h m c, ∑ s : Fin 8, w⁻¹ ^ (32 * s.val * m.val) * v i h c s = u' i h m c) :
    (∀ i s m c, ∑ h : H, w⁻¹ ^ ((2 * h.val + 1) * m.val + 16 * h.val * s.val) * u' i h m c = w ^ (8 * s.val) * y i (ix s m c)) ↔
    ∀ i n, y i n = ∑ j, nm (A i j) (x j) n := by
  have z : w ≠ 0 := fun e => by simp [e] at hw
  have hi : w⁻¹ ^ 128 = -1 := by rw [inv_pow, hw]; norm_num
  have n128 : (128 : F) ≠ 0 := by rw [show (128 : F) = 2 ^ 7 by norm_num]; exact pow_ne_zero _ two
  have a : ∀ j h c s, r j h c s = part (w ^ (2 * (h.val + 16 * s.val) + 1)) (x j) c := fun j h c s => by
    rw [← s2, part, show 128 = 8 * 16 from rfl, SignatureRows.sum_mul_range, sum_comm, Finset.sum_range]
    refine sum_congr rfl fun m _ => ?_
    rw [← s1, mul_sum, Finset.sum_range]
    refine sum_congr rfl fun h' _ => ?_
    rw [← pow_mul, show (2 * (h.val + 16 * s.val) + 1) * (8 * h'.val + m.val) =
      ((2 * h.val + 1 + 32 * s.val) * m.val + 8 * (2 * h.val + 1) * h'.val) + 256 * (s.val * h'.val) by ring, pw256 hw, ix]; ring
  have b : ∀ i h c s, v i h c s = 128⁻¹ * part (w ^ (2 * (h.val + 16 * s.val) + 1)) (fun n => ∑ j, nm (A i j) (x j) n) c := fun i h c s => by
    rw [← s3, part, Fintype.sum_prod_type]; simp only [sum_mul]; rw [sum_comm (s := range _), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := part_nm (Y := w ^ (2 * (h.val + 16 * s.val) + 1)) (by
      rw [← pow_mul, show (2 * (h.val + 16 * s.val) + 1) * 128 = 128 + 256 * (h.val + 16 * s.val) by ring, pw256 hw, hw]) (A i j) (x j)
    rw [← part, Fin.sum_univ_two, a, a]
    fin_cases c <;> simp [tab3, this.1, this.2] <;> ring
  have c : ∀ i s m c, ∑ h : H, w⁻¹ ^ ((2 * h.val + 1) * m.val + 16 * h.val * s.val) * u' i h m c =
      w ^ (8 * s.val) * ∑ j, nm (A i j) (x j) (ix s m c) := fun i s m c => by
    simp only [← s4, b]
    generalize eg : (fun n => ∑ j, nm (A i j) (x j) n) = g
    have l : 8 * s.val + m.val < 128 := by omega
    have : g (ix s m c) = 128⁻¹ * ∑ n ∈ range 128, g (2 * n + c.val : ℕ) * if n = 8 * s.val + m.val then 128 else 0 := by
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, l, if_true, ix]; field_simp
    rw [congrFun eg, this, sum_congr (s₁ := range 128) rfl fun n q => by rw [← orth2 hw two l (mem_range.1 q)]]
    simp only [part, mul_sum]
    rw [sum_comm (s := range 128)]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm (s := range 128)]
    refine sum_congr rfl fun s' _ => sum_congr rfl fun n _ => ?_
    rw [show (2 * (h.val + 16 * s'.val) + 1) * (8 * s.val + m.val) =
      (8 * s.val + (((2 * h.val + 1) * m.val + 16 * h.val * s.val) + 32 * s'.val * m.val)) + 256 * (s.val * s'.val) by ring, pw256 hi,
      pow_add _ (8 * s.val), pow_add _ (_ + _), inv_pow _ (8 * s.val)]
    have := pow_ne_zero (8 * s.val) z
    field_simp
  simp only [c]
  refine ⟨fun h i n => ?_, fun h i s m c => by rw [h]⟩
  have := n.val_lt
  rw [show n = ix ⟨n.val / 16, by omega⟩ ⟨n.val % 16 / 2, by omega⟩ ⟨n.val % 2, by omega⟩ by
    rw [ix, show 2 * (8 * (n.val / 16) + n.val % 16 / 2) + n.val % 2 = n.val by omega, ZMod.natCast_zmod_val]]
  exact (mul_left_cancel₀ (pow_ne_zero _ z) (h ..)).symm
omit hw two in
/-- the first two stages -/
def fwd (w : F) (x : N → F) (h : H) (c : Fin 2) (s : Fin 8) : F :=
  ∑ m : Fin 8, w ^ ((2 * h.val + 1 + 32 * s.val) * m.val) * ∑ g : H, w ^ (8 * (2 * h.val + 1) * g.val) * x (ix g m c)
omit hw two in
/-- the last two stages -/
def bwd (w : F) (v : H → Fin 2 → Fin 8 → F) (s : H) (c : Fin 2) (m : Fin 8) : F :=
  ∑ h : H, w⁻¹ ^ ((2 * h.val + 1) * m.val + 16 * h.val * s.val) * ∑ t : Fin 8, w⁻¹ ^ (32 * t.val * m.val) * v h c t
omit hw two in
theorem part_one (Y : F) : part Y (Pi.single 0 1) 0 = 1 ∧ part Y (Pi.single 0 1) 1 = 0 := by
  have z : ∀ k : ℕ, 0 < k → k < 256 → (Pi.single 0 1 : N → F) k = 0 := fun k a b =>
    Pi.single_eq_of_ne (fun e => by have := (ZMod.natCast_eq_zero_iff k 256).1 e; omega) _
  refine ⟨?_, sum_eq_zero fun n q => by rw [z _ (by omega) (by have := mem_range.1 q; omega), zero_mul]⟩
  rw [part, sum_eq_single 0 (fun n q n0 => by rw [z _ (by omega) (by have := mem_range.1 q; omega), zero_mul]) (by simp)]; simp
theorem bwd_fwd (x : N → F) (s m c) : bwd w (fun h c s => 128⁻¹ * fwd w x h c s) s c m = w ^ (8 * s.val) * x (ix s m c) := by
  have t : ∀ h s c c', tab3 w (Pi.single 0 1) h s c c' = if c = c' then 128⁻¹ else 0 := fun h s c c' => by
    fin_cases c <;> fin_cases c' <;> simp [tab3, part_one]
  have := (split_sum_mod_q' hw two (I := Unit) (J := Unit) (fun _ _ => Pi.single 0 1) (fun _ => x) (fun _ => x)
    (fun _ s m c => ∑ h : H, w ^ (8 * (2 * s.val + 1) * h.val) * x (ix h m c)) (fun _ => fwd w x) (fun _ h c s => 128⁻¹ * fwd w x h c s)
    (fun _ h m c => ∑ s : Fin 8, w⁻¹ ^ (32 * s.val * m.val) * (128⁻¹ * fwd w x h c s)) (fun _ _ _ _ => rfl) (fun _ _ _ _ => by rw [fwd])
    (fun _ h c s => by simp only [t, Fintype.sum_prod_type, Fintype.sum_unique, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true])
    (fun _ _ _ _ => rfl)).2 (fun _ n => by
      rw [Fintype.sum_unique, nm, sum_eq_single 0 (fun i _ q => by simp [q]) (by simp)]; simp [sg]) () s m c
  rw [bwd]; exact this
/-- over a finite field the last two stages are a bijection: a plane that they carry to x is the transform of x over 128 -/
theorem back_stages [Finite F] (x : N → F) (v : H → Fin 2 → Fin 8 → F) (e : ∀ s m c, bwd w v s c m = w ^ (8 * s.val) * x (ix s m c)) (h c s) :
    fwd w x h c s = 128 * v h c s := by
  have z : w ≠ 0 := fun e => by simp [e] at hw
  have n128 : (128 : F) ≠ 0 := by rw [show (128 : F) = 2 ^ 7 by norm_num]; exact pow_ne_zero _ two
  have i : (bwd w).Injective := Finite.injective_iff_surjective.2 fun g => by
    obtain ⟨y, hy⟩ : ∃ y : N → F, ∀ s m c, w ^ (8 * s.val) * y (ix s m c) = g s c m := by
      refine ⟨fun n => w⁻¹ ^ (8 * (n.val / 16)) * g ⟨n.val / 16, by have := n.val_lt; omega⟩ ⟨n.val % 2, by omega⟩ ⟨n.val % 16 / 2, by omega⟩, fun s m c => ?_⟩
      have q : (ix s m c).val = 2 * (8 * s.val + m.val) + c.val := ZMod.val_cast_of_lt (by omega)
      generalize ix s m c = n at q
      simp only [show n.val / 16 = s.val by omega, show n.val % 2 = c.val by omega, show n.val % 16 / 2 = m.val by omega]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ z, one_pow, one_mul]
    exact ⟨fun h c s => 128⁻¹ * fwd w y h c s, funext fun s => funext fun c => funext fun m => by rw [bwd_fwd hw two, hy]⟩
  have : v = fun h c s => 128⁻¹ * fwd w x h c s := i (funext fun s => funext fun c => funext fun m => by rw [bwd_fwd hw two, e])
  rw [this, ← mul_assoc, mul_inv_cancel₀ n128, one_mul]
end
def weWide : List ℤ := bin 8 ++ [32] ++ [-287]
theorem weWide_reach : Reach weWide (-287) 287 := ((bin_reach 8).snoc _ (by decide)).snoc _ (by decide)
/-- the planes for k 6, l 10, read by index -/
structure PlanesMany where
  r : Fin 10 → N → ℕ → Bool
  (t1 h e : Fin 6 → N → ℕ → Bool)
  u : Fin 10 → H → Fin 8 → Fin 2 → ℕ → Bool
  rh : Fin 10 → H → Fin 2 → Fin 8 → ℕ → Bool
  vh : Fin 6 → H → Fin 2 → Fin 8 → ℕ → Bool
  u' : Fin 6 → H → Fin 8 → Fin 2 → ℕ → Bool
theorem wMany : ((1753 : Fq) ^ 2) ^ 128 = -1 := by rw [← pow_mul]; exact psi
/-- rests in [0, M) exist iff the sum is at most Th -/
theorem qc_cap (a : ℕ → ℤ) (a0 : ∀ d, 0 ≤ a d) (n : ℕ) {Th M : ℤ} (h : Th < M) : (∃ P : ℕ → ℤ, P 0 = Th ∧
    ∀ d ≤ n, P (d + 1) = P d - a d ∧ 0 ≤ P (d + 1) ∧ P (d + 1) < M) ↔ ∑ d ∈ range (n + 1), a d ≤ Th := by
  refine ⟨fun ⟨P, p, q⟩ => ?_, fun l => ⟨fun d => Th - ∑ i ∈ range d, a i, by simp, fun d m => ⟨by simp only [sum_range_succ]; ring, ?_⟩⟩⟩
  · rw [sum_congr rfl (g := fun d => P d - P (d + 1)) fun d m => by rw [(q d (mem_range_succ_iff.1 m)).1]; ring, sum_range_sub']
    linarith [(q n le_rfl).2.1]
  · have := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.succ_le_succ m)) fun i _ _ => a0 i
    have := sum_nonneg (s := range (d + 1)) fun i _ => a0 i
    constructor <;> linarith
/-- the square of a digit sum as the rows state it: a form in xors of pairs of bits -/
def xsq (l : List ℤ) (b : ℕ → Bool) : ℤ := -∑ p' ∈ range l.length, ∑ p ∈ range p', l.getD p 0 * l.getD p' 0 * (b p ^^ b p').toInt
theorem xsq_eq {l} (h : ∑ p ∈ range l.length, l.getD p 0 = 0) (b) : xsq l b = wsum l b ^ 2 := by
  have : ∀ (a : ℕ → ℤ) n, (∑ p ∈ range n, a p * (b p).toInt) ^ 2 = (∑ p ∈ range n, a p) * (∑ p ∈ range n, a p * (b p).toInt) -
      ∑ p' ∈ range n, ∑ p ∈ range p', a p * a p' * (b p ^^ b p').toInt := fun a n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑ p ∈ range n, a p * a n * (b p ^^ b n).toInt = a n * (b n).toInt * ∑ p ∈ range n, a p +
          a n * (1 - 2 * (b n).toInt) * ∑ p ∈ range n, a p * (b p).toInt := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by cases b p <;> cases b n <;> simp <;> ring
      have s : (b n).toInt ^ 2 = (b n).toInt := by cases b n <;> rfl
      rw [sum_range_succ, sum_range_succ, sum_range_succ, e]; linear_combination ih + a n ^ 2 * s
  rw [wsum, this, h, xsq]; ring
def wrZero : List ℤ := bin 7 ++ [65] ++ [-192]
/-- digits of r in the capped link: eight polynomials on [-192, 192], two on [-287, 287] -/
def wrCap (j : Fin 10) : List ℤ := if j.val < 8 then wrZero else weWide
theorem wrZero_reach : Reach wrZero (-192) 192 := ((bin_reach 7).snoc _ (by decide)).snoc _ (by decide)
/-- The capped link. The last two polynomials of r pass through the last two stages, on their planes rh and u, and the third stage reads rh.
    grp cuts the coefficients of (r, e') into 128 groups; P holds the rests, unsigned on 27 bits. -/
structure StagesCap (A : Fin 6 → Fin 10 → N → Fq) (w : Fq) (B : PlanesMany) (cap : ℤ) (grp : (Fin 10 ⊕ Fin 6) × N → Fin 128) (P : ℕ → ℕ → Bool) : Prop where
  s1 : ∀ j : Fin 10, j.val < 8 → ∀ s m c, ∃ k, tsum (fun h : H => w ^ (8 * (2 * s.val + 1) * h.val)) wrZero (fun h => B.r j (ix h m c)) =
    wsum (bin 23) (B.u j s m c) + 8380417 * k
  s2 : ∀ j : Fin 10, j.val < 8 → ∀ h c s, ∃ k, tsum (fun m : Fin 8 => w ^ ((2 * h.val + 1 + 32 * s.val) * m.val)) (bin 23) (B.u j h · c) =
    wsum (bin 23) (B.rh j h c s) + 8380417 * k
  s3 : ∀ i h c s, ∃ k, tsum (fun p : Fin 10 × Fin 2 => tab3 w (A i p.1) h s c p.2 * if p.1.val < 8 then 1 else 128) (bin 23) (fun p => B.rh p.1 h p.2 s) =
    wsum (bin 23) (B.vh i h c s) + 8380417 * k
  s4 : ∀ i h m c, ∃ k, tsum (fun s : Fin 8 => w⁻¹ ^ (32 * s.val * m.val)) (bin 23) (B.vh i h c) = wsum (bin 23) (B.u' i h m c) + 8380417 * k
  s5 : ∀ i s m c, ∃ k, let o l b := tsum (fun _ : Unit => w ^ (8 * s.val)) l fun _ => b
    tsum (fun h : H => w⁻¹ ^ ((2 * h.val + 1) * m.val + 16 * h.val * s.val)) (bin 23) (B.u' i · m c) =
    o ((bin 14).map (512 * ·)) (B.t1 i (ix s m c)) + o ((bin 17).map (-64 * ·)) (B.h i (ix s m c)) + o weWide (B.e i (ix s m c)) + 8380417 * k
  r4 : ∀ j : Fin 10, ¬ j.val < 8 → ∀ h m c, ∃ k, tsum (fun s : Fin 8 => w⁻¹ ^ (32 * s.val * m.val)) (bin 23) (B.rh j h c) =
    wsum (bin 23) (B.u j h m c) + 8380417 * k
  r5 : ∀ j : Fin 10, ¬ j.val < 8 → ∀ s m c, ∃ k, tsum (fun h : H => w⁻¹ ^ ((2 * h.val + 1) * m.val + 16 * h.val * s.val)) (bin 23) (B.u j · m c) =
    tsum (fun _ : Unit => w ^ (8 * s.val)) weWide (fun _ => B.r j (ix s m c)) + 8380417 * k
  rest : ∀ d < 128, wsum (bin 27) (P d) + ∑ p with (grp p).val = d, p.1.elim (fun j => xsq (wrCap j) (B.r j p.2)) (fun i => xsq weWide (B.e i p.2)) =
    if d = 0 then cap else wsum (bin 27) (P (d - 1))
/-- The link with a norm cap. For any bits, 512 t1 + e' = 64 h + A r in R_q, with |r| <= 192 in eight polynomials and 287 in two, |e'| <= 287, and |(r, e')|^2 <= cap -/
theorem stages_linkCap {A w B cap grp P} (hw : w ^ 128 = -1) (c : cap < 2 ^ 27) (h : StagesCap A w B cap grp P) : let rd l (b : ℕ → Bool) : Fq := (wsum l b : ℤ)
    (∀ i n, 512 * rd (bin 14) (B.t1 i n) + rd weWide (B.e i n) = 64 * rd (bin 17) (B.h i n) + ∑ j, nm (A i j) (fun n => rd (wrCap j) (B.r j n)) n) ∧
    (∀ j n, |wsum (wrCap j) (B.r j n)| ≤ if j.val < 8 then 192 else 287) ∧ (∀ i n, |wsum weWide (B.e i n)| ≤ 287) ∧
    ∑ j, ∑ n, wsum (wrCap j) (B.r j n) ^ 2 + ∑ i, ∑ n, wsum weWide (B.e i n) ^ 2 ≤ cap := by
  have q : ∀ {a b k : ℤ}, a = b + 8380417 * k → (a : Fq) = b := fun e => by
    rw [e]; push_cast; rw [show (8380417 : Fq) = 0 from ZMod.natCast_self 8380417]; ring
  have := (split_sum_mod_q' hw (by decide) A (fun j n => (wsum (wrCap j) (B.r j n) : ℤ))
    (fun i n => (512 * wsum (bin 14) (B.t1 i n) + -64 * wsum (bin 17) (B.h i n) + wsum weWide (B.e i n) : ℤ)) _
    (fun j g c s => (if j.val < 8 then 1 else 128) * (wsum (bin 23) (B.rh j g c s) : ℤ)) _ _ (fun _ _ _ _ => rfl)
    (fun j g c s => by
      by_cases l : j.val < 8
      · have a := fun m => q (h.s1 j l g m c).choose_spec
        simp only [tsum_cast] at a
        simpa only [wrCap, if_pos l, one_mul, a, tsum_cast] using q (h.s2 j l g c s).choose_spec
      · have a := fun g m c => q (h.r4 j l g m c).choose_spec
        simp only [tsum_cast] at a
        simp only [wrCap, if_neg l]
        exact back_stages hw (by decide) (fun n => (wsum weWide (B.r j n) : ℤ)) (fun g c s => (wsum (bin 23) (B.rh j g c s) : ℤ)) (fun s m c => by
          simpa only [bwd, a, tsum_cast, Fintype.sum_unique] using q (h.r5 j l s m c).choose_spec) g c s)
    (fun j s m c => by simpa only [tsum_cast, mul_assoc] using q (h.s3 j s m c).choose_spec)
    (fun j s m c => by simpa only [tsum_cast] using q (h.s4 j s m c).choose_spec)).1 fun j s m c => by
      have := q (h.s5 j s m c).choose_spec
      simpa only [tsum_cast, Int.cast_add, wsum_map, Fintype.sum_unique, ← mul_add] using this
  refine ⟨fun i n => by simp only [← this i n]; push_cast; ring, fun j n => ?_, fun _ _ => abs_le.2 ((weWide_reach _).1 ⟨_, rfl⟩), ?_⟩
  · unfold wrCap; split
    exacts [abs_le.2 ((wrZero_reach _).1 ⟨_, rfl⟩), abs_le.2 ((weWide_reach _).1 ⟨_, rfl⟩)]
  have e := xsq_eq (l := weWide) (by decide)
  have r : ∀ j b, xsq (wrCap j) b = wsum (wrCap j) b ^ 2 := fun j => by
    unfold wrCap; split
    exacts [xsq_eq (by decide), e]
  have t := h.rest
  simp only [e, r] at t
  generalize ea : (fun p : (Fin 10 ⊕ Fin 6) × N => p.1.elim (fun j => wsum (wrCap j) (B.r j p.2) ^ 2) fun i => wsum weWide (B.e i p.2) ^ 2) = a at t
  have a0 : ∀ p, 0 ≤ a p := fun ⟨p, n⟩ => by rw [← ea]; cases p <;> exact sq_nonneg _
  have := (qc_cap (fun d => ∑ p with (grp p).val = d, a p) (fun _ => sum_nonneg fun p _ => a0 p) 127 c).1
    ⟨fun d => if d = 0 then cap else wsum (bin 27) (P (d - 1)), rfl, fun d l => by
      have := (bin_reach 27 _).1 ⟨P d, rfl⟩
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact ⟨eq_sub_of_add_eq (t d (by omega)), by omega, by omega⟩⟩
  rw [sum_fiberwise_of_maps_to (fun p _ => mem_range.2 (grp p).isLt), ← ea, Fintype.sum_prod_type, Fintype.sum_sum_type] at this
  exact this
/-- Conversely: bits for r, t1, h and e' that meet the equation and the cap extend to bits that meet the stages -/
theorem stagesCap_fill {A w cap} (grp) (hw : w ^ 128 = -1) (c : cap < 2 ^ 27) (r : Fin 10 → N → ℕ → Bool) (t1 h e : Fin 6 → N → ℕ → Bool)
    (eq : let rd l (b : ℕ → Bool) : Fq := (wsum l b : ℤ)
      ∀ i n, 512 * rd (bin 14) (t1 i n) + rd weWide (e i n) = 64 * rd (bin 17) (h i n) + ∑ j, nm (A i j) (fun n => rd (wrCap j) (r j n)) n)
    (cp : ∑ j, ∑ n, wsum (wrCap j) (r j n) ^ 2 + ∑ i, ∑ n, wsum weWide (e i n) ^ 2 ≤ cap) :
    ∃ u rh vh u' P, StagesCap A w ⟨r, t1, h, e, u, rh, vh, u'⟩ cap grp P := by
  choose b hb using res
  let x j n : Fq := (wsum (wrCap j) (r j n) : ℤ)
  let U j (s : H) (m : Fin 8) (c : Fin 2) := ∑ g : H, w ^ (8 * (2 * s.val + 1) * g.val) * x j (ix g m c)
  let R (j : Fin 10) g c s := (if j.val < 8 then 1 else 128⁻¹) * fwd w (x j) g c s
  let V i g c s := ∑ p : Fin 10 × Fin 2, tab3 w (A i p.1) g s c p.2 * fwd w (x p.1) g p.2 s
  let a (d : ℕ) : ℤ := ∑ p with (grp p).val = d, p.1.elim (fun j => xsq (wrCap j) (r j p.2)) fun i => xsq weWide (e i p.2)
  have sq : ∀ p : (Fin 10 ⊕ Fin 6) × N, p.1.elim (fun j => xsq (wrCap j) (r j p.2)) (fun i => xsq weWide (e i p.2)) =
      p.1.elim (fun j => wsum (wrCap j) (r j p.2) ^ 2) fun i => wsum weWide (e i p.2) ^ 2 := fun
    | (.inl j, _) => xsq_eq (by unfold wrCap; split <;> decide) _
    | (.inr _, _) => xsq_eq (by decide) _
  have a0 : ∀ d, 0 ≤ a d := fun d => sum_nonneg fun p _ => by rw [sq]; obtain ⟨_ | _, _⟩ := p <;> exact sq_nonneg _
  obtain ⟨Q, q0, q⟩ := (qc_cap a a0 127 c).2 (by
    rw [sum_fiberwise_of_maps_to (g := fun p => (grp p).val) fun p _ => mem_range.2 (grp p).2]
    simpa only [sq, Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using cp)
  choose! P hP using fun d (l : d ≤ 127) => (bin_reach 27 (Q (d + 1))).2 ⟨(q d l).2.1, by have := (q d l).2.2; omega⟩
  have n128 : (128 : Fq) * 128⁻¹ = 1 := mul_inv_cancel₀ (by decide)
  refine ⟨fun j s m c => b (if j.val < 8 then U j s m c else ∑ t : Fin 8, w⁻¹ ^ (32 * t.val * m.val) * R j s c t), fun j g c s => b (R j g c s),
    fun i g c s => b (V i g c s), fun i g m c => b (∑ s : Fin 8, w⁻¹ ^ (32 * s.val * m.val) * V i g c s), P,
    fun j l s m c => lift ?_, fun j l g c s => lift ?_, fun i g c s => lift ?_, fun i g m c => lift ?_, fun i s m c => lift ?_,
    fun j l g m c => lift ?_, fun j l s m c => lift ?_, fun d l => ?_⟩
  · simp only [tsum_cast, hb, if_pos l, U, x, wrCap]
  · simp only [tsum_cast, hb, if_pos l, R, one_mul, fwd, U]
  · simp only [tsum_cast, hb, V, R, mul_assoc]
    exact sum_congr rfl fun p _ => by split <;> simp [← mul_assoc, n128]
  · simp only [tsum_cast, hb]
  · have := (split_sum_mod_q' hw (by decide) A x (fun i n => (512 * wsum (bin 14) (t1 i n) + -64 * wsum (bin 17) (h i n) + wsum weWide (e i n) : ℤ)) U
      (fun j => fwd w (x j)) V _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).2
      (fun i n => by have := eq i n; push_cast; linear_combination this) i s m c
    simpa only [tsum_cast, hb, Int.cast_add, wsum_map, Fintype.sum_unique, ← mul_add] using this
  · simp only [tsum_cast, hb, if_neg l]
  · simpa only [tsum_cast, hb, if_neg l, R, bwd, Fintype.sum_unique, x, wrCap] using bwd_fwd hw (by decide) (x j) s m c
  · have := (q d (by omega)).1
    rw [hP d (by omega)]; split
    · next z => subst z; change _ + a 0 = _; omega
    · rw [hP _ (by omega), show d - 1 + 1 = d by omega]; change _ + a d = _; omega
end EitherOrderSigning.RingIntegerLemmas
#print axioms EitherOrderSigning.RingIntegerLemmas.stagesCap_fill
#print axioms EitherOrderSigning.RingIntegerLemmas.split_sum_mod_q'
#print axioms EitherOrderSigning.RingIntegerLemmas.stages_linkCap
#print axioms EitherOrderSigning.RingIntegerLemmas.qc_cap
