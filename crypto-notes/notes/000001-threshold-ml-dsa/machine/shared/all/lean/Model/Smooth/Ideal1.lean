import Model.Smooth.GS
import Model.Sign.Stock
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast

attribute [local irreducible] sumTo tsum th G exp ones

theorem ones_le' {n : Nat} {T : Nat → Nat} (h : ∀ i, i < n → T i < 2) : ones n T ≤ n := by
  induction n with
  | zero => rw [ones_zero]; omega
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [ones_succ]; omega

section roots
variable {F : Type} [Field F]

def pe (m : Nat) (a : Nat → F) (x : F) : F := sumTo m (fun i => a i * x ^ i)
def quot (r : F) (m : Nat) (a : Nat → F) : Nat → F := fun i => pe (m - i) (fun j => a (i + 1 + j)) r

theorem pe_zero (a : Nat → F) (x : F) : pe 0 a x = 0 := sumTo_zero _
theorem pe_succ (m : Nat) (a : Nat → F) (x : F) : pe (m + 1) a x = a 0 + x * pe m (fun i => a (i + 1)) x := by
  unfold pe
  rw [sumTo_succ', ← sumTo_mul_left, Semiring.pow_zero, Semiring.mul_one]
  congr 1
  exact sumTo_congr (fun i _ => by rw [Semiring.pow_succ]; grind)
theorem pe_congr {m : Nat} {a a' : Nat → F} (h : ∀ i, i < m → a i = a' i) (x : F) : pe m a x = pe m a' x :=
  sumTo_congr (fun i hi => by rw [h i hi])

theorem quot_zero (r : F) (m : Nat) (a : Nat → F) : quot r m a 0 = pe m (fun i => a (i + 1)) r :=
  pe_congr (fun i _ => by congr 1; omega) r
theorem quot_succ (r : F) (m : Nat) (a : Nat → F) (i : Nat) :
    quot r (m + 1) a (i + 1) = quot r m (fun j => a (j + 1)) i := by
  unfold quot
  rw [show m + 1 - (i + 1) = m - i by omega]
  exact pe_congr (fun j _ => by congr 1; omega) r

theorem pe_div (r x : F) (m : Nat) (a : Nat → F) :
    pe (m + 1) a x = pe (m + 1) a r + (x - r) * pe m (quot r m a) x := by
  induction m generalizing a with
  | zero => rw [pe_succ, pe_succ, pe_zero, pe_zero, pe_zero]; grind
  | succ m ih =>
    have h := ih (fun i => a (i + 1))
    rw [pe_succ (m + 1) a x, pe_succ (m + 1) a r, pe_succ m (quot r (m + 1) a) x, quot_zero,
      pe_congr (fun i _ => quot_succ r m a i) x, h]
    grind

theorem zero_of_quot (r : F) (m : Nat) (a : Nat → F) (hq : ∀ i, i < m → quot r m a i = 0)
    (h : pe (m + 1) a r = 0) : ∀ i, i < m + 1 → a i = 0 := by
  induction m generalizing a with
  | zero =>
    intro i hi
    rw [pe_succ, pe_zero] at h
    rw [show i = 0 by omega]; grind
  | succ m ih =>
    have h0 := hq 0 (by omega)
    rw [quot_zero] at h0
    have h1 := ih (fun j => a (j + 1)) (fun i hi => by rw [← quot_succ]; exact hq _ (by omega)) h0
    rw [pe_succ, h0] at h
    intro i hi
    cases i with
    | zero => grind
    | succ i => exact h1 i (by omega)

theorem zero_of_roots (ψ : Nat → F) (n : Nat) (hψ : ∀ k l, k < l → l < n → ψ k ≠ ψ l) (T : Nat → Nat)
    (hT : ∀ i, i < n → T i < 2) (a : Nat → F) (h : ∀ k, k < n → T k = 1 → pe (ones n T) a (ψ k) = 0) :
    ∀ i, i < ones n T → a i = 0 := by
  induction n generalizing a with
  | zero => intro i hi; rw [ones_zero] at hi; omega
  | succ n ih =>
    have ih' := ih (fun k l a b => hψ k l a (by omega)) (fun i hi => hT i (by omega))
    have t := hT n (by omega)
    rw [ones_succ] at h ⊢
    by_cases e : T n = 1
    · rw [e] at h ⊢
      have r0 := h n (by omega) e
      refine zero_of_quot (ψ n) _ a (ih' _ (fun k hk tk => ?_)) r0
      have h1 := h k (by omega) tk
      rw [pe_div (ψ n), r0] at h1
      have ne := hψ k n hk (by omega)
      have i1 := Field.mul_inv_cancel (a := ψ k - ψ n) (by grind)
      generalize pe (ones n T) (quot (ψ n) (ones n T) a) (ψ k) = w at *
      generalize (ψ k - ψ n)⁻¹ = j at *
      generalize ψ k - ψ n = d at *
      have : w = (d * j) * w := by rw [i1]; grind
      have h2 : d * w = 0 := by grind
      rw [this, show d * j * w = j * (d * w) by grind, h2]; grind
    · rw [show T n = 0 by omega, Nat.add_zero] at h ⊢
      exact ih' a (fun k hk tk => h k (by omega) tk)
end roots

theorem zeta_ord (m : Nat) (h0 : 0 < m) (h1 : m < 256) : Stock.ζ ^ (2 * m) ≠ 1 := by
  have all : ∀ m, m < 256 → 0 < m → (ZP.ofNat (powMod (ZP.val Stock.ζ) (2 * m) 8380417) : Fq) ≠ 1 := by decide +kernel
  rw [ZP.pow_eq_powMod]; exact all m h1 h0

theorem roots_ne (k l : Nat) (h : k < l) (hl : l < 256) : Stock.ζ ^ (2 * k + 1) ≠ Stock.ζ ^ (2 * l + 1) := by
  intro e
  have r := NP.slot_root Stock.ζ_pow_256 k
  have ne : Stock.ζ ^ (2 * k + 1) ≠ 0 := by
    intro z
    rw [z, show 256 = 255 + 1 from rfl, Semiring.pow_succ, Semiring.mul_zero] at r
    exact absurd r (by decide)
  apply zeta_ord (l - k) (by omega) (by omega)
  rw [show 2 * l + 1 = 2 * k + 1 + 2 * (l - k) by omega, Semiring.pow_add _ (2 * k + 1) (2 * (l - k))] at e
  have i1 := Field.mul_inv_cancel ne
  generalize Stock.ζ ^ (2 * (l - k)) = u at *
  generalize (Stock.ζ ^ (2 * k + 1))⁻¹ = j at *
  generalize Stock.ζ ^ (2 * k + 1) = w at *
  calc u = (w * j) * u := by rw [i1, Semiring.one_mul]
    _ = j * (w * u) := by grind
    _ = j * w := by rw [← e]
    _ = 1 := by rw [CommSemiring.mul_comm, i1]

theorem count_lt' (N : Nat) : HasSum (fun i : Nat => i < N) (fun _ => (1 : ℝ)) (N : ℝ) := by
  have h := hasSum_range N (f := fun _ => (1 : ℝ)) (fun _ _ => by grind)
  rwa [sumTo_const, Semiring.mul_one] at h

theorem count_box (N n : Nat) :
    HasSum (fun u : Nat → Nat => Supp n u ∧ ∀ i, i < n → u i < N) (fun _ => (1 : ℝ)) ((N : ℝ) ^ n) := by
  have h := hasSum_prodTo (α := Nat) n (S := fun _ i => i < N) (f := fun _ _ => (1 : ℝ)) (s := fun _ => (N : ℝ))
    (fun _ _ => count_lt' N)
  rw [prodTo_const n (N : ℝ)] at h
  exact h.congr (fun _ => Iff.rfl) (fun _ _ => prodTo_one n)

theorem count_Fq : HasSum All (fun _ : Fq => (1 : ℝ)) (𝐪ₙ : ℝ) :=
  (hasSum_bij (S := All) (T := fun i : Nat => i < 𝐪ₙ) (f := fun _ : Fq => (1 : ℝ)) (fun i => ZP.ofNat i)
    (fun _ _ => trivial)
    (fun a b ha hb e => by
      have := congrArg ZP.val e
      rwa [ZP.val_ofNat, ZP.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    (fun a _ => ⟨a.val, a.val_lt, ZP.ofNat_val a⟩)).1 (count_lt' _)

theorem prod_ones (c : ℝ) (n : Nat) (T : Nat → Nat) (hT : ∀ i, i < n → T i < 2) :
    prodTo n (fun k => if T k = 1 then c else 1) = c ^ ones n T := by
  induction n with
  | zero => rw [ones_zero, Semiring.pow_zero]; rfl
  | succ n ih =>
    have t := hT n (by omega)
    rw [prodTo_succ, ih (fun i hi => hT i (by omega)), ones_succ]
    by_cases e : T n = 1
    · rw [if_pos e, e, Semiring.pow_succ]
    · rw [if_neg e, show T n = 0 by omega, Nat.add_zero, Semiring.mul_one]

theorem count_on (T : Nat → Nat) (hT : ∀ i, i < 256 → T i < 2) :
    HasSum (fun w : Nat → Fq => Supp 256 w ∧ ∀ k, k < 256 → (T k = 1 ∨ w k = 0)) (fun _ => (1 : ℝ))
      ((𝐪ₙ : ℝ) ^ ones 256 T) := by
  have h := hasSum_prodTo (α := Fq) 256 (S := fun k a => T k = 1 ∨ a = 0) (f := fun _ _ => (1 : ℝ))
    (s := fun k => if T k = 1 then (𝐪ₙ : ℝ) else 1) (fun k _ => by
      by_cases e : T k = 1
      · rw [if_pos e]
        exact count_Fq.congr (fun _ => ⟨fun _ => Or.inl e, fun _ => trivial⟩) (fun _ _ => rfl)
      · rw [if_neg e]
        exact (hasSum_single (f := fun _ : Fq => (1 : ℝ)) 0 (by grind)).congr
          (fun _ => ⟨fun h => Or.inr h, fun h => h.resolve_left e⟩) (fun _ _ => rfl))
  rw [prod_ones _ _ _ hT] at h
  exact h.congr (fun _ => Iff.rfl) (fun _ _ => prodTo_one 256)

def boxOf (b : Nat) (y : Int) : Int := (y + (b : Int) / 2) / (b : Int)
def kOf (j : Int) : Int := if 1 ≤ j then j else j + 1
noncomputable def boxW (s : ℝ) (j : Int) : ℝ := if j = 0 then 1 else rho s ((kOf j : ℝ) - 1 / 2)

theorem boxOf_spec {b : Nat} (hb : 0 < b) (y : Int) :
    boxOf b y * b ≤ y + (b : Int) / 2 ∧ y + (b : Int) / 2 < boxOf b y * b + b := by
  unfold boxOf
  have h1 := Int.ediv_mul_add_emod (y + (b : Int) / 2) (b : Int)
  have h2 := Int.emod_nonneg (y + (b : Int) / 2) (b := (b : Int)) (by omega)
  have h3 := Int.emod_lt_of_pos (y + (b : Int) / 2) (b := (b : Int)) (by omega)
  omega

theorem boxW_nonneg (s : ℝ) (j : Int) : 0 ≤ boxW s j := by
  unfold boxW; split
  · grind
  · exact Std.le_of_lt (rho_pos _ _)

theorem boxW_sum {s : ℝ} (hs : 0 < s) : SumLe All (boxW s) (1 + th s (1 / 2)) := by
  have h1 : SumLe (fun j : Int => j = 0) (boxW s) 1 := by
    have := (hasSum_single (f := boxW s) 0 (boxW_nonneg s 0)).ub
    rwa [show boxW s 0 = 1 from if_pos rfl] at this
  have h2 : SumLe (fun j : Int => j ≠ 0) (boxW s) (th s (1 / 2)) :=
    ((th_hasSum hs (1 / 2)).ub.inj (T := fun j : Int => j ≠ 0) kOf (fun _ _ => trivial) (fun a a' ha ha' e => by
      unfold kOf at e; split at e <;> split at e <;> omega)).mono (fun _ h => h)
      (fun j hj => by unfold boxW; rw [if_neg hj]; exact Std.le_refl _)
  exact h1.union h2 (fun j _ => by by_cases e : j = 0; exact Or.inl e; exact Or.inr e)

theorem sq_le_sq_int {a y : Int} (h : (0 ≤ a ∧ a ≤ y) ∨ (y ≤ a ∧ a ≤ 0)) : a * a ≤ y * y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Int.mul_le_mul h1 h1 h0 (by omega)
  · have := Int.mul_le_mul (a := -a) (b := -a) (c := -y) (d := -y) (by omega) (by omega) (by omega) (by omega)
    rwa [Int.neg_mul_neg, Int.neg_mul_neg] at this

theorem int_pow_le {a b : Int} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : 0 ≤ a ^ n ∧ a ^ n ≤ b ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, Int.pow_zero]; omega
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact ⟨Int.mul_nonneg ih.1 h0, Int.mul_le_mul ih.2 h h0 (by omega)⟩

theorem rho_le_boxW {t : ℝ} (ht : 0 < t) {b : Nat} (hb : 0 < b) (y : Int) :
    rho t ((y : ℝ) - 0) ≤ boxW (t / ((b : ℝ) * (b : ℝ))) (boxOf b y) := by
  unfold boxW
  split
  · exact rho_le_one ht _
  · next hj =>
    have bp := Noise.cast_pos (K := ℝ) hb
    have bb := Noise.mul_pos' bp bp
    have sp := div_pos' ht bb
    have e : (b : ℝ) * b * (t / ((b : ℝ) * (b : ℝ))) = t := by
      have := Field.mul_inv_cancel (a := (b : ℝ) * b) (by grind)
      rw [Field.div_eq_mul_inv]
      generalize ((b : ℝ) * b)⁻¹ = j at *
      generalize (b : ℝ) * b = w at *
      grind
    rw [← rho_scale (h := (b : ℝ)) (by grind) sp, e]
    apply rho_anti ht
    have sp2 := boxOf_spec hb y
    have key : ((b : Int) * (2 * kOf (boxOf b y) - 1)) * ((b : Int) * (2 * kOf (boxOf b y) - 1)) ≤ (2 * y) * (2 * y) := by
      apply sq_le_sq_int
      unfold kOf
      generalize boxOf b y = j at *
      split
      · next h1 =>
        have p := Int.mul_le_mul_of_nonneg_right (c := (b : Int)) h1 (by omega)
        have e1 : (b : Int) * (2 * j - 1) = 2 * (j * b) - b := by grind
        rw [e1]; left; omega
      · next h1 =>
        have p := Int.mul_le_mul_of_nonneg_right (a := j) (b := -1) (c := (b : Int)) (by omega) (by omega)
        have e1 : (b : Int) * (2 * (j + 1) - 1) = 2 * (j * b) + b := by grind
        rw [e1]; right; omega
    have k2 := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) _ (Int.sub_nonneg_of_le key)
    simp only [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_one] at k2
    rw [show ((2 : Int) : ℝ) = 2 from Ring.intCast_ofNat 2] at k2
    generalize ((kOf (boxOf b y) : Int) : ℝ) = k at *
    generalize (y : ℝ) = Y at *
    generalize (b : ℝ) = B at *
    grind

end Sm
