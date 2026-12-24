import Model.Sign.Nega
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace RingAux
open NP

def π : NP Int := 1 - X

theorem geom (n : Nat) : π * sumTo n (fun i => (X : NP Int) ^ i) = 1 - X ^ n := by
  induction n with
  | zero => rw [sumTo_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [sumTo_succ, Semiring.pow_succ, Semiring.left_distrib, ih]; unfold π; grind

theorem two_eq : ∃ W : NP Int, π * W = 2 := ⟨_, by rw [geom, X_pow_256]; grind⟩

theorem two_mul_f (x : NP Int) (k : Int) : (2 * x).f k = 2 * x.f k := C_mul_f 2 x k

theorem div_rem (x : NP Int) : ∃ (z : NP Int) (s : Int), x = π * z + C s := by
  have key : ∀ n : Nat, ∃ (z : NP Int) (s : Int), sumTo n (fun i => C (x.coeff i) * X ^ i) = π * z + C s := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, by rw [sumTo_zero]; show (0 : NP Int) = π * 0 + 0; grind⟩
    | succ n ih =>
      obtain ⟨z, s, h⟩ := ih
      refine ⟨z - C (x.coeff n) * sumTo n (fun i => X ^ i), s + x.coeff n, ?_⟩
      have g := geom n
      rw [sumTo_succ, h, C_add]
      generalize sumTo n (fun i => (X : NP Int) ^ i) = W at *
      generalize (X : NP Int) ^ n = Y at *
      generalize (C (x.coeff n) : NP Int) = c at *
      grind
  obtain ⟨z, s, h⟩ := key 256
  exact ⟨z, s, (expand x).trans h⟩

theorem split (x : NP Int) : (∃ z, x = π * z) ∨ ∃ z, x = 1 + π * z := by
  obtain ⟨z, s, h⟩ := div_rem x
  obtain ⟨W, hW⟩ := two_eq
  have c2 : ∀ k : Int, (C (2 * k) : NP Int) = 2 * C k := fun k => C_mul 2 k
  rcases (by omega : s = 2 * (s / 2) ∨ s = 1 + 2 * (s / 2)) with e | e
  · refine Or.inl ⟨z + W * C (s / 2), ?_⟩
    rw [e, c2] at h; grind
  · refine Or.inr ⟨z + W * C (s / 2), ?_⟩
    rw [e, C_add, c2, ← one_eq] at h; grind

theorem pow_two_pow (k : Nat) : ∃ u : NP Int, π ^ (2 ^ k) = 1 + X ^ (2 ^ k) + 2 * u := by
  induction k with
  | zero => exact ⟨-X, by rw [Nat.pow_zero, Semiring.pow_one, Semiring.pow_one]; unfold π; grind⟩
  | succ k ih =>
    obtain ⟨u, h⟩ := ih
    refine ⟨X ^ (2 ^ k) + 2 * u * (1 + X ^ (2 ^ k)) + 2 * u * u, ?_⟩
    rw [Nat.pow_succ, Nat.mul_two, Semiring.pow_add, Semiring.pow_add, h]
    generalize (X : NP Int) ^ (2 ^ k) = Z
    grind

theorem pow_256 : ∃ u : NP Int, π ^ 256 = 2 * u := by
  obtain ⟨u, h⟩ := pow_two_pow 8
  rw [show 2 ^ 8 = 256 from rfl, X_pow_256] at h
  exact ⟨u, by rw [h]; grind⟩

def Reg (c : NP Int) : Prop := ∀ y, c * y = 0 → y = 0

theorem Reg.mul {c d : NP Int} (hc : Reg c) (hd : Reg d) : Reg (c * d) := fun y h =>
  hd y (hc _ (by rw [← Semiring.mul_assoc]; exact h))

theorem reg_two : Reg 2 := fun y h => ext' (fun k => by
  have := congrArg (fun a => a.f k) h
  simp only [two_mul_f, zero_f] at this
  rw [zero_f]; omega)

theorem reg_pi : Reg π := fun y h => by
  obtain ⟨W, hW⟩ := two_eq
  exact reg_two y (by rw [← hW]; grind)

theorem reg_pow (i : Nat) : Reg (π ^ i) := by
  induction i with
  | zero => intro y h; rwa [Semiring.pow_zero, Semiring.one_mul] at h
  | succ i ih => rw [Semiring.pow_succ]; exact ih.mul reg_pi

theorem odd_ne_zero (z : NP Int) : 1 + π * z ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := pow_256
  have a : π * -z = 1 := by grind
  have b : (π * -z) ^ 256 = 1 := by rw [a, Semiring.one_pow]
  rw [CommSemiring.mul_pow, hu, Semiring.mul_assoc] at b
  have c := congrArg (fun a => a.f 0) b
  simp only [two_mul_f] at c
  have d : (1 : NP Int).f 0 = 1 := rfl
  omega

def Fact (x : NP Int) : Prop := ∃ c z, Reg c ∧ x = c * (1 + π * z)

theorem descend (x : NP Int) (n : Nat) : Fact x ∨ ∃ y, x = π ^ n * y := by
  induction n with
  | zero => exact Or.inr ⟨x, by rw [Semiring.pow_zero, Semiring.one_mul]⟩
  | succ n ih =>
    rcases ih with h | ⟨y, h⟩
    · exact Or.inl h
    · rcases split y with ⟨z, e⟩ | ⟨z, e⟩
      · exact Or.inr ⟨z, by rw [h, e, Semiring.pow_succ, Semiring.mul_assoc]⟩
      · exact Or.inl ⟨_, z, reg_pow n, by rw [h, e]⟩

theorem fact_of (n : Nat) : ∀ (x : NP Int) (k : Int), x.f k ≠ 0 → (x.f k).natAbs ≤ n → Fact x := by
  induction n with
  | zero => intro x k h1 h2; omega
  | succ n ih =>
    intro x k h1 h2
    rcases descend x 256 with h | ⟨y, h⟩
    · exact h
    · obtain ⟨u, hu⟩ := pow_256
      rw [hu, Semiring.mul_assoc] at h
      have e : x.f k = 2 * (u * y).f k := by rw [h, two_mul_f]
      obtain ⟨c, z, hc, hz⟩ := ih (u * y) k (by omega) (by omega)
      exact ⟨2 * c, z, reg_two.mul hc, by rw [h, hz, Semiring.mul_assoc]⟩

theorem exists_coeff {x : NP Int} (hx : x ≠ 0) : ∃ k, x.f k ≠ 0 :=
  Classical.byContradiction fun h => hx (ext' fun k => by
    rw [zero_f]; exact Classical.byContradiction fun c => h ⟨k, c⟩)

theorem fact {x : NP Int} (hx : x ≠ 0) : Fact x :=
  let ⟨k, hk⟩ := exists_coeff hx
  fact_of _ x k hk (Nat.le_refl _)

theorem domain (x y : NP Int) (h : x * y = 0) : x = 0 ∨ y = 0 :=
  Classical.byContradiction fun c => by
    obtain ⟨a, z, ha, hz⟩ := fact (x := x) (fun e => c (Or.inl e))
    obtain ⟨b, w, hb, hw⟩ := fact (x := y) (fun e => c (Or.inr e))
    refine odd_ne_zero (z + w + π * z * w) (ha.mul hb _ ?_)
    rw [hz, hw] at h
    grind

def Sup (P : Int → Prop) (x : NP Int) : Prop := ∀ k, ¬ P k → x.f k = 0

theorem sup_sq {P Q : Int → Prop} {a : NP Int} (ha : Sup P a) (h : ∀ i k, P i → P (k - i) → Q k) : Sup Q (a * a) :=
  fun k hk => by
    rw [mul_f]
    apply sumTo_eq_zero
    intro i _
    by_cases c : P i
    · rw [ha (k - i) (fun d => hk (h _ _ c d)), Int.mul_zero]
    · rw [ha _ c, Int.zero_mul]

def Multiple (P : Int → Prop) (x : NP Int) : Prop := ∃ y, x * y ≠ 0 ∧ Sup P (x * y)

theorem step {P Q : Int → Prop} [DecidablePred Q] {x : NP Int} (h256 : ∀ k, Q (k + 256) ↔ Q k)
    (hA : ∀ i k, Q i → Q (k - i) → Q k) (hB : ∀ i k, P i ∧ ¬ Q i → P (k - i) ∧ ¬ Q (k - i) → Q k)
    (h : Multiple P x) : Multiple Q x := by
  obtain ⟨y, h0, hs⟩ := h
  generalize hv : x * y = v at h0 hs
  let a : NP Int := ⟨fun k => if Q k then v.f k else 0, fun k => by
    by_cases c : Q k
    · rw [if_pos ((h256 k).2 c), if_pos c, v.anti]
    · rw [if_neg (fun d => c ((h256 k).1 d)), if_neg c]; rfl⟩
  have af : ∀ k, a.f k = if Q k then v.f k else 0 := fun _ => rfl
  have sa : Sup Q a := fun k hk => by rw [af, if_neg hk]
  have sb : Sup (fun k => P k ∧ ¬ Q k) (v - a) := fun k hk => by
    rw [sub_f, af]
    by_cases c : Q k
    · rw [if_pos c]; omega
    · rw [if_neg c, hs k (fun d => hk ⟨d, c⟩)]; rfl
  have ne : a - (v - a) ≠ 0 := fun e => by
    obtain ⟨k, hk⟩ := exists_coeff h0
    have := congrArg (fun t => t.f k) e
    simp only [sub_f, zero_f, af] at this
    split at this <;> omega
  have e : x * (y * (a - (v - a))) = a * a - (v - a) * (v - a) := by
    rw [← Semiring.mul_assoc, hv]; generalize a = a; grind
  refine ⟨y * (a - (v - a)), fun c => ?_, fun k hk => ?_⟩
  · rw [← Semiring.mul_assoc, hv] at c
    exact (domain _ _ c).elim h0 ne
  · rw [e, sub_f, sup_sq sa hA k hk, sup_sq sb hB k hk]; rfl

end RingAux
open RingAux

theorem NP_domain (x y : NP Int) (h : x * y = 0) : x = 0 ∨ y = 0 := domain x y h

theorem exists_norm (x : NP Int) (hx : x ≠ 0) : ∃ (y : NP Int) (N : Int), N ≠ 0 ∧ x * y = NP.C N := by
  have h0 : Multiple (fun k => k % 1 = 0) x :=
    ⟨1, by rwa [Semiring.mul_one], fun k hk => absurd (by omega) hk⟩
  have h1 := step (Q := fun k => k % 2 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h0
  have h2 := step (Q := fun k => k % 4 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h1
  have h3 := step (Q := fun k => k % 8 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h2
  have h4 := step (Q := fun k => k % 16 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h3
  have h5 := step (Q := fun k => k % 32 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h4
  have h6 := step (Q := fun k => k % 64 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h5
  have h7 := step (Q := fun k => k % 128 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h6
  obtain ⟨y, ne, hs⟩ :=
    step (Q := fun k => k % 256 = 0) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h7
  have e : x * y = NP.C ((x * y).f 0) := NP.ext_coeff (fun i hi => by
    show (x * y).f i = (x * y).f 0 * NP.delta i
    by_cases c : i = 0
    · subst c
      show (x * y).f 0 = (x * y).f 0 * 1
      omega
    · have d : (NP.delta (i : Int) : Int) = 0 := by unfold NP.delta; rw [if_neg (by omega), if_neg (by omega)]
      rw [d, hs i (by omega), Int.mul_zero])
  refine ⟨y, _, fun c => ne ?_, e⟩
  rw [e, c]; rfl

end Sm
