import Model.Smooth.Vec
import Model.Sign.RealShift
import Model.Sign.NonceAvg
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def Ev (P : Nat → Prop) : Prop := ∃ N0, ∀ N, N0 ≤ N → P N

theorem Ev.mono {P Q : Nat → Prop} (h : Ev P) (hPQ : ∀ N, P N → Q N) : Ev Q := by
  obtain ⟨N0, h⟩ := h; exact ⟨N0, fun N hN => hPQ N (h N hN)⟩
theorem Ev.and {P Q : Nat → Prop} (h : Ev P) (k : Ev Q) : Ev (fun N => P N ∧ Q N) := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  exact ⟨a + b, fun N hN => ⟨h N (by omega), k N (by omega)⟩⟩
theorem ev_of_forall {P : Nat → Prop} (h : ∀ N, P N) : Ev P := ⟨0, fun N _ => h N⟩
theorem Ev.exists {P : Nat → Prop} (h : Ev P) : ∃ N, P N := by
  obtain ⟨a, h⟩ := h; exact ⟨a, h a (Nat.le_refl a)⟩
theorem ev_forall_lt (n : Nat) {P : Nat → Nat → Prop} (h : ∀ i, i < n → Ev (P i)) : Ev (fun N => ∀ i, i < n → P i N) := by
  induction n with
  | zero => exact ev_of_forall (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
  | succ n ih =>
    refine ((ih (fun i hi => h i (by omega))).and (h n (by omega))).mono (fun N hN i hi => ?_)
    by_cases e : i = n
    · rw [e]; exact hN.2
    · exact hN.1 i (by omega)
theorem ev_forall_int (C : Nat) {P : Int → Nat → Prop} (h : ∀ a : Int, a.natAbs ≤ C → Ev (P a)) :
    Ev (fun N => ∀ a : Int, a.natAbs ≤ C → P a N) := by
  refine (ev_forall_lt (2 * C + 1) (P := fun i => P ((i : Int) - C)) (fun i hi => h _ (by omega))).mono
    (fun N hN a ha => ?_)
  have := hN (a + C).toNat (by omega)
  rwa [show (((a + C).toNat : Nat) : Int) - C = a by omega] at this
def Bdd (n C : Nat) (ν : Nat → Int) : Prop := Supp n ν ∧ ∀ i, (ν i).natAbs ≤ C
theorem ev_forall_vec (n C : Nat) {P : (Nat → Int) → Nat → Prop} (h : ∀ ν, Bdd n C ν → Ev (P ν)) :
    Ev (fun N => ∀ ν, Bdd n C ν → P ν N) := by
  induction n generalizing P with
  | zero =>
    refine (h (fun _ => 0) ⟨fun _ _ => rfl, fun _ => Nat.zero_le _⟩).mono (fun N hN ν hν => ?_)
    rwa [show ν = fun _ => 0 from funext (fun i => hν.1 i (Nat.zero_le _))]
  | succ n ih =>
    have key := ih (P := fun ν N => ∀ a : Int, a.natAbs ≤ C → P (upd ν n a) N) (fun ν hν =>
      ev_forall_int C (fun a ha => h _ ⟨fun i hi => by rw [upd_ne _ _ (by omega)]; exact hν.1 i (by omega), fun i => by
        by_cases e : i = n
        · rw [e, upd_self]; exact ha
        · rw [upd_ne _ _ e]; exact hν.2 i⟩))
    refine key.mono (fun N hN ν hν => ?_)
    have := hN (upd ν n 0) ⟨fun i hi => by
      by_cases e : i = n
      · rw [e, upd_self]
      · rw [upd_ne _ _ e]; exact hν.1 i (by omega), fun i => by
      by_cases e : i = n
      · rw [e, upd_self]; exact Nat.zero_le _
      · rw [upd_ne _ _ e]; exact hν.2 i⟩ (ν n) (hν.2 n)
    rwa [upd_upd] at this
theorem ev_forall_pat (m : Nat) {P : (Nat → Bool) → Nat → Prop} (h : ∀ b, (∀ j, m ≤ j → b j = false) → Ev (P b)) :
    Ev (fun N => ∀ b, (∀ j, m ≤ j → b j = false) → P b N) := by
  induction m generalizing P with
  | zero =>
    refine (h (fun _ => false) (fun _ _ => rfl)).mono (fun N hN b hb => ?_)
    rwa [show b = fun _ => false from funext (fun i => hb i (Nat.zero_le _))]
  | succ m ih =>
    have ok : ∀ (b : Nat → Bool) (x : Bool), (∀ j, m ≤ j → b j = false) → ∀ j, m + 1 ≤ j → upd b m x j = false :=
      fun b x hb j hj => by rw [upd_ne _ _ (by omega)]; exact hb j (by omega)
    have key := ih (P := fun b N => P (upd b m false) N ∧ P (upd b m true) N)
      (fun b hb => (h _ (ok b false hb)).and (h _ (ok b true hb)))
    refine key.mono (fun N hN b hb => ?_)
    have := hN (upd b m false) (fun j hj => by
      by_cases e : j = m
      · rw [e, upd_self]
      · rw [upd_ne _ _ e]; exact hb j (by omega))
    have e := upd_upd b m false
    cases hbm : b m with
    | false => rw [hbm] at e; rw [← e]; exact this.1
    | true => rw [hbm] at e; rw [← e]; exact this.2

theorem lim_congr {x x' : Nat → ℝ} {y : ℝ} (h : IsLim x y) (e : Ev (fun N => x N = x' N)) : IsLim x' y := fun ε hε => by
  obtain ⟨a, ha⟩ := h ε hε; obtain ⟨b, hb⟩ := e
  exact ⟨a + b, fun n hn => by rw [← hb n (by omega)]; exact ha n (by omega)⟩
theorem lim_ev_le {x : Nat → ℝ} {y c : ℝ} (h : IsLim x y) (hc : y < c) : Ev (fun N => x N ≤ c) := by
  obtain ⟨a, ha⟩ := h (c - y) (by grind)
  exact ⟨a, fun n hn => by have := ha n hn; grind⟩
theorem lim_ev_ge {x : Nat → ℝ} {y c : ℝ} (h : IsLim x y) (hc : c < y) : Ev (fun N => c ≤ x N) := by
  obtain ⟨a, ha⟩ := h (y - c) (by grind)
  exact ⟨a, fun n hn => by have := ha n hn; grind⟩
theorem lim_ge_of_ev {x : Nat → ℝ} {y c : ℝ} (h : IsLim x y) (hc : Ev (fun N => c ≤ x N)) : c ≤ y := by
  obtain ⟨a, ha⟩ := hc; exact h.ge a ha
theorem lim_of_ev {x : Nat → ℝ} {y : ℝ} (h : ∀ ε : ℝ, 0 < ε → Ev (fun N => x N - y ≤ ε ∧ y - x N ≤ ε)) : IsLim x y := h
theorem lim_sub {x x' : Nat → ℝ} {y y' : ℝ} (h : IsLim x y) (h' : IsLim x' y') :
    IsLim (fun n => x n - x' n) (y - y') := by
  have := Sm.IsLim.add h (Sm.IsLim.smul (-1) h')
  rw [show y - y' = y + -1 * y' by grind]
  exact lim_congr this (ev_of_forall (fun n => by grind))

namespace BasicAux
theorem inv_pos_lim {x : Nat → ℝ} {y : ℝ} (h : IsLim x y) (hy : 0 < y) : IsLim (fun n => (x n)⁻¹) y⁻¹ := fun ε hε => by
  have iy := Noise.inv_pos' hy
  have my := Field.mul_inv_cancel (a := y) (by grind)
  have hδ : 0 < ε * (y * y) / 2 := by have := mul_pos' hε (mul_pos' hy hy); grind
  obtain ⟨a, ha⟩ := h (y / 2) (by grind)
  obtain ⟨b, hb⟩ := h _ hδ
  refine ⟨a + b, fun n hn => ?_⟩
  have c1 := ha n (by omega)
  have c2 := hb n (by omega)
  have xp : 0 < x n := by grind
  have ix := Noise.inv_pos' xp
  have mx := Field.mul_inv_cancel (a := x n) (by grind)
  have i2 : (x n)⁻¹ ≤ 2 * y⁻¹ := by
    have := mul_le_left (c := (x n)⁻¹ * y⁻¹) (Std.le_of_lt (mul_pos' ix iy)) (show y ≤ 2 * x n by grind)
    generalize (x n)⁻¹ = u at *
    generalize y⁻¹ = j at *
    have e1 : u * j * y = u * (y * j) := by grind
    have e2 : u * j * (2 * x n) = 2 * j * (x n * u) := by grind
    rw [e1, e2, my, mx] at this; grind
  show (x n)⁻¹ - y⁻¹ ≤ ε ∧ y⁻¹ - (x n)⁻¹ ≤ ε
  have e : (x n)⁻¹ - y⁻¹ = (y - x n) * ((x n)⁻¹ * y⁻¹) := by
    generalize (x n)⁻¹ = u at *
    generalize y⁻¹ = j at *
    have e1 : (y - x n) * (u * j) = u * (y * j) - j * (x n * u) := by grind
    rw [e1, my, mx]; grind
  have w : (x n)⁻¹ * y⁻¹ ≤ 2 * y⁻¹ * y⁻¹ := mul_le_right (Std.le_of_lt iy) i2
  have w0 := mul_pos' ix iy
  have p1 := mul_le_of_abs (x := y - x n) (y := (x n)⁻¹ * y⁻¹) (a := ε * (y * y) / 2) (b := 2 * y⁻¹ * y⁻¹)
    (by grind) c2.2 (by grind) w
  have p2 := mul_le_of_abs (x := x n - y) (y := (x n)⁻¹ * y⁻¹) (a := ε * (y * y) / 2) (b := 2 * y⁻¹ * y⁻¹)
    (by grind) c2.1 (by grind) w
  have e3 : ε * (y * y) / 2 * (2 * y⁻¹ * y⁻¹) = ε * ((y * y⁻¹) * (y * y⁻¹)) := by
    generalize y⁻¹ = j; grind
  rw [e3, my] at p1 p2
  generalize (x n)⁻¹ * y⁻¹ = z at *
  constructor <;> grind
end BasicAux

theorem lim_inv {x : Nat → ℝ} {y : ℝ} (h : IsLim x y) (hy : y ≠ 0) : IsLim (fun n => (x n)⁻¹) y⁻¹ := by
  by_cases p : 0 < y
  · exact BasicAux.inv_pos_lim h p
  · have a := Sm.IsLim.smul (-1) (BasicAux.inv_pos_lim (Sm.IsLim.smul (-1) h) (by grind))
    have e : ∀ z : ℝ, -1 * (-1 * z)⁻¹ = z⁻¹ := fun z => by
      by_cases z0 : z = 0
      · rw [z0]; grind
      · grind
    rw [e] at a
    exact lim_congr a (ev_of_forall (fun n => e _))
theorem lim_pow {x : Nat → ℝ} {y : ℝ} (h : IsLim x y) (p : Nat) : IsLim (fun n => x n ^ p) (y ^ p) := by
  induction p with
  | zero => simp only [Semiring.pow_zero]; exact Sm.IsLim.const 1
  | succ p ih => simp only [Semiring.pow_succ]; exact ih.mul h
theorem lim_sumTo (m : Nat) {x : Nat → Nat → ℝ} {y : Nat → ℝ} (h : ∀ i, i < m → IsLim (fun N => x N i) (y i)) :
    IsLim (fun N => sumTo m (x N)) (sumTo m y) := by
  induction m with
  | zero => simp only [sumTo_zero]; exact Sm.IsLim.const 0
  | succ m ih => simp only [sumTo_succ]; exact Sm.IsLim.add (ih (fun i hi => h i (by omega))) (h m (by omega))
theorem lim_prodTo (m : Nat) {x : Nat → Nat → ℝ} {y : Nat → ℝ} (h : ∀ i, i < m → IsLim (fun N => x N i) (y i)) :
    IsLim (fun N => prodTo m (x N)) (prodTo m y) := by
  induction m with
  | zero => simp only [prodTo_zero]; exact Sm.IsLim.const 1
  | succ m ih => simp only [prodTo_succ]; exact (ih (fun i hi => h i (by omega))).mul (h m (by omega))
theorem lim_sumVec (n m : Nat) {x : Nat → List Nat → ℝ} {y : List Nat → ℝ}
    (h : ∀ w, w.length = m → (∀ i ∈ w, i < n) → IsLim (fun N => x N w) (y w)) :
    IsLim (fun N => sumVec n m (x N)) (sumVec n m y) := by
  induction m generalizing x y with
  | zero => exact h [] rfl (by simp)
  | succ m ih =>
    simp only [sumVec_succ]
    exact lim_sumTo n (x := fun N i => sumVec n m (fun l => x N (i :: l))) (fun i hi =>
      ih (x := fun N l => x N (i :: l)) (y := fun l => y (i :: l))
        (fun w hw hb => h _ (by simp [hw]) (List.forall_mem_cons.2 ⟨hi, hb⟩)))

noncomputable def ab (a : ℝ) : ℝ := open Classical in if 0 ≤ a then a else -a
theorem BasicAux.ab_cases (a : ℝ) : (0 ≤ a ∧ ab a = a) ∨ (a < 0 ∧ ab a = -a) := by
  unfold ab
  by_cases h : 0 ≤ a
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨by grind, if_neg h⟩
open BasicAux (ab_cases)
theorem ab_nonneg (a : ℝ) : 0 ≤ ab a := by rcases ab_cases a with h | h <;> grind
theorem le_ab (a : ℝ) : a ≤ ab a ∧ -a ≤ ab a := by rcases ab_cases a with h | h <;> grind
theorem ab_le {a c : ℝ} (h1 : a ≤ c) (h2 : -a ≤ c) : ab a ≤ c := by rcases ab_cases a with h | h <;> grind
theorem ab_of_nonneg {a : ℝ} (h : 0 ≤ a) : ab a = a := by rcases ab_cases a with h | h <;> grind
theorem BasicAux.ab_neg (a : ℝ) : ab (-a) = ab a := by
  rcases ab_cases a with h | h <;> rcases ab_cases (-a) with k | k <;> grind
theorem ab_mul (a b : ℝ) : ab (a * b) = ab a * ab b := by
  rcases ab_cases a with h | h <;> rcases ab_cases b with k | k
  · rw [h.2, k.2]; exact ab_of_nonneg (mul_nonneg' h.1 k.1)
  · rw [h.2, k.2, ← BasicAux.ab_neg, show -(a * b) = a * -b by grind]
    exact ab_of_nonneg (mul_nonneg' h.1 (by grind))
  · rw [h.2, k.2, ← BasicAux.ab_neg, show -(a * b) = -a * b by grind]
    exact ab_of_nonneg (mul_nonneg' (by grind) k.1)
  · rw [h.2, k.2, show a * b = -a * -b by grind]
    exact ab_of_nonneg (mul_nonneg' (by grind) (by grind))
theorem ab_sq (a : ℝ) : ab a * ab a = a * a := by rcases ab_cases a with h | h <;> rw [h.2] <;> grind
theorem ab_add (a b : ℝ) : ab (a + b) ≤ ab a + ab b := by
  have := le_ab a; have := le_ab b
  exact ab_le (by grind) (by grind)
theorem ab_sumTo (n : Nat) (f : Nat → ℝ) : ab (sumTo n f) ≤ sumTo n (fun i => ab (f i)) := by
  induction n with
  | zero => rw [sumTo_zero, sumTo_zero, ab_of_nonneg (Std.le_refl _)]; exact Std.le_refl _
  | succ n ih => rw [sumTo_succ, sumTo_succ]; have := ab_add (sumTo n f) (f n); grind
theorem ab_prodTo (n : Nat) (f : Nat → ℝ) : ab (prodTo n f) = prodTo n (fun i => ab (f i)) := by
  induction n with
  | zero => rw [prodTo_zero, prodTo_zero]; exact ab_of_nonneg (by grind)
  | succ n ih => rw [prodTo_succ, prodTo_succ, ab_mul, ih]
theorem sq_nn (a : ℝ) : 0 ≤ a * a := by rw [← ab_sq]; exact mul_nonneg' (ab_nonneg a) (ab_nonneg a)
theorem even_pow_nonneg (a : ℝ) (q : Nat) : 0 ≤ a ^ (2 * q) := by
  rw [Noise.pow_mul', Semiring.pow_two]; exact pow_nonneg' (sq_nn a) q
theorem sqrt_mul_self {a : ℝ} (h : 0 ≤ a) : sqrt (a * a) = a :=
  have s := sqrt_spec (sq_nn a)
  Std.le_antisymm (sqrt_le (sq_nn a) h (Std.le_refl _)) (RealForm.le_of_sq_le s.1 (by rw [s.2]; exact Std.le_refl _))
theorem sqrt_pos {a : ℝ} (h : 0 < a) : 0 < sqrt a := by
  have s := sqrt_spec (Std.le_of_lt h)
  by_cases e : sqrt a = 0
  · rw [e] at s; grind
  · grind
theorem pow_lt_pow_left' {a b : ℝ} (h0 : 0 ≤ a) (h : a < b) (p : Nat) : a ^ (p + 1) < b ^ (p + 1) := by
  have h1 := mul_le_right h0 (pow_le_pow_left' h0 (Std.le_of_lt h) p)
  have h2 := mul_pos' (Noise.pow_pos' (show 0 < b by grind) p) (show 0 < b - a by grind)
  rw [Semiring.pow_succ, Semiring.pow_succ]
  generalize a ^ p = A at *
  generalize b ^ p = B at *
  grind
theorem le_of_pow_le {a b : ℝ} (p : Nat) (hb : 0 ≤ b) (h : a ^ (p + 1) ≤ b ^ (p + 1)) : a ≤ b := by
  apply LinearOrder.le_of_not_lt; intro hl
  have := pow_lt_pow_left' hb hl p
  grind
theorem pow_taylor {x m : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ m) (hxm : x ≤ m) (b : Nat) :
    x ^ (b + 2) ≤ 1 + ((b : ℝ) + 2) * (x - 1) + ((b : ℝ) + 2) * ((b : ℝ) + 1) / 2 * m ^ b * ((x - 1) * (x - 1)) := by
  induction b with
  | zero => rw [Semiring.pow_two, Semiring.pow_zero, Noise.cast_zero]; grind
  | succ b ih =>
    have b0 := Noise.cast_nonneg (K := ℝ) b
    have m1 := Noise.one_le_pow' hm (b + 1)
    have mb : 0 ≤ m ^ b := pow_nonneg' (by grind) b
    have d := sq_nn (x - 1)
    have c0 : 0 ≤ ((b : ℝ) + 2) * ((b : ℝ) + 1) / 2 := by
      have := mul_nonneg' (a := (b : ℝ) + 2) (b := (b : ℝ) + 1) (by grind) (by grind); grind
    have s1 := mul_le_left hx ih
    have s2 := mul_le_left (mul_nonneg' (mul_nonneg' c0 mb) d) hxm
    have s3 := mul_le_left (mul_nonneg' (show 0 ≤ (b : ℝ) + 2 by grind) d) m1
    rw [show b + 1 + 2 = (b + 2) + 1 from rfl, Semiring.pow_succ x (b + 2), Noise.cast_add, Noise.cast_one]
    rw [Semiring.pow_succ m b] at *
    generalize x ^ (b + 2) = X at *
    generalize m ^ b = Mb at *
    generalize (b : ℝ) = β at *
    grind
theorem prod_tele (m : Nat) (f g d : Nat → ℝ) (h0 : ∀ i, i < m → 0 ≤ f i)
    (h : ∀ i, i < m → f i - g i ≤ d i ∧ g i - f i ≤ d i) :
    ab (prodTo m f - prodTo m g) ≤ sumTo m (fun i => prodTo m (fun j => if j = i then d j else g j + 2 * d j)) := by
  induction m with
  | zero => rw [prodTo_zero, prodTo_zero, sumTo_zero]; exact ab_le (by grind) (by grind)
  | succ m ih =>
    have ih := ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega))
    have e1 : sumTo m (fun i => prodTo (m + 1) (fun j => if j = i then d j else g j + 2 * d j))
        = sumTo m (fun i => prodTo m (fun j => if j = i then d j else g j + 2 * d j)) * (g m + 2 * d m) := by
      rw [← sumTo_mul_right]
      exact sumTo_congr (fun i hi => by rw [prodTo_succ, if_neg (by omega)])
    have e2 : prodTo (m + 1) (fun j => if j = m then d j else g j + 2 * d j)
        = prodTo m (fun j => g j + 2 * d j) * d m := by
      rw [prodTo_succ, if_pos rfl, prodTo_congr (fun j hj => if_neg (by omega))]
    have a := h0 m (by omega)
    have b := h m (by omega)
    have g1 : ab (prodTo m g) ≤ prodTo m (fun j => g j + 2 * d j) := by
      rw [ab_prodTo]
      exact prodTo_le (fun i _ => ab_nonneg _) (fun i hi => by
        have := h0 i (by omega); have := h i (by omega); exact ab_le (by grind) (by grind))
    have t := ab_add ((prodTo m f - prodTo m g) * f m) (prodTo m g * (f m - g m))
    rw [ab_mul, ab_mul] at t
    have p1 := Noise.mul_le_mul4 (ab_nonneg _) ih (ab_nonneg (f m)) (show ab (f m) ≤ g m + 2 * d m from ab_le (by grind) (by grind))
    have p2 := Noise.mul_le_mul4 (ab_nonneg _) g1 (ab_nonneg (f m - g m)) (show ab (f m - g m) ≤ d m from ab_le (by grind) (by grind))
    rw [sumTo_succ, e1, e2, prodTo_succ, prodTo_succ,
      show prodTo m f * f m - prodTo m g * g m = (prodTo m f - prodTo m g) * f m + prodTo m g * (f m - g m) by grind]
    grind
theorem prod_near (m : Nat) (f g G : Nat → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i, i < m → ab (f i - g i) ≤ e * G i ∧ ab (g i) ≤ G i) :
    ab (prodTo m f - prodTo m g) ≤ ((1 + e) ^ m - 1) * prodTo m G := by
  induction m with
  | zero => rw [prodTo_zero, prodTo_zero, prodTo_zero, Semiring.pow_zero]; exact ab_le (by grind) (by grind)
  | succ m ih =>
    have ih := ih (fun i hi => h i (by omega))
    have b := h m (by omega)
    have g1 : ab (prodTo m g) ≤ prodTo m G := by
      rw [ab_prodTo]; exact prodTo_le (fun i _ => ab_nonneg _) (fun i hi => (h i (by omega)).2)
    have f1 : ab (f m) ≤ (1 + e) * G m := by
      have := ab_add (f m - g m) (g m)
      rw [show f m - g m + g m = f m by grind] at this; grind
    have t := ab_add ((prodTo m f - prodTo m g) * f m) (prodTo m g * (f m - g m))
    rw [ab_mul, ab_mul] at t
    have p1 := Noise.mul_le_mul4 (ab_nonneg _) ih (ab_nonneg (f m)) f1
    have p2 := Noise.mul_le_mul4 (ab_nonneg _) g1 (ab_nonneg (f m - g m)) b.1
    rw [prodTo_succ, prodTo_succ, prodTo_succ, Semiring.pow_succ,
      show prodTo m f * f m - prodTo m g * g m = (prodTo m f - prodTo m g) * f m + prodTo m g * (f m - g m) by grind]
    generalize (1 + e) ^ m = E at *
    grind

end Rej
