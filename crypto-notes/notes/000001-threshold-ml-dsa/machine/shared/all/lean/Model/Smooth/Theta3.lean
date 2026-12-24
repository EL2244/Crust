import Model.Smooth.Theta2
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp tsum rho th G

variable {s t t' c c' x y : ℝ}

def Near (S : Nat → ℝ) (L : ℝ) : Prop := ∃ C, ∀ N : Nat, 0 < N → S N ≤ (N : ℝ) * L + C ∧ (N : ℝ) * L ≤ S N + C

theorem Near.add {S S' : Nat → ℝ} {L L' : ℝ} (h : Near S L) (k : Near S' L') : Near (fun N => S N + S' N) (L + L') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := k
  refine ⟨C + C', fun N hN => ?_⟩
  have a := hC N hN
  have b := hC' N hN
  show S N + S' N ≤ (N : ℝ) * (L + L') + (C + C') ∧ (N : ℝ) * (L + L') ≤ S N + S' N + (C + C')
  rw [Semiring.left_distrib]
  generalize (N : ℝ) * L = X at *
  generalize (N : ℝ) * L' = Y at *
  constructor <;> grind

theorem Near.smul {S : Nat → ℝ} {L : ℝ} (c : ℝ) (h : Near S L) : Near (fun N => c * S N) (c * L) := by
  obtain ⟨C, hC⟩ := h
  by_cases h0 : 0 ≤ c
  · refine ⟨c * C, fun N hN => ?_⟩
    have a := Noise.mul_le_left h0 (hC N hN).1
    have b := Noise.mul_le_left h0 (hC N hN).2
    show c * S N ≤ (N : ℝ) * (c * L) + c * C ∧ (N : ℝ) * (c * L) ≤ c * S N + c * C
    constructor <;> grind
  · refine ⟨-c * C, fun N hN => ?_⟩
    have a := Noise.mul_le_left (c := -c) (by grind) (hC N hN).1
    have b := Noise.mul_le_left (c := -c) (by grind) (hC N hN).2
    show c * S N ≤ (N : ℝ) * (c * L) + -c * C ∧ (N : ℝ) * (c * L) ≤ c * S N + -c * C
    constructor <;> grind

theorem near_const (z : ℝ) : Near (fun N => (N : ℝ) * z) z := ⟨0, fun N _ => by
  show (N : ℝ) * z ≤ (N : ℝ) * z + 0 ∧ (N : ℝ) * z ≤ (N : ℝ) * z + 0
  constructor <;> grind⟩

theorem Near.nonneg {S : Nat → ℝ} {L : ℝ} (h : Near S L) (h0 : ∀ N, 0 < N → 0 ≤ S N) : 0 ≤ L := by
  obtain ⟨C, hC⟩ := h
  apply le_of_forall_nat (C := C)
  intro N hN
  have a := (hC N hN).1
  have b := h0 N hN
  generalize (N : ℝ) * L = X at *
  grind

theorem inv_cast_pos {N : Nat} (hN : 0 < N) : (0 : ℝ) < (N : ℝ)⁻¹ := Noise.inv_pos' (Noise.cast_pos hN)

theorem div_inv_sq (τ : ℝ) (N : Nat) : τ / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) = (N : ℝ) * N * τ := by
  rw [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]; grind

theorem grid_near {τ : ℝ} (hτ : 0 < τ) {N : Nat} (hN : 0 < N) (μ : ℝ) :
    ∃ W, HasSum All (fun m : Int => rho τ ((N : ℝ)⁻¹ * (m : ℝ) - μ)) W ∧ W ≤ (N : ℝ) * G τ + 4 ∧ (N : ℝ) * G τ ≤ W + 4 := by
  have i := inv_cast_pos hN
  have a := grid_hasSum hτ (h := (N : ℝ)⁻¹) (by grind) μ
  rw [div_inv_sq] at a
  exact ⟨_, a, G_near hτ hN _⟩

theorem tau_pos (hs : 0 < s) (ht : 0 < t) : 0 < s * t / (s + t) := div_pos' (Noise.mul_pos' hs ht) (by grind)

theorem G_tau (hs : 0 < s) (ht : 0 < t) : G (s + t) * G (s * t / (s + t)) = G s * G t := by
  apply G_mul (by grind) (tau_pos hs ht) hs ht
  have m := Field.mul_inv_cancel (a := s + t) (by grind)
  rw [Field.div_eq_mul_inv]
  generalize (s + t)⁻¹ = i at *
  generalize s + t = w at *
  grind

theorem mean_near (hs : 0 < s) (a : ℝ) : Near (fun N => sumTo N (fun j => th s (a - (N : ℝ)⁻¹ * (j : ℝ)))) (G s) := by
  refine ⟨4, fun N hN => ?_⟩
  have e : sumTo N (fun j => th s (a - (N : ℝ)⁻¹ * (j : ℝ))) = th ((N : ℝ) * N * s) ((N : ℝ) * a) := by
    rw [← th_split hs hN]
    refine sumTo_congr (fun j _ => ?_)
    congr 1
    have m := Field.mul_inv_cancel (Noise.cast_ne (K := ℝ) hN)
    rw [Field.div_eq_mul_inv]
    generalize (N : ℝ)⁻¹ = i at *
    grind
  show sumTo N _ ≤ _ ∧ _ ≤ sumTo N _ + 4
  rw [e]
  exact G_near hs hN _

theorem conv_near (hs : 0 < s) (ht : 0 < t) (a b : ℝ) :
    Near (fun N => sumTo N (fun j => th s (a - (N : ℝ)⁻¹ * (j : ℝ)) * th t (b - (N : ℝ)⁻¹ * (j : ℝ))))
      (th (s + t) (b - a) * G (s * t / (s + t))) := by
  have st : 0 < s + t := by grind
  have τ0 := tau_pos hs ht
  have gτ := G_pos τ0
  refine ⟨th (s + t) (b - a) * 4, fun N hN => ?_⟩
  have m := Field.mul_inv_cancel (Noise.cast_ne (K := ℝ) hN)
  have h0 : HasSum All (fun m : Int => rho s ((N : ℝ)⁻¹ * (m : ℝ) - a) * th t (b - (N : ℝ)⁻¹ * (m : ℝ)))
      (sumTo N (fun j => th s (a - (N : ℝ)⁻¹ * (j : ℝ)) * th t (b - (N : ℝ)⁻¹ * (j : ℝ)))) := by
    refine hasSum_residues hN (fun j _ => ?_)
    refine ((th_hasSum hs (a - (N : ℝ)⁻¹ * (j : ℝ))).mul_right
      (Std.le_of_lt (th_pos ht (b - (N : ℝ)⁻¹ * (j : ℝ))))).congr (fun _ => Iff.rfl) (fun k _ => ?_)
    rw [← th_add_int ht (b - (N : ℝ)⁻¹ * (((N : Int) * k + j : Int) : ℝ)) k, Ring.intCast_add, Ring.intCast_mul,
      Ring.intCast_natCast, Ring.intCast_natCast]
    generalize (N : ℝ)⁻¹ = i at *
    congr 2 <;> grind
  have hW : ∀ l : Int, ∃ W, HasSum All (fun m : Int =>
      rho (s * t / (s + t)) ((N : ℝ)⁻¹ * (m : ℝ) - (a + (b - (l : ℝ) - a) * s / (s + t)))) W ∧
      W ≤ (N : ℝ) * G (s * t / (s + t)) + 4 ∧ (N : ℝ) * G (s * t / (s + t)) ≤ W + 4 := fun l => grid_near τ0 hN _
  obtain ⟨W, hW⟩ := Classical.axiomOfChoice hW
  have sw := hasSum_swap (S := All) (T := All)
    (F := fun (m l : Int) => rho s ((N : ℝ)⁻¹ * (m : ℝ) - a) * rho t ((l : ℝ) - (b - (N : ℝ)⁻¹ * (m : ℝ))))
    (g' := fun l : Int => rho (s + t) ((l : ℝ) - (b - a)) * W l)
    (fun m _ => (th_hasSum ht _).mul_left (rho_nonneg _ _))
    (fun l _ => ((hW l).1.mul_left (rho_nonneg (s + t) ((l : ℝ) - (b - a)))).congr (fun _ => Iff.rfl) (fun m _ => by
      have r := rho_mul hs ht a ((N : ℝ)⁻¹ * (m : ℝ)) (b - (l : ℝ))
      rw [← rho_neg (s + t), ← rho_neg t, show -((l : ℝ) - (b - a)) = b - (l : ℝ) - a by grind,
        show -((l : ℝ) - (b - (N : ℝ)⁻¹ * (m : ℝ))) = b - (l : ℝ) - (N : ℝ)⁻¹ * (m : ℝ) by grind]
      exact r.symm)) h0
  have n0 := Noise.mul_nonneg' (Noise.cast_nonneg (K := ℝ) N) (Std.le_of_lt gτ)
  have up := sw.le ((th_hasSum st (b - a)).mul_right (c := (N : ℝ) * G (s * t / (s + t)) + 4) (by grind)).ub
    (fun _ h => h) (fun l _ => Noise.mul_le_left (rho_nonneg _ _) (hW l).2.1)
  have lo := ((th_hasSum st (b - a)).mul_right n0).le
    (sw.ub.add ((th_hasSum st (b - a)).mul_right (c := 4) (by grind)).ub) (fun _ h => h) (fun l _ => by
      have := Noise.mul_le_left (rho_nonneg (s + t) ((l : ℝ) - (b - a))) (hW l).2.2
      rwa [Semiring.left_distrib] at this)
  show sumTo N _ ≤ _ ∧ _ ≤ sumTo N _ + _
  generalize sumTo (R := ℝ) N _ = Z at *
  generalize th (s + t) (b - a) = T at *
  generalize G (s * t / (s + t)) = g at *
  constructor <;> grind

theorem quad_sum (N : Nat) (u v : Nat → ℝ) (α β γ δ ε ζ : ℝ) :
    sumTo N (fun j => α * (u j * u j) + β * (v j * v j) + γ * (u j * v j) + δ * u j + ε * v j + ζ)
      = α * sumTo N (fun j => u j * u j) + β * sumTo N (fun j => v j * v j) + γ * sumTo N (fun j => u j * v j)
        + δ * sumTo N u + ε * sumTo N v + (N : ℝ) * ζ := by
  rw [sumTo_add, sumTo_add, sumTo_add, sumTo_add, sumTo_add, sumTo_mul_left, sumTo_mul_left, sumTo_mul_left,
    sumTo_mul_left, sumTo_mul_left, sumTo_const]

theorem th_double (hs : 0 < s) : th (s + s) 0 * G (s * s / (s + s)) = G s * G s * (1 + eps (s + s)) := by
  rw [th_zero (t := s + s) (by grind), ← G_tau hs hs]; grind

theorem quad_limit (hs : 0 < s) (ht : 0 < t) (a b α β γ δ ε ζ : ℝ)
    (h : ∀ x, 0 ≤ α * (th s (a - x) * th s (a - x)) + β * (th t (b - x) * th t (b - x))
      + γ * (th s (a - x) * th t (b - x)) + δ * th s (a - x) + ε * th t (b - x) + ζ) :
    0 ≤ α * (G s * G s * (1 + eps (s + s))) + β * (G t * G t * (1 + eps (t + t)))
      + γ * (th (s + t) (b - a) * G (s * t / (s + t))) + δ * G s + ε * G t + ζ := by
  have n1 := conv_near hs hs a a
  have n2 := conv_near ht ht b b
  rw [show a - a = 0 by grind, th_double hs] at n1
  rw [show b - b = 0 by grind, th_double ht] at n2
  refine ((((((n1.smul α).add (n2.smul β)).add ((conv_near hs ht a b).smul γ)).add ((mean_near hs a).smul δ)).add
    ((mean_near ht b).smul ε)).add (near_const ζ)).nonneg (fun N _ => ?_)
  have := sumTo_nonneg (n := N) (fun j _ => h ((N : ℝ)⁻¹ * (j : ℝ)))
  rw [quad_sum N (fun j => th s (a - (N : ℝ)⁻¹ * (j : ℝ))) (fun j => th t (b - (N : ℝ)⁻¹ * (j : ℝ)))] at this
  exact this

theorem th_two_sided (ht : 0 < t) (c : ℝ) : th t c ≤ G t * (1 + eps t) ∧ G t * (1 - eps t) ≤ th t c := by
  have hs : 0 < t / 2 := by grind
  have e : t / 2 + t / 2 = t := by grind
  generalize t / 2 = s at *
  subst e
  have gτ := G_pos (tau_pos hs hs)
  have gt := G_tau hs hs
  have q1 := quad_limit hs hs 0 c 1 1 (-2) 0 0 0 (fun x => by
    have := th_sq_nonneg (th s (0 - x) - th s (c - x)); grind)
  have q2 := quad_limit hs hs 0 c 1 1 2 (-(4 * G s)) (-(4 * G s)) (4 * (G s * G s)) (fun x => by
    have := th_sq_nonneg (th s (0 - x) + th s (c - x) - 2 * G s); grind)
  rw [show c - 0 = c by grind] at q1 q2
  generalize th (s + s) c = T at *
  generalize G (s * s / (s + s)) = g at *
  generalize G (s + s) = g2 at *
  generalize eps (s + s) = e at *
  generalize G s = g1 at *
  constructor
  · apply Noise.le_of_mul_le gτ
    have e1 : g * (g2 * (1 + e)) = g1 * g1 * (1 + e) := by rw [← gt]; grind
    rw [e1]; grind
  · apply Noise.le_of_mul_le gτ
    have e1 : g * (g2 * (1 - e)) = g1 * g1 * (1 - e) := by rw [← gt]; grind
    rw [e1]; grind

theorem th_le (ht : 0 < t) (c : ℝ) : th t c ≤ G t * (1 + eps t) := (th_two_sided ht c).1
theorem le_th (ht : 0 < t) (c : ℝ) : G t * (1 - eps t) ≤ th t c := (th_two_sided ht c).2

theorem eps_nonneg (ht : 0 < t) : 0 ≤ eps t := by
  have a := le_th ht 0
  rw [th_zero ht] at a
  have := Noise.le_of_mul_le (G_pos ht) a
  grind

theorem th_tau (hs : 0 < s) (ht : 0 < t) : th (s + t) (0 - 0) * G (s * t / (s + t)) = G s * G t * (1 + eps (s + t)) := by
  rw [show (0 : ℝ) - 0 = 0 by grind, th_zero (t := s + t) (by grind), ← G_tau hs ht]; grind

theorem eps_anti (hs : 0 < s) (h : s ≤ t) : eps t ≤ eps s := by
  by_cases e : t = s
  · rw [e]; exact Std.le_refl _
  · have hr : 0 < t - s := by grind
    have e2 : s + (t - s) = t := by grind
    generalize t - s = r at *
    subst e2
    have q := quad_limit hs hr 0 0 0 0 (-1) 0 (G s * (1 + eps s)) 0 (fun x => by
      have := Noise.mul_le_right (Std.le_of_lt (th_pos hr (0 - x))) (th_le hs (0 - x)); grind)
    rw [th_tau hs hr] at q
    apply Noise.le_of_mul_le (Noise.mul_pos' (G_pos hs) (G_pos hr))
    grind

theorem eps_add (hs : 0 < s) (ht : 0 < t) : eps (s + t) ≤ eps s * eps t := by
  have q := quad_limit hs ht 0 0 0 0 (-1) (G t) (G s) (G s * eps s * (G t * eps t) - G s * G t) (fun x => by
    have a := th_two_sided hs (0 - x)
    have b := th_two_sided ht (0 - x)
    have := mul_le_of_abs (x := th s (0 - x) - G s) (y := th t (0 - x) - G t) (a := G s * eps s) (b := G t * eps t)
      (by grind) (by grind) (by grind) (by grind)
    grind)
  rw [th_tau hs ht] at q
  apply Noise.le_of_mul_le (Noise.mul_pos' (G_pos hs) (G_pos ht))
  grind

theorem eps_mid (hs : 0 < s) (ht : 0 < t) {l : ℝ} (hl : 0 < l) : 2 * eps (s + t) ≤ l * eps (2 * s) + eps (2 * t) / l := by
  have q := quad_limit hs ht 0 0 (l * l * (G t * G t)) (G s * G s) (-(2 * l * (G s * G t)))
    (2 * l * (G s * G t) * G t - 2 * (l * l) * (G t * G t) * G s) (2 * l * (G s * G t) * G s - 2 * (G s * G s) * G t)
    ((l - 1) * (l - 1) * (G s * G t * (G s * G t))) (fun x => by
      have := th_sq_nonneg (l * ((th s (0 - x) - G s) * G t) - (th t (0 - x) - G t) * G s); grind)
  rw [th_tau hs ht, show s + s = 2 * s by grind, show t + t = 2 * t by grind] at q
  have p := Noise.mul_pos' (G_pos hs) (G_pos ht)
  have m := Field.mul_inv_cancel (a := l) (by grind)
  rw [Field.div_eq_mul_inv]
  apply Noise.le_of_mul_le (Noise.mul_pos' (Noise.mul_pos' p p) hl)
  generalize l⁻¹ = i at *
  generalize eps (s + t) = e at *
  generalize eps (2 * s) = e1 at *
  generalize eps (2 * t) = e2 at *
  generalize G s = a at *
  generalize G t = b at *
  have k : a * b * (a * b) * l * (l * e1 + e2 * i) = a * b * (a * b) * (l * l * e1 + e2) := by grind
  rw [k]
  grind

theorem eps_nat_mul (hs : 0 < s) (n : Nat) (h : ((n + 1 : Nat) : ℝ) * s ≤ t) : eps t ≤ eps s ^ (n + 1) := by
  induction n generalizing t with
  | zero =>
    rw [Nat.zero_add, Noise.cast_one, Semiring.one_mul] at h
    rw [Nat.zero_add, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
    exact eps_anti hs h
  | succ n ih =>
    have p : 0 < ((n + 1 : Nat) : ℝ) * s := Noise.mul_pos' (Noise.cast_pos (by omega)) hs
    have a := eps_anti (s := ((n + 1 : Nat) : ℝ) * s + s) (t := t) (by grind) (by
      rw [Noise.cast_add (n + 1) 1, Noise.cast_one] at h; grind)
    have b := eps_add p hs
    have c := Noise.mul_le_right (eps_nonneg hs) (ih (Std.le_refl _))
    rw [Semiring.pow_succ]
    exact Std.le_trans a (Std.le_trans b c)

end Sm
