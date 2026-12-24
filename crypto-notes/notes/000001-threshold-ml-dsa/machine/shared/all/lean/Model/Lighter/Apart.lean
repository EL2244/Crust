import Model.Lighter.Ana
import Model.Lighter.Offs
import Model.Lighter.Sm2P
/-! The offsets of Pick give distinct candidates for all matrices but a share 2^-4500. -/
set_option exponentiation.threshold 5000
namespace Lighter
open Skel Sig Lean.Grind E2E Classical
open Sig.Assemble (Rq coef ofInts)

namespace Sm2
open Sm
attribute [local instance] Semiring.natCast Ring.intCast
open Sig.Real (ofRat)
theorem near16 (W a a' b b' : Nat) (h : (W + (a % 16384 + b % 16384) % 16384 + 512) % 16384 / 1024
    = (W + (a' % 16384 + b' % 16384) % 16384 + 512) % 16384 / 1024) : ∃ z : Int, -1023 ≤ (a : Int) - a' + (b - b') - 16384 * z ∧ (a : Int) - a' + (b - b') - 16384 * z ≤ 1023 :=
  ⟨((W + a + b + 512) / 16384 : Nat) - ((W + a' + b' + 512) / 16384 : Nat), by omega⟩
theorem near44 (W a a' b b' : Nat) (h : (W + (a % 45056 + b % 45056) % 45056 + 512) % 45056 / 1024
    = (W + (a' % 45056 + b' % 45056) % 45056 + 512) % 45056 / 1024) : ∃ z : Int, -1023 ≤ (a : Int) - a' + (b - b') - 45056 * z ∧ (a : Int) - a' + (b - b') - 45056 * z ≤ 1023 :=
  ⟨((W + a + b + 512) / 45056 : Nat) - ((W + a' + b' + 512) / 45056 : Nat), by omega⟩
theorem rd_err (M x : Nat) : -𝐪 < 2 * 𝐪 * ((M * x + 𝐪ₙ) / (2 * 𝐪ₙ) : Nat) - (M * x : Nat) ∧ 2 * 𝐪 * ((M * x + 𝐪ₙ) / (2 * 𝐪ₙ) : Nat) - (M * x : Nat) ≤ 𝐪 := by
  generalize M * x = y; omega
theorem arc16 {E y : Int} (h1 : -1023 ≤ E ∧ E ≤ 1023) (h2 : -(4 * 𝐪) ≤ 2 * 𝐪 * E - 32768 * y ∧ 2 * 𝐪 * E - 32768 * y ≤ 4 * 𝐪) :
    -524288 ≤ y ∧ y ≤ 524288 := by omega
theorem arc44 {E y : Int} (h1 : -1023 ≤ E ∧ E ≤ 1023) (h2 : -(4 * 𝐪) ≤ 2 * 𝐪 * E - 90112 * y ∧ 2 * 𝐪 * E - 90112 * y ≤ 4 * 𝐪) :
    -190650 ≤ y ∧ y ≤ 190650 := by omega

/-- Equal candidates at one place put the difference of the offsets on a short arc. -/
theorem arc_of (K : Layer) (ho : K.off = K.toLevel.offs) {T : Nat} (hm : (K.m = 16 ∧ T = 524288) ∨ (K.m = 44 ∧ T = 190650))
    (A : Mat) (w : Vq) (ν ν' n : Nat) (h : K.cand A w ν n = K.cand A w ν' n) :
    ((((NP.X ^ (ν % 512) - NP.X ^ (ν' % 512)) * A (n / 256) 0 + (NP.X ^ (ν / 512) - NP.X ^ (ν' / 512)) * A (n / 256) 1).coeff (n % 256)).val + T)
      % 𝐪ₙ ≤ 2 * T := by
  have e : (NP.X ^ (ν % 512) - NP.X ^ (ν' % 512)) * A (n / 256) 0 + (NP.X ^ (ν / 512) - NP.X ^ (ν' / 512)) * A (n / 256) 1
      = (NP.X ^ (ν % 512) * A (n / 256) 0 - NP.X ^ (ν' % 512) * A (n / 256) 0)
        + (NP.X ^ (ν / 512) * A (n / 256) 1 - NP.X ^ (ν' / 512) * A (n / 256) 1) := by grind
  rw [e]
  unfold Layer.cand at h
  rw [ho] at h
  unfold Level.offs Level.rd at h
  generalize NP.X ^ (ν % 512) * A (n / 256) 0 = u at *
  generalize NP.X ^ (ν' % 512) * A (n / 256) 0 = u' at *
  generalize NP.X ^ (ν / 512) * A (n / 256) 1 = v at *
  generalize NP.X ^ (ν' / 512) * A (n / 256) 1 = v' at *
  have g := Assemble.coef_add (u - u') (v - v') (n % 256)
  rw [Assemble.coef_sub, Assemble.coef_sub] at g
  have g' : ((((u - u' + (v - v')).coeff (n % 256)).val : Nat) : Int) = _ := g
  generalize ((u - u' + (v - v')).coeff (n % 256)).val = c at *
  have r : ∀ z : Rq, ((coef z (n % 256)).toNat : Int) = coef z (n % 256) := fun z => Int.toNat_of_nonneg (Assemble.coef_range _ _).1
  rw [← r u, ← r u', ← r v, ← r v'] at g'
  generalize (coef u (n % 256)).toNat = x at *
  generalize (coef u' (n % 256)).toNat = x' at *
  generalize (coef v (n % 256)).toNat = y at *
  generalize (coef v' (n % 256)).toNat = y' at *
  have a1 := rd_err (2 * 1024 * K.m) x
  have a2 := rd_err (2 * 1024 * K.m) x'
  have a3 := rd_err (2 * 1024 * K.m) y
  have a4 := rd_err (2 * 1024 * K.m) y'
  generalize (2 * 1024 * K.m * x + 𝐪ₙ) / (2 * 𝐪ₙ) = a at *
  generalize (2 * 1024 * K.m * x' + 𝐪ₙ) / (2 * 𝐪ₙ) = a' at *
  generalize (2 * 1024 * K.m * y + 𝐪ₙ) / (2 * 𝐪ₙ) = b at *
  generalize (2 * 1024 * K.m * y' + 𝐪ₙ) / (2 * 𝐪ₙ) = b' at *
  clear g r e
  rcases hm with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rw [m] at h a1 a2 a3 a4
  · obtain ⟨z, hz⟩ := near16 _ a a' b b' h
    have := arc16 (y := (x : Int) - x' + (y - y') - 𝐪 * z) hz (by omega)
    clear h a1 a2 a3 a4 hz; omega
  · obtain ⟨z, hz⟩ := near44 _ a a' b b' h
    have := arc44 (y := (x : Int) - x' + (y - y') - 𝐪 * z) hz (by omega)
    clear h a1 a2 a3 a4 hz; omega

theorem pair_rare (K : Layer) (ho : K.off = K.toLevel.offs) (hl : 2 ≤ K.l) {T : Nat} (hm : (K.m = 16 ∧ T = 524288) ∨ (K.m = 44 ∧ T = 190650))
    {ν ν' : Nat} (h1 : ν < 2 ^ 15) (h2 : ν' < 2 ^ 15) (hne : ν ≠ ν') :
    ofRat (K.matLaw.Pr fun A => decide (∃ w, ∀ n, n < K.d2 → K.cand A w ν n = K.cand A w ν' n))
      ≤ ((((2 * T + 1 : Nat) : ℝ) * (𝐪ₙ : ℝ)⁻¹) ^ 256) ^ K.k := by
  have hT : 2 * T < 𝐪ₙ := by omega
  have key : ∀ v : Nat → Nat, decide (∃ w, ∀ n, n < K.d2 → K.cand (fun r c => if r < K.k ∧ c < K.l then
        ofInts fun j => v (256 * (K.l * r + c) + j) else 0) w ν n = K.cand (fun r c => if r < K.k ∧ c < K.l then
        ofInts fun j => v (256 * (K.l * r + c) + j) else 0) w ν' n) = true → ∀ r j, r < K.k → j < 256 →
      ((((NP.X ^ (ν % 512) - NP.X ^ (ν' % 512)) * matG K.l v r 0 + (NP.X ^ (ν / 512) - NP.X ^ (ν' / 512)) * matG K.l v r 1).coeff j).val + T)
        % 𝐪ₙ ≤ 2 * T := fun v hv r j hr hj => by
    obtain ⟨w, hw⟩ := _root_.of_decide_eq_true hv
    have := arc_of K ho hm _ w ν ν' (256 * r + j) (hw _ (by unfold Level.d2; omega))
    rwa [show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega, if_pos ⟨hr, by omega⟩, if_pos ⟨hr, by omega⟩] at this
  unfold Level.matLaw Dist.Pr
  rw [Dist.E_map, Nat.mul_assoc]
  by_cases c : ν % 512 = ν' % 512
  · exact short_rare (c0 := 1) (c1 := 0) (α := NP.X ^ (ν / 512) - NP.X ^ (ν' / 512)) (β := NP.X ^ (ν % 512) - NP.X ^ (ν' % 512))
      (by omega) (by omega) (by decide) (cancel_ne (by omega) (by omega) (by omega)) hT _ fun v hv r j hr hj => by
        unfold comb; rw [Semiring.add_comm (_ * matG K.l v r 1)]; exact key v hv r j hr hj
  · exact short_rare (c0 := 0) (c1 := 1) (by omega) (by omega) (by decide) (cancel_ne (by omega) (by omega) c) hT _ key

theorem pow_anti {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {a b : Nat} (h : a ≤ b) : x ^ b ≤ x ^ a := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  have := Noise.mul_le_left (pow_nonneg' h0 a) (pow_le_pow_left' h0 h1 c)
  rwa [Semiring.one_pow, Semiring.mul_one, ← Semiring.pow_add] at this
theorem ofRat_pow' (x : Rat) (n : Nat) : ofRat (x ^ n) = ofRat x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Semiring.pow_zero]; rfl
  | succ n ih => rw [Rat.pow_succ, Real.ofRat_mul, ih, Semiring.pow_succ]
theorem figure {T a k : Nat} (hk : a ≤ k) (h1 : ((((2 * T + 1 : Nat) : Rat) * ((𝐪ₙ : Nat) : Rat)⁻¹) ^ 256) ≤ 1)
    (h : ((((2 * T + 1 : Nat) : Rat) * ((𝐪ₙ : Nat) : Rat)⁻¹) ^ 256) ^ a ≤ 1 / 2 ^ 4530) :
    ((((2 * T + 1 : Nat) : ℝ) * (𝐪ₙ : ℝ)⁻¹) ^ 256) ^ k ≤ ofRat (1 / 2 ^ 4530) := by
  have b := Real.ofRat_le.2 h
  have c := Real.ofRat_le.2 h1
  rw [ofRat_pow'] at b
  rw [ofRat_pow', Real.ofRat_mul, Real.ofRat_inv, Real.ofRat_natCast, Real.ofRat_natCast] at b c
  exact Std.le_trans (pow_anti (pow_nonneg' (Noise.mul_nonneg' (Noise.cast_nonneg _) (Noise.inv_nonneg' (Noise.cast_nonneg _))) _) c hk) b

theorem union_pairs {α : Type} (d : Dist α) (M : Nat) (P : Nat → Nat → α → Prop) {c : Rat} (hc : 0 ≤ c)
    (h : ∀ a b, a < M → b < M → a ≠ b → d.Pr (fun x => decide (P a b x)) ≤ c) (p : α → Bool)
    (hp : ∀ x, p x = true → ∃ a b, a < M ∧ b < M ∧ a ≠ b ∧ P a b x) : d.Pr p ≤ ((M * M : Nat) : Rat) * c := by
  have a := d.E_le_lsum_of_cover (List.range (M * M)) (g := fun x => ind (p x))
    (h := fun i x => ind (decide (i / M ≠ i % M ∧ P (i / M) (i % M) x))) fun x _ => by
      cases e : p x
      · exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
      · obtain ⟨a, b, ha, hb, hab, hP⟩ := hp x e
        refine Rat.le_trans ?_ (Skel.le_lsum_of_mem (fun _ _ => ind_nonneg _) (List.mem_range.2 (ix_lt ha hb)))
        rw [ix_div hb, ix_mod hb, decide_eq_true ⟨hab, hP⟩]; exact Rat.le_refl
  refine Rat.le_trans a (Rat.le_trans (Skel.lsum_le (g := fun _ => c) fun i hi => ?_) (by rw [Skel.lsum_const, List.length_range]; exact Rat.le_refl))
  have hi := List.mem_range.1 hi
  by_cases e : i / M = i % M
  · simp only [e, ne_eq, not_true_eq_false, false_and, decide_false, ind]; rw [show (fun _ : α => if false = true then (1 : Rat) else 0) = fun _ => 0 from rfl, Dist.E_zero]; exact hc
  · refine Rat.le_trans (Skel.le_of_eq' (Dist.E_congr _ fun x => ?_)) (h _ _ (ix_q hi) (ix_r hi) e)
    simp only [ne_eq, e, not_false_eq_true, true_and]
end Sm2
open Sm2 in
theorem apart (K : Layer) (hL : K.toLevel.Ok) (ho : K.off = K.toLevel.offs) :
    K.matLaw.Pr (fun A => decide (∃ w ν ν', ν < 2 ^ 15 ∧ ν' < 2 ^ 15 ∧ ν ≠ ν' ∧ ∀ n, n < K.d2 → K.cand A w ν n = K.cand A w ν' n))
      ≤ 1 / 2 ^ 4500 := by
  obtain ⟨l4, lk, -, -, -, -, -, hg⟩ := hL
  refine Rat.le_trans (union_pairs _ (2 ^ 15) (fun ν ν' A => ∃ w, ∀ n, n < K.d2 → K.cand A w ν n = K.cand A w ν' n)
    (c := 1 / 2 ^ 4530) (by decide +kernel) (fun a b ha hb hab => Real.ofRat_le.1 ?_) _ fun A hA => ?_) (by decide +kernel)
  · rcases hg with ⟨g, k6⟩ | g
    · exact Std.le_trans (pair_rare K ho (by omega) (Or.inl ⟨by unfold Level.m; rw [g], rfl⟩) ha hb hab)
        (figure k6 (by decide +kernel) (by decide +kernel))
    · exact Std.le_trans (pair_rare K ho (by omega) (Or.inr ⟨by unfold Level.m; rw [g], rfl⟩) ha hb hab)
        (figure (a := 4) (by omega) (by decide +kernel) (by decide +kernel))
  · obtain ⟨w, a, b, h⟩ := _root_.of_decide_eq_true hA
    exact ⟨a, b, h.1, h.2.1, h.2.2.1, w, h.2.2.2⟩
end Lighter
