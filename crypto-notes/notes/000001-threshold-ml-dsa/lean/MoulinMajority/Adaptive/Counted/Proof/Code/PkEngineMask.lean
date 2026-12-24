-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineMask`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckFold
open Cost MoulinMajority.Check MoulinMajority.Adaptive.Code.Early
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early
variable {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}

def piece (R : Fold) (C : Pairing) (j : ℕ) : Kp := ∑ n ∈ range R.size, C.x (j * R.size + n) * C.y (j * R.size + n)
theorem masked_own {R : Fold} (C : Pairing) (ρ : ℕ → Kp) (h : (if m < R.first then m else m + 1) = j) (e : j < R.len) :
    R.masked C ρ m = (if (gapsP R.len R.at j (R.at j))⁻¹ = 0 then 0 else piece R C j) - ρ m := by
  have w (f : ℕ → Kp) : ∑ a ∈ range R.len, weightP R.len R.at (R.at j) a • f a = weightP R.len R.at (R.at j) j • f j :=
    sum_eq_single j (fun a _ g => by
      rw [weightP, show gapsP R.len R.at a (R.at j) = 0 from prod_eq_zero (mem_range.2 e) (by rw [if_neg g.symm, sub_self]), mul_zero, zero_smul]) (by simp [e])
  simp only [Fold.masked, Fold.H, Fold.ext, Check.through, weightAt_map, h, w]
  rw [weightP]
  split_ifs with g
  · simp [g]
  · rw [inv_mul_cancel₀ (a := gapsP R.len R.at j (R.at j)) fun q => g (by rw [q, inv_zero])]; simp [piece]
theorem piece_made : Made 2000 fun g => ∀ E (R : Fold) (C : Pairing) (j : ℕ) u₁ u₂ u₃, Has rounding R u₁ → Has pairing C u₂ → Has (upto 4096) j u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (piece R C j) four g (R.size * 541500 + 40) := by
  apply Exists.intro; refine ⟨fun E R C j u₁ u₂ u₃ hR _ _ => ?_, ?_⟩
  · have e : R.size ≤ 2048 := hR.out.2.1.2
    have h1 := fun i : Held (upto 2048) => Ev.le (n := 525000)
      (seekAs E (pair (pair (pair u₁ u₂) u₃) i.w) (C.x (j * R.size + i.a) * C.y (j * R.size + i.a)) four) (by decide +kernel)
    have : R.size.size ≤ 12 := Nat.size_le.2 (by omega)
    refine (ev_sum (r := four) (N := R.size) (Ev.le (n := 20) ((seek E _ R.size).as fun _ u => ⟨u.1, le_rfl⟩) (by decide +kernel))
      fun i _ => h1 ⟨i.a, i.w, i.ok.1, i.ok.2.trans e⟩).le ?_
    rw [Nat.add_assoc]; exact sum_le (by omega) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem halved_made : Made 16000 fun g => ∀ E N S (R : Fold) (C : Pairing) (ρ : ℕ → Kp) (n : ℕ) u₁ u₂ u₃ u₄, Has rounding R u₁ →
    Has pairing C u₂ → Has masks ρ u₃ → Has (upto (2 ^ 22)) n u₄ → n ≤ N → R.size ≤ S → Stops R C n →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (R.masked C ρ) (lower (2 * R.len - 2) four) g (N * (43200 * 2 ^ 11) + S * (1746200 * 2 ^ 11) + 15 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun E N S R C ρ n u₁ u₂ u₃ u₄ hR _ _ _ e e' st => ?_, ?_⟩
  · have hl : R.len ≤ 2049 := hR.out.1.2
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have h0 := Ev.le (n := 2 ^ 36 + 2 ^ 33) (ev_pair (use2 (seek E V R.at) (seek E _ R.len) fun _ _ p₁ p₂ =>
      unders_made.spec E 2049 _ _ _ _ (by omega) ⟨p₁⟩ ⟨p₂⟩) (seek E _ (Code.Early.pieces R n))) (by decide +kernel)
    have h4 (J) (g : J = Code.Early.pieces R n) : R.size * (J * 43200 + 620000) + 20 ≤ N * 43200 + S * 663200 + 20 :=
      Nat.add_le_add_right ((loops_le (g ▸ pieces_le R n)).trans (by omega)) _
    have h1 := fun (y : Held (_root_.Cost.both (lower R.len fp) (upto 2049))) (i : Held (upto 2048)) (g : y.a.1 = fun a => (gapsP R.len R.at a (R.at a))⁻¹) =>
      Ev.le (n := 5 * 2 ^ 24 + 1000) (use4 (seek E (pair (pair V y.w) i.w) R.at) (seek E _ R.len) (seekAs E _ (R.at (R.len + i.a)) fp) (seek E _ y.a.1)
        fun _ _ _ _ p₁ p₂ p₃ p₄ => weightsP_made.spec E _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨g ▸ p₄⟩) (by decide +kernel)
    have h2 := fun (y : Held (_root_.Cost.both (lower R.len fp) (upto 2049))) g (g' : y.a.2 = Code.Early.pieces R n) => Ev.le (n := N * (43200 * 2 ^ 11) + S * (663200 * 2 ^ 11) + 10 * 2 ^ 34 + 2 ^ 24)
      (ev_lower (N := 2048) (m := N * 43200 + S * 663200 + 5 * 2 ^ 24 + 2000) (r := four)
        (f := fun i => crossed (fun a => if a < R.len then weightP R.len R.at (R.at (R.len + i)) a else 0) y.a.2 R.size C) (ev_upto (by decide)) fun i _ =>
        (use4 (h1 y i g) (seek E _ y.a.2) (Ev.le (n := 30) (seek E _ R.size) (by decide +kernel)) (seek E _ C)
          fun _ _ _ _ p₁ p₂ p₃ p₄ => (crossed_made.spec E _ _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩).le (h4 _ g')).le (by omega))
      (by rw [show Nat.size 2048 = 12 by decide +kernel]; omega)
    have h3 := fun (y : Held (_root_.Cost.both (lower R.len fp) (upto 2049))) (z : Held (lower 2048 four)) (i : Held (upto 4096)) (j : Held (upto 4096)) (q : j.a < R.len + 2048) =>
      Ev.le (n := S * 541500 + 2 ^ 15 + 2000) (call2 (f := (· - ·)) (sub4.spec E) ((Ev.le (n := 100) (seek E (pair (pair (pair (pair V y.w) z.w) i.w) j.w) (j.a < R.len))
        (by decide +kernel)).branch (e := if j.a < R.len then (if y.a.1 j.a = 0 then 0 else piece R C j.a) else z.a (j.a - R.len)) (r := four) (fun _ => test_zero)
        (fun l =>
          have := ev_at (seek E (pair (pair (pair (pair V y.w) z.w) i.w) j.w) y.a.1) (ev_snd (sized_le (b := 14) (by decide +kernel) (upto_sized j.ok))) l
          (Ev.le (n := 200) (seek E _ (y.a.1 j.a = 0)) (by decide +kernel)).branch (fun _ => test_zero) (fun g => by rw [if_pos l, if_pos g]; exact Ev.blank)
            fun g => by
              rw [if_pos l, if_neg g]
              exact use3 (seek E _ R) (seek E _ C) (ev_snd j.ok) fun _ _ _ p₁ p₂ p₃ =>
                (piece_made.spec E R C j.a _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).le (n := S * 541500 + 40) (by omega))
        fun l => by
          rw [if_neg l]
          exact Ev.le (n := 200) (ev_at (seek E _ z.a) (seek E _ (j.a - R.len)) (by omega)) (by decide +kernel))
        (Ev.le (n := 100) (seekAs E _ (ρ i.a) four) (by decide +kernel))) (by omega)
    refine (h0.keep fun w p => (h2 ⟨_, w, p⟩ rfl rfl).keep fun w' p' => ev_lower (N := 4096) (m := S * 541500 + 2 ^ 15 + 3000)
      (Ev.le (n := 300) ((seek E _ (2 * R.len - 2)).upto (by omega)) (by decide +kernel)) fun i l =>
      ((Ev.le (n := 200) ((seek E _ (if i.a < R.first then i.a else i.a + 1)).upto (N := 4096) (by split_ifs <;> omega)) (by decide +kernel)).keep fun u q =>
        (h3 ⟨_, w, p⟩ ⟨_, w', p'⟩ i ⟨_, u, q⟩ (by dsimp only; split_ifs <;> omega)).as fun _ g => ?_).le (by omega)).le
      (by rw [show Nat.size 4096 = 13 by decide +kernel]; omega)
    dsimp only at g
    by_cases l' : (if i.a < R.first then i.a else i.a + 1) < R.len
    · rw [masked_own C ρ rfl l']; rwa [if_pos l'] at g
    · rw [masked_eq st]; rwa [if_neg l', Nat.add_sub_cancel' (not_lt.1 l')] at g
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
