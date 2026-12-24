import Cost.Proof.Noise.Widen
import Cost.Proof.Noise.Table
/-! # Code that draws one coefficient: from a box with step 9, and by a table -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa Finset
open Data (code)
open scoped ENNReal

theorem code_int {z : ℤ} {b : ℕ} (h : z.natAbs < 2 ^ b) : (code z).size ≤ b + 4 :=
  (size_int z).2.1.trans (Nat.add_le_add_right (Nat.size_le.2 h) 4)
theorem wd_lt {n b : ℕ} (h : n < 2 ^ b) : wd n ≤ b + 1 := wd_eq n ▸ Nat.succ_le_succ (Nat.size_le.2 h)

/-! ## Boxes -/
theorem box_draws (n : ℕ) (lo : ℤ) (m : ℕ) (hlo : |lo| < q) (hm : m < q) :
    Made 500 fun c => Draws n (fun _ => (fun x => 9 * x + lo + 4) <$> interval 0 m) c 2500 := by
  have e : ((fun x => 9 * x + lo + 4) <$> interval 0 m : PMF ℤ) =
      (unif (Fin (m + 1))).map fun v => ((9 * v.val : ℕ) : ℤ) + lit (lo + 4) := by
    simp only [interval, pmf_map, PMF.map_comp, Function.comp_def, lit]
    congr 1; funext v; push_cast; ring
  have h1 : (code (lo + 4)).size ≤ 28 := code_int (b := 24) (by have := Int.natCast_natAbs lo; simp only [q] at hlo; omega)
  have h2 : wd (m + 1) ≤ 24 := wd_lt (b := 23) (by simp only [q] at hm; omega)
  have : Fixed (m + 1) := ⟨⟩
  have s : Nat.size 9 = 4 := by decide +kernel
  rw [e]
  refine ⟨_, fun O v i => (Ex.alike (alike_map _ _) (Ex.map (s := fun _ => sized 40)
    (h := (inferInstance : Ex O.library 0 O.port _ (sample (unif (Fin (m + 1)))) _ _ _)) (h' := fun z => Ev.tight
      (inferInstance : Ev O.library _ (((9 * z.a.val : ℕ) : ℤ) + lit (lo + 4)) _ _ _) ((code_int (b := 27) ?_).trans (by decide))))).mono
      (fun _ _ => id) ?_, Sized.out.trans ?_⟩
  · have := z.a.isLt; have := Int.natCast_natAbs lo; simp only [q, lit] at *; omega
  · have := Nat.mul_le_mul_left (wd 9) h2
    simp only [wd_eq 9, s] at *; omega
  · simp only [wd_eq, s, Nat.size_zero, Nat.size_one] at *; omega
theorem boxes : Boxes := fun lo₁ lo₂ m₁ m₂ h₁ h₂ g₁ g₂ => by
  obtain ⟨c₁, d₁, s₁⟩ := box_draws (5 * 256) lo₁ m₁ h₁ g₁
  obtain ⟨c₂, d₂, s₂⟩ := box_draws (6 * 256) lo₂ m₂ h₂ g₂
  obtain ⟨M, hM, H⟩ := widens d₁ d₂
  refine ⟨M, by omega, fun O env matrix D => ⟨(H O env matrix D _ (by norm_num)).1, ?_⟩⟩
  rw [interval_nine, interval_nine, coefficients.1]
  exact (H O env matrix D _ le_rfl).2 _

/-! ## Tables -/
theorem bits_ex (O : Oracles) (v : Val) (k : ℕ) : Ex O.library 0 O.port v (sample (bitsLaw k)) (sized (k + 1))
    (.comp (.draw 1) (.pair (.num 0) (.num k))) (k + wd k + 4) := by
  refine ((Ex.coded (j := 1) (v := pair (num 0) (num k)) (l := bitsLaw k) (r := sized (k + 1)) ?_ fun x hx => ?_).after
    (c' := .pair (.num 0) (.num k)) rfl).mono (fun _ _ => id) ?_
  · rw [bitsLaw, PMF.map_comp]; rfl
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 u.isLt)⟩
  · change k + 1 + _ + 1 ≤ _; simp only [wd_eq, Nat.size_zero]; omega
theorem many_thresholds {l : List ℕ} {n k : ℕ} (len : l.length ≤ n) (hl : ∀ y ∈ l, y ≤ 2 ^ k) :
    many (sized (k + 2)) n l (code l) ∧ (code l).size ≤ n * (k + 3) + 1 := by
  have h : many (sized (k + 2)) l.length l (code l) := many_code fun y hy => sized_num.2 ⟨rfl, by
    have := Nat.size_le_size (hl y hy); rw [Nat.size_pow] at this; omega⟩
  exact ⟨h.le len, (code_of_many h).2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right (k + 3) len))⟩
/-- From a number and a list, the value that lookUp reads. -/
theorem lookUp_made (B : ℕ) (hB : B < q) : Made 200 fun c => ∀ E k (l : List ℕ) (u : ℕ) x w, many (sized (k + 2)) (2 * B) l x →
    sized (k + 1) u w → Ev E (pair x w) (lookUp l B u) (sized 40) c (2 * B * (2 * k + 110) + 340) := by
  have h1 : wd B ≤ 24 := wd_lt (b := 23) (by simp only [q] at hB; omega)
  have h2 : wd (2 * B) ≤ 25 := wd_lt (b := 24) (by simp only [q] at hB; omega)
  have : Fixed B := ⟨⟩
  apply Exists.intro
  refine ⟨fun E k l u x w p p' => ?_, ?_⟩
  · have : Has _ l x := ⟨p⟩; have : Has _ u w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair x w) (diff (l.countP fun y => decide (y ≤ u)) B) (sized _) _ _)
    refine (h.tight ((code_int (b := 24) ?_).trans (by decide))).le ?_
    · have := (List.countP_le_length (p := fun y => decide (y ≤ u)) (l := l)).trans p.1
      simp only [q, diff] at *; omega
    · clear h; rw [wd_eq (2 * B)] at *
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * B) (show _ ≤ 2 * k + 110 by omega)) _) _) _) _) le_rfl) _) ?_
      omega
  · exact Sized.out.trans (by simp only [wd_eq, Nat.size_zero, Nat.size_one] at *; omega)
theorem table_draws (n : ℕ) (ν : PMF ℤ) (B k : ℕ) (hB : B < q) :
    Made ((2 * B + 1) * (k + 3) + 230) fun c => Draws n (fun _ => tabled ν B k) c ((2 * B + 1) * (3 * k + 120) + 400) := by
  obtain ⟨h1, h2⟩ := many_thresholds (l := thresholds ν B k) (n := 2 * B) (k := k) (by simp [thresholds]) fun y hy => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact level_le ν B k _
  have : wd k ≤ k + 1 := wd_lt k.lt_two_pow_self
  refine ⟨_, fun O v i => (Ex.alike (alike_map _ _) (Ex.map (s := fun _ => sized 40) (h := bits_ex O _ k) (h' := fun z =>
    Ev.via (⟨_, _, run_quote _ _ _, h1, h2⟩ : Ev O.library _ (thresholds ν B k) _ (quote (code (thresholds ν B k))) _) (ev_snd z.ok)
      ((lookUp_made B hB).spec O.library k _ z.a)))).mono (fun _ _ => id) ?_, Sized.out.trans ?_⟩
  · nlinarith
  · simp only [wd_eq, Nat.size_zero, Nat.size_one] at *; nlinarith
theorem noise_claim : Noise := fun ν₁ ν₂ B k hB => by
  obtain ⟨c₁, d₁, s₁⟩ := table_draws (5 * 256) ν₁ B k hB
  obtain ⟨c₂, d₂, s₂⟩ := table_draws (6 * 256) ν₂ B k hB
  obtain ⟨M, hM, H⟩ := widens d₁ d₂
  refine ⟨M, by omega, fun O env matrix D => ⟨(H O env matrix D _ (by omega)).1, fun χ => ?_⟩⟩
  rw [← (H O env matrix D _ le_rfl).2 χ]
  refine (mlwe_near _ _ _ D).trans ((statDist_conv ..).trans ?_)
  refine (add_le_add (statDist_self χ).le (statDist_indep₂ ..)).trans ?_
  have a := statDist_tabled ν₁ B k; have b := statDist_tabled ν₂ B k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [mul_div_assoc (2816 : ℝ)]
  linarith
end Cost.Ladder
