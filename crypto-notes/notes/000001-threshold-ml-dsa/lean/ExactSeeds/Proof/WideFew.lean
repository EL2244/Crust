import ExactSeeds.Proof.WidePlan
import ExactSeeds.Proof.WideToolsEnv
/-! # The frequencies that live in at most 128 slots

Each number of slots adds at most `2^-229` to the mean of the sum of moduli. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace ExactSeeds.Proof.Wide
open Classical Finset Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem shape_far : Shape (dir 1047552) := shape_dir (by norm_num) (by norm_num [q])
theorem shape_gate : Shape (dir 1024) := shape_dir (by norm_num) (by norm_num [q])
theorem shape_envY : Shape envY := shape_mix (by norm_num) (by norm_num) shape_far
theorem shape_envW : Shape envW := shape_mix (by norm_num) (by norm_num) shape_gate

theorem envY_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 100000) {d : ℝ} (hd : 8380417 / (3.14 * 1047552 * r) + 1 / 1024 ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : envY x ≤ d :=
  mix_le_wide (by norm_num) (by norm_num [q]) (by norm_num) r0 r1 (by exact_mod_cast hd) x h
theorem envW_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 100000) {d : ℝ} (hd : 8380417 / (3.14 * 1024 * r) + 15347 / 523776 ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : envW x ≤ d :=
  mix_le_wide (by norm_num) (by norm_num [q]) (by norm_num) r0 r1 (by exact_mod_cast hd) x h

theorem envY_near (x : Fq) (h : x.valMinAbs.natAbs ≤ 5) :
    envY x ≤ lobe 252650000000000 2068000000000 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 5 := by exact_mod_cast h
  have a := dir_le_near dirichlet (W := 1047552) (x := x) (by norm_num) (by norm_num [q]) (by push_cast; linarith) (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  unfold envY mix
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  push_cast at a ⊢
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

theorem envW_near (x : Fq) (h : x.valMinAbs.natAbs < 16 * 325) :
    envW x ≤ lobe 234560000 2 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 5200 := by exact_mod_cast h.le
  have a := dir_le_near dirichlet (W := 1024) (x := x) (by norm_num) (by norm_num [q]) (by push_cast; linarith) (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  unfold envW mix
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  push_cast at a ⊢
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

theorem highY : power envY 64 ≤ 1.41 ∧ power envY 42 ≤ 1.73 ∧ power envY 32 ≤ 1.99 ∧ power envY 16 ≤ 2.79 := by
  have g := power_le_lobe shape_envY (N := 5) (by norm_num) envY_near
    (fun x h => envY_from (r := 6) (by norm_num) (by norm_num) (by norm_num) x h)
    (fun x h => envY_from (r := 21) (by norm_num) (by norm_num) (by norm_num) x h)
  exact ⟨(g 64 20 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 42 36 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 32 49 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 16 89 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩

theorem highW : power envW 64 ≤ 1465 ∧ power envW 42 ≤ 1802 ∧ power envW 32 ≤ 2060 ∧ power envW 16 ≤ 2897 := by
  have g := power_le_steps shape_envW (h := 16) (K := 325) (K' := 640) (k := 26064000000000000000)
    (c := 293100000000000) (d := 0.285) (by norm_num) (by norm_num) (by norm_num) envW_near
    (fun r r0 r1 => envW_from (by omega) (by omega) (by
      have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have e : (8380417 : ℝ) / (3.14 * 1024 * r) ≤ 2606.4 / r := by
        rw [← div_div]; gcongr; norm_num
      have e' : (((26064000000000000000 : ℕ) : ℝ) / r + (293100000000000 : ℕ)) / 10 ^ 16 = 2606.4 / r + 0.02931 := by
        push_cast; ring
      rw [e']
      exact add_le_add e (by norm_num))) (by norm_num)
  exact ⟨(g 64 4577 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 42 5629 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 32 6435 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (g 16 9050 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩

theorem sumsFar : power (dir 1047552) 4 ≤ 5.334 ∧ power (dir 1047552) 2 ≤ 8.00001 ∧ power (dir 1047552) 1 ≤ 137.1 := by
  obtain ⟨a, b, c⟩ := dir_sums (W := 1047552) (by norm_num) (by norm_num [q])
  exact ⟨a.trans (by norm_num), b.trans (by norm_num), c.trans (by norm_num)⟩
theorem sumsGate : power (dir 1024) 4 ≤ 5456.01 ∧ power (dir 1024) 2 ≤ 8184.001 ∧ power (dir 1024) 1 ≤ 139130 := by
  obtain ⟨a, b, c⟩ := dir_sums (W := 1024) (by norm_num) (by norm_num [q])
  exact ⟨a.trans (by norm_num), b.trans (by norm_num), c.trans (by norm_num)⟩

theorem lowY : power envY 4 ≤ 5.4 ∧ power envY 2 ≤ 16.3 := by
  obtain ⟨a, b⟩ := mix_powers shape_far (c := 1 / 1024) (by norm_num) (by norm_num) sumsFar.1 sumsFar.2.1 sumsFar.2.2
  exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩
theorem lowW : power envW 4 ≤ 5800 ∧ power envW 2 ≤ 23100 := by
  obtain ⟨a, b⟩ := mix_powers shape_gate (c := 15347 / 523776) (by norm_num) (by norm_num) sumsGate.1 sumsGate.2.1
    sumsGate.2.2
  exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩

theorem level_few (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h128 : #J ≤ 128) :
    (total envY J / q ^ #J) ^ 5 * (total envW J ^ 6 - 1) ≤ levelAt 229 #J := by
  obtain ⟨g64, g42, g32, g16⟩ := highY
  obtain ⟨f64, f42, f32, f16⟩ := highW
  obtain ⟨g4, g2⟩ := lowY
  obtain ⟨f4, f2⟩ := lowW
  have G := shape_envY
  have F := shape_envW
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  by_cases c5 : #J ≤ 5
  · have split {s r b m : ℕ} {c δ y w : ℝ} (e : #J = s) (large : Large s r b) (hy : power envY m ≤ y)
        (hw : power envW m ≤ w) (h : 0 < r ∧ r ≤ 100000 ∧ 0 < m ∧ m * s ≤ 256)
        (h' : 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ 8380417 / (3.14 * 1024 * r) + 15347 / 523776 ≤ δ * c)
        (fin : (y ^ s / q ^ s) ^ 5 * ((1 + δ ^ b * (w + q * c ^ m) ^ s) ^ 6 - 1) ≤ levelAt 229 s) :
        (total envY J / q ^ #J) ^ 5 * (total envW J ^ 6 - 1) ≤ levelAt 229 #J := by
      obtain ⟨r0, r1, m0, ms⟩ := h
      obtain ⟨c0, c1, δ0, δ1, hδ⟩ := h'
      have w0 := (power_nonneg F m).trans hw
      rw [e]
      exact (few_le G F (total_le G e m0 ms hy) (one (by positivity))
        (total_le_split F large r0 c0 c1 δ0 δ1 (envW_from r0 r1 hδ) m0 ms hw e)).trans fin
    obtain c | c | c | c | c : #J = 1 ∨ #J = 2 ∨ #J = 3 ∨ #J = 4 ∨ #J = 5 := by omega
    · exact split (c := 1) (δ := 0.067) c large_one_slot g64 f64 (by norm_num) (by norm_num) (by norm_num [q, levelAt])
    · exact split (c := 0.85) (δ := 0.109) c large_two_slots g64 f64 (by norm_num) (by norm_num)
        (by norm_num [q, levelAt])
    · exact split (c := 0.83) (δ := 0.086) c large_three_slots g64 f64 (by norm_num) (by norm_num)
        (by norm_num [q, levelAt, Nat.factorial])
    · exact split (c := 0.82) (δ := 0.1746) c large_four_slots g64 f64 (by norm_num) (by norm_num)
        (by norm_num [q, levelAt, Nat.factorial])
    · exact split (c := 0.73) (δ := 0.106) c large_five_slots g42 f42 (by norm_num) (by norm_num)
        (by norm_num [q, levelAt, Nat.factorial])
  by_cases c6 : #J ≤ 6
  · exact (many_le G F (by norm_num) (by omega) g42 f42).trans (pow_le_levelAt (s₀ := 6) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c8 : #J ≤ 8
  · exact (many_le G F (by norm_num) (by omega) g32 f32).trans (pow_le_levelAt (s₀ := 7) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c16 : #J ≤ 16
  · exact (many_le G F (by norm_num) (by omega) g16 f16).trans (pow_le_levelAt (s₀ := 9) (by omega) (by omega)
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c64 : #J ≤ 64
  · exact (many_le G F (by norm_num) (by omega) g4 f4).trans (pow_le_levelAt (s₀ := 17) (by omega) c64
      (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  · rw [levelAt, if_neg c64]
    exact (many_le G F (by norm_num) (by omega) g2 f2).trans ((pow_le_pow_of_le_one (by positivity) (by norm_num [q])
      (show 65 ≤ #J by omega)).trans (by norm_num [q]))

theorem mean_few : 𝔼 A, few A ≤ 128 / 2 ^ 229 := by
  refine (partMean 1 128 envY envW (levelAt 229) shape_envY shape_envW one_pos level_few).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun s _ => choose_levelAt 229 s).trans_eq ?_
  rw [Nat.card_Icc]
  norm_num
end ExactSeeds.Proof.Wide
