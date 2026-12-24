import MoulinTables.Proof.Moment.Far
import MoulinTables.Proof.Moment.Segs

/-! # From runs to the whole line -/
noncomputable section
namespace MoulinTables.Moment
open Common Finset Real MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 1000
variable {S : Setup}

theorem good_append : ∀ {l m : List Seg}, Good S l → Good S m → Good S (l ++ m)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, good_append h.2 h'⟩
def linked (S : Setup) : ℤ → List Seg → Bool
  | _, [] => true
  | t, s :: l => decide (s.t = t ∧ 0 < s.v ∧ 2 * s.v ∣ S.wide ∧ s.T.length = S.spans.length) && linked S (t + s.n * S.wide) l
def stop (S : Setup) : ℤ → List Seg → ℤ | t, [] => t | t, s :: l => stop S (t + s.n * S.wide) l
def totals (S : Setup) : List Seg → List ℕ | [] => S.spans.map fun _ => 0 | s :: l => List.zipWith (· + ·) s.T (totals S l)
theorem forall₂_zip {α : Type} {P Q R : α → ℕ → Prop} (h : ∀ s a b, P s a → Q s b → R s (a + b)) :
    ∀ {l a b}, List.Forall₂ P l a → List.Forall₂ Q l b → List.Forall₂ R l (List.zipWith (· + ·) a b)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons x y, .cons z w => .cons (h _ _ _ x z) (forall₂_zip h y w)
theorem forall₂_mem {α : Type} {P : α → ℕ → Prop} : ∀ {l a}, List.Forall₂ P l a → ∀ s ∈ l, ∃ k ∈ a, P s k
  | _, _, .cons x y, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, x⟩
    · obtain ⟨k, a, b⟩ := forall₂_mem y s hs; exact ⟨k, List.mem_cons_of_mem _ a, b⟩
theorem covers_segs (hr : RunSound) (ok : S.Ok) : ∀ (l : List Seg) (t : ℤ), Good S l → linked S t l = true →
    S.Covers (Set.Ico (t / 2 ^ 14) (stop S t l / 2 ^ 14)) (totals S l)
  | [], t, _, _ => by
    rw [Setup.Covers, totals, List.forall₂_map_right_iff, List.forall₂_same]; simp [stop]
  | s :: l, t, g, e => by
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨rfl, v0, dv, len⟩, e⟩ := e
    refine forall₂_zip (fun x a b p q μ hμ δ d0 d1 => ?_) (hr S s.v s.n s.t s.T ok v0 dv len g.1) (covers_segs hr ok l _ g.2 e)
    refine ((lintegral_mono_set (t := _ ∪ _) fun m hm => ?_).trans (lintegral_union_le ..)).trans
      ((add_le_add (p μ hμ δ d0 d1) (q μ hμ δ d0 d1)).trans (le_of_eq ?_))
    · rcases lt_or_ge m ((s.t + s.n * S.wide) / 2 ^ 14) with c | c
      · exact .inl ⟨hm.1, c⟩
      · exact .inr ⟨by push_cast; exact c, hm.2⟩
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring

def edgeCheck (S : Setup) : Bool := (List.range S.masses.length).all (fun x => fits (S.a₁n * (x * x)) 0 S.a₁d &&
    decide (6 * S.masses.getD x 0 * upper (S.a₁n * (x * x)) 0 S.a₁d ≤ one * 2 ^ (if x = 0 then S.bits + 1 else S.bits + 2))) &&
  decide (one * 2 ^ (S.bits + 1) ≤ 10 * S.masses.getD S.last 0 * lower (S.a₁n * (S.last * S.last)) 0 S.a₁d ∧ S.last ≤ 26 ∧ 0 < S.last ∧ 0 < S.masses.getD 0 0)
theorem edge_of (he : ExpSound) (ok : S.Ok) (h : edgeCheck S = true) : S.Edge := by
  simp only [edgeCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨h, l1, l2, l3, l4⟩ := h
  have u := U_pos
  have ex (x : ℕ) : (((S.a₁n * (x * x) : ℕ) : ℝ) - (0 : ℕ)) / S.a₁d = S.a₁ * x ^ 2 := by rw [Setup.a₁]; push_cast; ring
  refine ⟨fun x => ?_, ?_, l2, by simpa [massOf] using l4⟩
  · by_cases c : x.natAbs < S.masses.length
    · obtain ⟨f, b⟩ := h _ c
      have e := (he _ _ _ ok.1).2 f
      rw [ex, Nat.cast_natAbs, Int.cast_abs, sq_abs] at e
      have b : (6 * S.masses.getD x.natAbs 0 * upper (S.a₁n * (x.natAbs * x.natAbs)) 0 S.a₁d : ℝ) ≤
        U * 2 ^ (if x.natAbs = 0 then S.bits + 1 else S.bits + 2) := by rw [← one_cast]; exact_mod_cast b
      have p : (2 : ℝ) ^ (if x.natAbs = 0 then S.bits + 1 else S.bits + 2) = 2 * 2 ^ (if x = 0 then S.bits else S.bits + 1) := by
        simp only [Int.natAbs_eq_zero]; split_ifs <;> ring
      rw [massOf, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rw [p] at b
      have := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 6 * S.masses.getD x.natAbs 0 by positivity)
      refine le_of_mul_le_mul_left ?_ u; nlinarith
    · rw [massOf, List.getD_eq_default _ _ (by omega)]; simp
  · have e := (he (S.a₁n * (S.last * S.last)) 0 _ ok.1).1
    rw [ex] at e
    have b : (U * 2 ^ (S.bits + 1) : ℝ) ≤ 10 * S.masses.getD S.last 0 * lower (S.a₁n * (S.last * S.last)) 0 S.a₁d := by
      rw [← one_cast]; exact_mod_cast l1
    rw [massOf, if_neg (by omega), Int.natAbs_natCast, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 10 * S.masses.getD S.last 0 by positivity)
    refine le_of_mul_le_mul_left ?_ u; nlinarith

theorem onePlace_of_runs (he : ExpSound) (hr : RunSound) {p : PMF ℤ} (hp : ∀ x, p x = .ofReal (massOf S.masses S.bits x)) {l : List Seg} (g : Good S l)
    {t : ℤ} {K m₁ last : ℕ} {v s Δ b D ρ r : ℝ} (checks : S.Ok ∧ linked S t l = true ∧ edgeCheck S = true ∧ (∀ k ∈ totals S l, k ≤ K) ∧
      t ≤ -(m₁ * 2 ^ 14) ∧ m₁ * 2 ^ 14 + S.gap ≤ stop S t l ∧ S.last = last)
    (nums : 0 < v ∧ 1 ≤ s ∧ 3 ≤ Δ ∧ S.a₁ = 1 / (2 * v) ∧ S.a₂ = (v + s) / (2 * v * s) ∧ S.c = (v + s) / (2 * v ^ 2) ∧
      v / ((v + s) * Δ) ≤ S.gap / 2 ^ 14 ∧ 0 < r ∧ r ^ 2 ≤ s * 6.283184 ∧ (K / 2 ^ 200 + Δ ^ 2 / 2 ^ 89) * (v + s) ≤ b * (v * r * Δ ^ 2) ∧
      196 ≤ D * Δ ∧ last + D ≤ m₁ ∧ 0 < ρ ∧ ρ ≤ 1 / 2)
    (hρ : 1 / ρ ≤ ∑ i ∈ range 16, (2 * S.a₂ * (m₁ - D - last)) ^ i / i.factorial)
    (far : ∀ y : ℝ, m₁ ≤ y → -(S.c * y ^ 2) - S.a₂ * (y - last) ^ 2 + 512 * S.a₂ * D * (y - last) + 1792 * ρ + 5.6 ≤ -63 - (y - m₁))
    (spans : ∀ n : ℕ, 1 ≤ n → n ≤ 196 → ∃ x ∈ S.spans, (x.n₀ : ℝ) / x.d ≤ n / Δ ∧ n / Δ ≤ x.n₁ / x.d) : OnePlace p v (s * Δ ^ 2) Δ b := by
  obtain ⟨ok, lk, ec, hK, t0, t1, rfl⟩ := checks
  obtain ⟨hv, hs, hΔ, a₁, a₂, c, gap, r0, r1, hb, hD, h1, ρ0, ρ1⟩ := nums
  have e := edge_of he ok ec
  have Δ0 : 0 < Δ := by linarith
  refine onePlace_of hp e.2.2.2 hv hs hΔ a₁ a₂ c gap (by positivity) (fun μ hμ n n0 n1 => ?_) r0 r1 hb
  obtain ⟨x, hx, x0, x1⟩ := spans n n0 n1
  obtain ⟨k, hk, mid⟩ := forall₂_mem (covers_segs hr ok l t g lk) x hx
  have mid := mid μ hμ _ x0 x1
  have n0' : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have n1' : (n : ℝ) ≤ 196 := by exact_mod_cast n1
  have y0 : 0 ≤ 2 * S.a₂ * (m₁ - D - S.last) := mul_nonneg (by linarith [a₂_nonneg S]) (by linarith)
  have hρ' : exp (-(2 * S.a₂ * (m₁ - D - S.last))) ≤ ρ := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) ρ0, ← one_div]; exact hρ.trans (sum_le_exp_of_nonneg y0 16)
  obtain ⟨lo, hi⟩ := ends_le (f := S.cost μ (n / Δ)) (H := S.gap / 2 ^ 14) (B := 63) (m₁ := m₁) (a := t / 2 ^ 14) (b := stop S t l / 2 ^ 14) (by positivity)
    (fun m hm => (cost_far hμ e (by positivity) (by rw [div_le_iff₀ Δ0]; linarith) h1 hρ' ρ1 hm).trans (exp_le_exp.2 (by
      have := far _ hm; rwa [sq_abs] at this))) (Nat.cast_nonneg _)
    (by have : (t : ℝ) ≤ -(m₁ * 2 ^ 14) := by exact_mod_cast t0
        linarith) (by have : (m₁ * 2 ^ 14 + S.gap : ℝ) ≤ stop S t l := by exact_mod_cast t1
                      linarith)
  have x : exp (-63) ≤ 1 / 2 ^ 90 := by
    have h1 : (2.718 : ℝ) ^ 63 ≤ exp 63 := by
      rw [show (63 : ℝ) = (63 : ℕ) * 1 by norm_num, exp_nat_mul]; gcongr; linarith [exp_one_gt_d9]
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; exact le_trans (by norm_num) h1
  calc _ = ∫⁻ m in Set.univ, S.peak μ (n / Δ) m := by simp
    _ ≤ ∫⁻ m in (Set.Iio ((t : ℝ) / 2 ^ 14) ∪ Set.Ico ((t : ℝ) / 2 ^ 14) ((stop S t l : ℝ) / 2 ^ 14)) ∪ Set.Ici ((stop S t l : ℝ) / 2 ^ 14), S.peak μ (n / Δ) m :=
        lintegral_mono_set fun m _ => by
          simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici]
          by_contra h; simp only [not_or, not_and, not_lt, not_le] at h; linarith [h.1.2 h.1.1, h.2]
    _ ≤ .ofReal (exp (-63)) + .ofReal ((n / Δ) ^ 2 * k / 2 ^ 200) + .ofReal (exp (-63)) :=
        (lintegral_union_le ..).trans (add_le_add ((lintegral_union_le ..).trans (add_le_add lo mid)) hi)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (k : ℝ) ≤ K := by exact_mod_cast hK k hk
        have e1 : (n / Δ) ^ 2 * (Δ ^ 2 / 2 ^ 89) = n ^ 2 / 2 ^ 89 := by field_simp
        have e2 : (n / Δ) ^ 2 * k / 2 ^ 200 ≤ (n / Δ) ^ 2 * (K / 2 ^ 200) := by rw [mul_div_assoc]; gcongr
        rw [mul_add, e1]; nlinarith

end MoulinTables.Moment
