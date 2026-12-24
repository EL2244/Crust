import Rime.Mldsa87.Proof.Bound.Num
import Rime.Mldsa87.Stamped.Statement.Num
open Common Rime.Lemmas.OneRound Rime.Mldsa87.Constants
noncomputable section
set_option exponentiation.threshold 1200
namespace Rime.Mldsa87.Num
open Real Finset Shared.Games Shared.GamesRime Rime.Mldsa87.Stamped
open Rime.Num (pow_near exp_small zneg)
theorem sizes : ∀ e, Listed e → e.row.K ≤ 40 ∧ e.row.m ≤ 64 ∧ e.row.t ≤ 4 ∧ e.row.n ≤ 5 ∧ e.row.K * e.row.n ≤ 299 :=
  Listed.of (by decide +kernel) fun _ _ h => h
theorem holds : ∀ e, Listed e → e.Holds := fun e h => (Listed.of table_passes (fun _ _ h => h) e h).holds
theorem near_le : 1 ≤ Box.near ∧ Box.near ≤ 1 + 1 / 2 ^ 398 := by
  unfold Box.near ratio; rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 from zneg 400]
  exact ⟨by rw [le_div_iff₀ (by norm_num)]; norm_num, by rw [div_le_iff₀ (by norm_num)]; norm_num⟩
theorem conv_le : 1 ≤ Constants.conv ∧ Constants.conv ≤ 1 + 1 / 2 ^ 989 := by
  unfold Constants.conv; rw [show (2 : ℝ) ^ (-990 : ℤ) = 1 / 2 ^ 990 from zneg 990]
  exact ⟨one_le_exp (by norm_num), (exp_small le_rfl (by norm_num) (by norm_num)).trans (by norm_num)⟩
theorem cast_le' {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ b := Nat.cast_le.2 h
theorem one_le_peel (ρ : Row) (W : World ρ.n) : 1 ≤ Box.peel ρ W :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le near_le.1 conv_le.1))
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
theorem near : Near := by
  intro e he W hs ht
  obtain ⟨K, m, t, n, Kn⟩ := sizes e he
  have h4 : e.row.honest #W.C ≤ 4 := (min_le_left _ _).trans t
  have T := cast_le' ht; have K' := cast_le' K; have m' := cast_le' m; have n' := cast_le' n
  push_cast at T K' m' n'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have c : e.row.K * (W.qC + e.row.honest #W.C * W.qS) ≤ 2 ^ 74 :=
      (Nat.mul_le_mul K (Nat.add_le_add ht (Nat.mul_le_mul h4 hs))).trans (by norm_num)
    have c' := cast_le' c; push_cast at c'
    refine (pow_near (z := 1 / 2 ^ 324) (by linarith [near_le.1]) near_le.2 ?_ (by norm_num) (by norm_num)).trans (by norm_num)
    push_cast; exact (mul_le_mul_of_nonneg_right c' (by norm_num)).trans (by norm_num)
  · unfold Box.peel; dsimp only
    generalize e.row.honest #W.C = h at h4
    have h' := cast_le' h4; push_cast at h'
    have b : Box.near * Constants.conv ≤ 1 + 1 / 2 ^ 397 :=
      (mul_le_mul near_le.2 conv_le.2 (by linarith [conv_le.1]) (by norm_num)).trans (by norm_num)
    have b0 : 0 ≤ Box.near * Constants.conv := mul_nonneg (by linarith [near_le.1]) (by linarith [conv_le.1])
    have u : (Box.near * Constants.conv) ^ (h + 2) ≤ 1 + 1 / 2 ^ 390 :=
      (pow_near (z := 1 / 2 ^ 394) b0 b (by push_cast; nlinarith) (by norm_num) (by norm_num)).trans (by norm_num)
    have z : (2 : ℝ) ^ (-120 : ℤ) = 1 / 2 ^ 120 := zneg 120
    have w : (1 + (2 : ℝ) ^ (-120 : ℤ)) ^ h ≤ 1 + 1 / 2 ^ 117 := by
      rw [z]; exact (pow_near (z := 1 / 2 ^ 118) (by norm_num) le_rfl (by nlinarith) (by norm_num) (by norm_num)).trans (by norm_num)
    have c := cast_le' (Nat.mul_le_mul K hs)
    refine (pow_near (δ := 1 / 2 ^ 116) (z := 1 / 2 ^ 46) (by positivity)
      ((mul_le_mul u w (by positivity) (by norm_num)).trans (by norm_num)) ?_ (by norm_num) (by norm_num)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right c (by norm_num)).trans (by norm_num)
  · have k : Tok.kap e.row W.qC ≤ 1 / 2 ^ 9 + 1 / 2 ^ 21 := by
      unfold Tok.kap
      have a : (e.row.K : ℝ) * W.qC ≤ 40 * 2 ^ 68 := mul_le_mul K' (T.trans (by norm_num)) (by positivity) (by norm_num)
      have b : (e.row.m : ℝ) / 2 ^ 96 + e.row.K / 2 ^ 97 + e.row.K * W.qC / 2 ^ 396 ≤ 85 / 2 ^ 96 := by
        norm_num at a ⊢; linarith
      have := mul_le_mul (show (W.qC : ℝ) + 2 ≤ 2 ^ 68 + 2 by norm_num; linarith) b (by positivity) (by norm_num)
      norm_num at this ⊢; linarith
    have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 2 ^ 9 + 1 / 2 ^ 21) (by rw [abs_of_nonneg] <;> norm_num))).2
    refine (exp_le_exp.2 k).trans ?_
    norm_num at a ⊢; linarith
  · have c : (Share.drawn e.row W : ℝ) ≤ 2 ^ 68 * 299 := by
      exact_mod_cast (show Share.drawn e.row W ≤ 2 ^ 68 * 299 by unfold Share.drawn; rw [mul_assoc]; exact Nat.mul_le_mul ht Kn)
    refine (exp_small (y := 1 / 2000) ?_ (by norm_num) (by norm_num)).trans (by norm_num)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by norm_num)) (by norm_num))
      (by norm_num)).trans (by norm_num)

theorem past_le {y y' x : ℝ} (hx : 0 ≤ x) (h : y ≤ y') : (√y + x) ^ 2 ≤ (√y' + x) ^ 2 := by gcongr
theorem ending_le {L f k s x y z : ℝ} (hx : 0 ≤ x) (h : L ≤ f) :
    (√(k + 1 / 2 ^ 3799 + (√(L * (√(s + y) + x) ^ 2 + y) + x) ^ 2 + y) + x) ^ 2 + z ≤
      (√(k + 1 / 2 ^ 3799 + (√(f * (√(s + y) + x) ^ 2 + y) + x) ^ 2 + y) + x) ^ 2 + z :=
  add_le_add_left (past_le hx (add_le_add_left (add_le_add_right (past_le hx (add_le_add_left
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) _)) _) _)) _
theorem typed_le {l Λ a S p Z Z' : ℝ} (a2 : 2 ≤ a) (hl : l ≤ Λ) (S1 : S ≤ 1 + 1 / 2 ^ 300) (p0 : 1 ≤ p)
    (p1 : p ≤ 1 + 1 / 2 ^ 40) (Z0 : 0 ≤ Z) (hZ : Z ≤ Z') :
    S * (exp (l / a) * (p * Z) ^ (1 - 1 / a)) ≤ 1.001 * exp (Λ / a) * Z' ^ (1 - 1 / a) := by
  have θ0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  have u : p ^ (1 - 1 / a) ≤ 1 + 1 / 2 ^ 40 := ((rpow_le_rpow_of_exponent_le p0 θ1).trans_eq (rpow_one p)).trans p1
  have v := rpow_le_rpow Z0 hZ θ0
  have w : exp (l / a) ≤ exp (Λ / a) := exp_le_exp.2 (div_le_div_of_nonneg_right hl (by linarith))
  rw [mul_rpow (by linarith) Z0]
  calc _ = S * p ^ (1 - 1 / a) * exp (l / a) * Z ^ (1 - 1 / a) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul ((mul_le_mul S1 u (by positivity) (by norm_num)).trans (by norm_num)) w (exp_pos _).le
      (by norm_num)) v (rpow_nonneg Z0 _) (by positivity)
variable {ρ : Row} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn}
omit [Fintype Cn] [Nonempty Cn] in
theorem share_le (ok : O.Ok) : O.share ≤ 1 := by
  have a : (1 : ℝ) / 2 ^ ρ.eb ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  exact sub_le_self _ (div_nonneg (by linarith) (pow_nonneg (by linarith [ok.2.1]) _))
theorem far_nonneg : 0 ≤ (ρ.K : ℝ) * O.far ∧ 0 ≤ (ρ.K : ℝ) * O.farSum ∧ 0 ≤ O.lost :=
  ⟨mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg, mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
theorem pairT {v : Gains} {g : More} (pl : v.Plus) (bk : Back g) (N : ℕ) : 0 ≤ Tokens.xT O v g N ∧ 0 ≤ Tokens.eT O v g N :=
  ⟨add_nonneg (pl _ _ 0 _ far_nonneg.1).1 (bk _ _ _ far_nonneg.1).1, add_nonneg (pl _ _ 0 _ far_nonneg.1).2.1 (bk _ _ _ far_nonneg.1).2⟩
theorem pairP {v : Gains} {g : More} (pl : v.Plus) (bk : Back g) (N T : ℕ) : 0 ≤ Ideal.xP O v g N T :=
  add_nonneg (add_nonneg (pl _ _ T _ (by positivity)).2.2.1 (pl _ _ 0 _ far_nonneg.2.1).1) (bk _ _ _ far_nonneg.2.1).1
theorem tok_nonneg {n : ℕ} (w) {r : Tokens.Rates} (B : Tokens.Caller ρ n) {v : Gains} {g : More} (ok : O.Ok) (er : 0 ≤ r.err)
    (pl : v.Plus) (bk : Back g) (N : ℕ) : 0 ≤ Tokens.tok O w r B v g N := by
  have s0 := ok.2.2.le; have s1 := sub_nonneg.2 (share_le ok); have e := (pairT (O := O) pl bk N).2
  have l := (far_nonneg (O := O)).2.2
  have t : 0 ≤ r.total := sum_nonneg fun _ _ => abs_nonneg _
  have a : 0 ≤ Tokens.advA O w r B := mul_nonneg (by positivity) (abs_nonneg _)
  have b : 0 ≤ Tokens.advS O w B := mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  have c : 0 ≤ Tokens.advN O B := mul_nonneg (by positivity) (abs_nonneg _)
  have d : 0 ≤ Tokens.advU O B := mul_nonneg (by positivity) (abs_nonneg _)
  unfold Tokens.tok; positivity
theorem rate_nonneg (G : Setting) : 0 ≤ Box.passRate G := by unfold Box.passRate; split_ifs <;> positivity
theorem plain_holds : Plain := by
  intro e he W hs ht
  obtain ⟨S1, p1, k1, -⟩ := near e he W hs ht
  obtain ⟨f, -, l2, h2, -, hloss, draws, flip, -⟩ := holds e he
  intro _ C' Cn _ _ O w r B v g N ok er pl bk y hy p hp
  have hl := hloss #W.C W.qS hs y hy
  obtain ⟨a2, la⟩ : 2 ≤ p.1 ∧ e.row.loss #W.C W.qS p.1 ≤ p.2 / 100 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨l2, hl.1⟩, ⟨h2, hl.2⟩]
  intro n v₁ g₁ v₂ g₂ D
  have pl₁ : v₁.Plus := fun _ _ => pl _ _
  have pl₂ : v₂.Plus := fun _ _ => pl _ _
  have bk₁ : Back g₁ := fun _ _ => bk _ _
  have bk₂ : Back g₂ := fun _ _ => bk _ _
  have x1 := pairP (O := O) pl₁ bk₁ (N + 2) W.qC
  have x2 := (pairT (O := O) pl₂ bk₂ (N + 2)).1
  have t0 := tok_nonneg w ((Box.toTokens C').run B) ok er pl₂ bk₂ (N + 2)
  have u0 : 0 ≤ (W.qC : ℝ) * e.row.K * O.lost := mul_nonneg (by positivity) far_nonneg.2.2
  have Z0 : 0 ≤ Ideal.bound O D v₁ g₁ (N + 2) := add_nonneg (sq_nonneg _) (le_max_left _ _)
  have S0 : 0 ≤ Box.spread e.row W := pow_nonneg (by linarith [near_le.1]) _
  have ty := add_le_add (show deltaA ≤ 1 / 2 ^ 290 from (zneg 290).le)
    (typed_le (a := (p.1 : ℝ)) (by exact_mod_cast a2) la S1 (one_le_peel _ W) p1 Z0 (ending_le x1 flip))
  refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul (exp_le_exp.2 (draws _ ht)) (rpow_le_rpow
    (mul_nonneg (exp_pos _).le (add_nonneg (add_nonneg (sq_nonneg _) u0) t0)) ?_ (by norm_num))
    (rpow_nonneg (mul_nonneg (exp_pos _).le (add_nonneg (add_nonneg (sq_nonneg _) u0) t0)) _) (exp_pos _).le) _)
    (one_div_nonneg.2 (rate_nonneg _))
  rw [← add_assoc]
  exact mul_le_mul k1 (add_le_add_left (add_le_add_left (past_le x2 (add_le_add_left ty _)) _) _)
    (add_nonneg (add_nonneg (sq_nonneg _) u0) t0) (by norm_num)
theorem claims : Claims := ⟨numbers, near, plain_holds⟩
end Rime.Mldsa87.Num
