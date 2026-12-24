import RimeCapped.Witness.Any.ControlClaims
import RimeCapped.Witness.Any.Samplers
/-! # A path on which the key, the nonces and the refinements are 0 -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Real Common Row
open RimeCapped.Wit (small smallChoice mem_each small_nonce small_finer small_places_zero rowKeys peak_ball)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {m : ℕ}

/-- The samplers can give the key 0, the nonce 0 and the refinement 0, and no test fails there on a challenge of weight 49. -/
structure ZeroPath (D : Draws G) (A : Mat) : Prop where
  short : D.short = pure false ∧ D.short' = pure false
  key : (Key.of 0 0 : Key G) ∈ D.key.support
  nonce : ∃ v ∈ D.coins.support, D.nonce A v = some 0
  finer : ∃ v ∈ D.coins.support, ∀ I, D.finer A 0 I v = some 0
  accept : ∃ v ∈ D.coins.support, ∀ I c, D.accept (theta (ρ := G.ρ) I c 0 0) v
  sets : ∃ keys I, ∀ e, places (ρ := G.ρ) A 0 keys e = some I
  offset : G.ρ.offset = 0
  check : ∀ s, G.check 0 s
  admits : ∀ I, ∀ c ∈ Ball, G.ρ.admits I c ∧ Peak G.ρ.P c

theorem real_zero' : real 0 = 0 := Prod.ext (funext fun _ => by simp [real]) (funext fun _ => by simp [real])
theorem nearest_zero' : nearest 0 = 0 := Prod.ext (funext fun _ => by simp [nearest, whole]) (funext fun _ => by simp [nearest, whole])
theorem piece_zero (U) : (Key.of 0 0 : Key G).piece U = 0 := rfl
theorem estimate_zero (X) : (Key.of 0 0 : Key G).estimate X = 0 := by simp [Key.of]
theorem rest_zero (i : Party G) (S : Signers G) : (Key.of 0 0 : Key G).rest i S = 0 := by
  simp only [Key.rest, piece_zero, estimate_zero, real_zero', smul_zero, sum_const_zero, sub_zero]
theorem answering_zero (i : Party G) (S : Signers G) : (Key.of 0 0 : Key G).answering i S = 0 := by
  simp only [Key.answering, piece_zero, nearest_zero', Prod.fst_zero, sum_const_zero]
theorem shown_zero : (Key.of 0 0 : Key G).shown = Key.of 0 0 := congrArg (Key.mk · _) (update_eq_self G.C (0 : PieceSet G → Pair))
theorem passes_zero {D : Draws G} {A} (Z : ZeroPath D A) (s : Checks G) : (Key.of 0 0 : Key G).Passes s :=
  fun i _ S _ => (rest_zero i S).symm ▸ Z.check _
theorem theta_zero {ρ : Row} (I : Places ρ.m) (c : Challenge) : theta I c 0 0 = -log ρ.M := by
  have z : ρ.shift c 0 = 0 := by
    rw [shift, turn, Prod.fst_zero, Prod.snd_zero, scale_zero, scale_zero, smul_zero, smul_zero]; rfl
  simp only [theta, nu, z, Row.inner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, zero_div, sum_const_zero, add_zero, sqrt_zero]
  norm_num
theorem zero_gauss₂ {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 ∈ (gauss₂ a b).support := by
  change 0 ∈ (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_each fun _ => Gauss.mem_support_gauss ha _ _, 0, mem_each fun _ => Gauss.mem_support_gauss hb _ _, rfl⟩
theorem zero_key : 0 ∈ Stock.key.support := by
  have box (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, rfl⟩
  change 0 ∈ (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, box 5, 0, box 6, rfl⟩

theorem zero_of (G : Sharing) (piece : 0 ∈ (exactPiece G).support) (noise : ∀ k ∈ G.sizes, 0 ∈ (exactNoise G k).support)
    (nonce : ∀ A, 0 ∈ (sure (G.ρ.coarse 0 G.ρ.NA A 0 0)).support) (finer : ∀ A I, some 0 ∈ (Row.finer (ρ := G.ρ) 0 A 0 0 0 I).support)
    (M : 1 ≤ G.ρ.M ∧ G.ρ.M ≤ 2 ^ 57) (sets : ∀ A, ∃ keys I, ∀ e, places (ρ := G.ρ) A 0 keys e = some I) (offset : G.ρ.offset = 0)
    (check : ∀ s, G.check 0 s) (admits : ∀ I, ∀ c ∈ Ball, G.ρ.admits I c ∧ Peak G.ρ.P c) :
    ∃ D : Draws G, D.Near smallChoice ∧ ∀ A, ZeroPath D A := by
  obtain ⟨D, near, s, s', key, -, a, b, v, mv, c⟩ := samplers_strong G smallChoice le_rfl (by norm_num [smallChoice]) le_rfl
    (by norm_num [smallChoice]) {0}
  refine ⟨D, near, fun A => ⟨⟨s, s'⟩, key 0 0 (fun _ => piece) fun X => noise _ X.2, a A 0 (mem_singleton_self _) (nonce A),
    b 0 (mem_singleton_self _) A (fun _ => some 0) (finer A), ⟨v, mv, fun I x => c _ ?_⟩, sets A, offset, check, admits⟩⟩
  rw [theta_zero, exp_neg, exp_log (zero_lt_one.trans_le M.1), ← one_div]
  exact le_min (by norm_num [smallChoice]) (one_div_le_one_div_of_le (zero_lt_one.trans_le M.1) M.2)
theorem small_sets (hm : m ≤ 256) (A : Mat) : ∃ keys I, ∀ e, places (ρ := small m) A 0 keys e = some I :=
  let ⟨I, h⟩ := Option.isSome_iff_exists.1 (small_places_zero hm A ⟨0, one_pos⟩)
  ⟨_, I, fun e : Fin 1 => Subsingleton.elim (⟨0, one_pos⟩ : Fin 1) e ▸ h⟩
theorem grid_piece (C) : 0 ∈ (exactPiece (grid m C)).support :=
  zero_gauss₂ (show (1024 * √2 * (8 / 5) : ℝ) ≠ 0 by positivity) (show (1024 * √2 * (8 / 5) : ℝ) ≠ 0 by positivity)
theorem grid_noise (C k) : 0 ∈ (exactNoise (grid m C) k).support :=
  zero_gauss₂ (show (1024 * √5 * (8 / 5) : ℝ) ≠ 0 by positivity) (show (1024 * √5 * (8 / 5) : ℝ) ≠ 0 by positivity)
theorem grid_check (C s) : (grid m C).check 0 s := by
  change 0.021 * energy (0 : Vec 5 ℝ) + 0.18 * energy (0 : Vec 6 ℝ) ≤ (1400 : ℝ)
  simp [energy]
theorem zero_grid (hm : m ≤ 256) (C) : ∃ D : Draws (grid m C), D.Near smallChoice ∧ ∀ A, ZeroPath D A :=
  zero_of _ (grid_piece C) (fun k _ => grid_noise C k) (small_nonce (m := m)) (small_finer (m := m))
    (show (1 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 2 ^ 57 by norm_num) (small_sets hm) rfl (grid_check C) fun _ _ h => ⟨h, peak_ball h⟩
theorem zero_long (hm : m ≤ 256) (C) : ∃ D : Draws (long m C), D.Near smallChoice ∧ ∀ A, ZeroPath D A :=
  zero_of _ (grid_piece (m := m) C) (fun k _ => grid_noise (m := m) C k) (small_nonce (m := m)) (small_finer (m := m))
    (show (1 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 2 ^ 57 by norm_num) (small_sets hm) rfl (grid_check (m := m) C) fun _ _ h => ⟨h, peak_ball h⟩
theorem zero_stock (hm : m ≤ 256) (C) : ∃ D : Draws (stock m C), D.Near smallChoice ∧ ∀ A, ZeroPath D A :=
  zero_of _ ((PMF.mem_support_map_iff _ _ _).2 ⟨0, zero_key, smul_zero _⟩) (fun _ h => nomatch h) (small_nonce (m := m)) (small_finer (m := m))
    (show (1 : ℝ) ≤ 50 ∧ (50 : ℝ) ≤ 2 ^ 57 by norm_num) (small_sets hm) rfl (fun _ => trivial) fun _ _ h => ⟨h, peak_ball h⟩
end RimeCapped.Any.Wit
