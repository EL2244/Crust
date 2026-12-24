import ExactSeeds.Joined.Proof.RunsTop
import ExactSeeds.Joined.Proof.Written
import ExactSeeds.Joined.Proof.KeyCountsGuess
/-! # The bounds at a factor for joined runs -/
set_option exponentiation.threshold 600
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Common.Regularity Fips204 Suite

theorem runsUnforgeable : RunsUnforgeable := by
  intro H expandA Γ G S h C Q L k r B m n ε fits batches runs keeps terms small
  have step (strong : Bool) := runsReduce H expandA Γ G S C Q k r strong B m n fits runs keeps
  have counts := keysCounted H Γ G S C r B m n keeps
  obtain ⟨B₀, e⟩ : ∃ B₀, guess H C r B = B₀ := ⟨_, rfl⟩
  rw [e] at step counts ⊢
  have u := writtenUnforgeable H expandA Γ G S.J h C Q L k B₀ n ε ⟨batches, runs, counts, terms⟩ small
  have pos : (0 : ℝ) ≤ r + 1 := by positivity
  have key {a e g t c : ℝ} (h : a ≤ e + g + t) : a + c ≤ c + e + g + t := by linarith
  exact ⟨(step false).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.1) pos)),
    (step true).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.2.1) pos)), u.2.2⟩
theorem wholeRunsUnforgeable : WholeRunsUnforgeable := by
  intro H expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n ok fits batches runs reads keeps price terms small
  have step (strong : Bool) :=
    wholeRunsReduce H expandA Γ G S Y P T F W C Q k r q apart δ η strong B m n ok fits batches runs reads keeps price
  have counts := wholeCounted H Γ G S Y P T F W C r q B m n keeps
  obtain ⟨B₀, e⟩ : ∃ B₀, toOne Y T F W H C r B = B₀ := ⟨_, rfl⟩
  rw [e] at step counts ⊢
  have u := writtenUnforgeable H expandA Γ G S.J h C Q L k B₀ n ε ⟨batches, runs, counts, terms⟩ small
  have pos : (0 : ℝ) ≤ r + 1 := by positivity
  have key {a e g t c d : ℝ} (h : a ≤ e + g + t) : a + c + d ≤ c + d + e + g + t := by linarith
  exact ⟨(step false).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.1) pos)),
    (step true).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.2.1) pos)), u.2.2⟩
theorem wholeRunsStandard : WholeRunsStandard := by
  intro X b Γ G S h Y P T F W C strong Q L M k r q apart δ η ε B m n pre solver ok fits batches runs reads keeps price terms small
    tries ball
  have step := wholeRunsReduce X.out _ Γ G S Y P T F W C Q k r q apart δ η strong B m n ok fits batches runs reads keeps price
  have old (names) := wholeReduces X.out _ Γ G S Y P T F W C Q k r q apart δ η strong B m n ok fits batches runs reads keeps names price
  have counts := wholeCounted X.out Γ G S Y P T F W C r q B m n keeps
  obtain ⟨B₀, e⟩ : ∃ B₀, toOne Y T F W X.out C r B = B₀ := ⟨_, rfl⟩
  rw [e] at step old counts ⊢
  have u := writtenStandard X b Γ G S.J h C strong Q L M k B₀ n ε pre solver ⟨batches, runs, counts, terms⟩ small tries ball
  have pos : (0 : ℝ) ≤ r + 1 := by positivity
  have key {a e g t c d : ℝ} (h : a ≤ e + g + t) : a + c + d ≤ c + d + e + g + t := by linarith
  exact ⟨step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.1) pos)),
    fun names => (old names).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (key u.1) pos)), u.2⟩
theorem wholeRunsAtDesign_of (hd : WrittenAtDesign) (hk : KeysSize) : WholeRunsAtDesign := by
  intro X Γ G S h Y P T F W C strong Q l l' r pairs apart δ η B m n pre solver ok key batches runs reads keeps price
    paired rings capped sized hQ cK cD cI cH fail few
  have top := wholeRunsReduce X.out (matrixOf X.G .least) Γ G S Y P T F W C Q _ r pairs apart δ η strong B m n ok key batches runs
    reads keeps price
  have counts := wholeCounted X.out Γ G S Y P T F W C r pairs B m n keeps
  have setup := SeedEngine.Setup.atSize P W (SeedEngine.Setup.Setting.above T S.X F (wholeRuns Y W X.out C (r + 1) Q strong B)) pairs
    cK cD cI cH fail few
  obtain ⟨B₀, e⟩ : ∃ B₀, toOne Y T F W X.out C r B = B₀ := ⟨_, rfl⟩
  rw [e] at top counts ⊢
  have one := hd X Γ G S.J h C strong Q l' B₀ n pre solver batches runs counts sized hQ
  obtain ⟨p, g, c⟩ := sized.batches 0
  have rowed : S.E.Rings l S.X.rowed := ⟨rings.1, fun x hx => ⟨(rings.2 x (key.rings.2.2.1 hx)).1,
    fun y hy => (rings.2 x (key.rings.2.2.1 hx)).2 y (key.rings.2.2.1 hy)⟩⟩
  have gen := (hk Γ G S 0 l l' m n paired rowed capped p g (batches 0).rings.2.2.1 sized.runs.1 c sized.runs.2.1
    sized.runs.2.2.1 sized.runs.2.2.2).1
  have calls : n.batch.hashes + n.hashes ≤ 2 ^ 129 := by
    have a : n.batch.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) c.1
    have b : n.hashes ≤ 2 ^ 128 := le_trans (Nat.le_add_right _ _) sized.runs.2.1
    omega
  have seed : ((n.batch.hashes + n.hashes : ℕ) : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 127 := by
    have : ((n.batch.hashes + n.hashes : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast calls
    calc _ ≤ (2 : ℝ) ^ 129 / 2 ^ 256 := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by norm_num
  have first {w a b t z u g v : ℝ} (h₁ : w < t + z + u) (h₂ : g < v) : w + a + b + g ≤ t + a + b + z + u + v := by linarith
  have each {a c e x y η : ℝ} (h₁ : a ≤ e + x) (h₂ : c ≤ y) : a + c + η ≤ e + y + η + x := by linarith
  exact ⟨top.trans (add_le_add (first setup gen) (mul_le_mul_of_nonneg_left (each one.1 seed) (by positivity))), one.2⟩
end ExactSeeds.Joined.Proof
