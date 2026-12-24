import ExactSeeds.Joined.Proof.KeysCore
import ExactSeeds.Joined.Proof.KeysEndsGame
import ExactSeeds.Joined.Proof.KeysEndsGuess
import ExactSeeds.Joined.Proof.KeyCountsHost
import ExactSeeds.Joined.Proof.KeysOneTop
import ExactSeeds.Prep.Main
/-! # Many keys from the engine reduce to one ideal key -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Finset Common Suite Keys
open scoped ENNReal

theorem few_mono {Q α β : Type} {R : Q → Type} {f : (c : Q) → R c → Option β} {m m' : ℕ} (h : m ≤ m') {p : Prog Q R α} {N}
    (hp : SeedEngine.Setting.Few f m p N) : SeedEngine.Setting.Few f m' p N := by
  induction p generalizing N with
  | ret a => exact le_trans hp h
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

theorem keysReduce : KeysReduce := by
  intro H E Γ G S C cap k r strong B m n f g keeps few
  obtain rfl := f.matrix
  have serves : S.π.Serves S.X := ⟨f.rings.1, f.rings.2.1, f.rings.2.2.1,
    fun x z hz => let ⟨a, b, c, d, _⟩ := f.programs x z hz; ⟨a, b, c, d⟩⟩
  have d := SeedEngine.realizes _ f.design.setting S.X _ (Prep.Key.Top.profile_ok f.design serves) k 1 f.rings.2.2.2.1
    f.rings.2.2.2.2 (.inl rfl) _ (play H C cap strong B) m (KeyCounts.play_counts H cap strong keeps)
  rw [SeedEngine.Setting.ideal, ← Env.law_serve, Prep.keyExact S.K S.π S.X f.design serves,
    Env.law_serve] at d
  have b0 := (statDist_nonneg _ _).trans d
  have calls : B.Calls (onKeys Sum.isLeft) (n.batch.hashes + n.hashes) :=
    (keeps.batchHashes.or keeps.hashes).of_le fun x => by
      rcases x with x | x
      · simp [onKeys]
      cases x with
      | under kid y => rcases y with (y | y) | y <;> simp [onKeys]
      | _ => simp [onKeys]
  have c := core Γ G S _ C k f g (worlds S H C cap strong) (single S H C cap strong)
    (fun rho s => (mirrored Γ G S H C cap strong rho s).some) B r _ (few_mono few keeps.keyNames) calls
  rw [← gameIs, sum_add_distrib, ← guessIs, sum_const, card_range, nsmul_eq_mul, ← mul_add] at c
  have a := (mean_le_add_excess ((SeedEngine.Setting.real S.X).law (play H C cap strong B)) _ ind_le_one).trans
    (add_le_add le_rfl (excess_le_ofReal d))
  rw [mean_ind_true, mean_ind_true] at a
  have top : ((n.batch.hashes + n.hashes : ℕ) : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have := toReal_le_add_ofReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩)) b0 (a.trans (add_le_add c le_rfl))
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) top, ENNReal.toReal_div, add_comm] at this
  rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_succ] at this
  exact this
end ExactSeeds.Joined.Proof
