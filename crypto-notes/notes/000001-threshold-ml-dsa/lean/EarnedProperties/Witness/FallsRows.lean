import EarnedProperties.Witness.FallsPlay
import EarnedProperties.Witness.FallsPlayAny
/-! # The premises at three rows, for a caller that picks who falls -/
noncomputable section
namespace EarnedProperties.Wit
open Classical Finset Function Real Common RimeCapped Row RimeEarned
open RimeEarned.Wit (price)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

/-- If one draw can pass, the search can give a piece. -/
theorem search_some {ρ : Row} {D : RimeCapped.Draws ρ} (h : 0 < D.passRate) : ∃ y, some y ∈ (D.search 64).support := by
  have := (ENNReal.toReal_pos_iff.1 h).1.ne'
  rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at this
  obtain ⟨_ | ⟨x, l⟩, m, q⟩ := this
  · cases q
  obtain ⟨s, hs, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨_ | y, k, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  · simp [pure] at m
  by_cases c : ρ.check y s
  · exact ⟨_, RimeCapped.Wit.search_mem k hs c⟩
  · rw [Option.elim_some, if_neg c] at m
    obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases e
theorem found : ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∀ r ∈ Any.rows, r.number = x.1 → 2 ≤ r.T ∧
    4 + (2 * r.shape.N + 3 * r.K + 7) * (r.shape.N + 2) + (2 * r.shape.N + 3 * r.K + 7) * (4 * (r.shape.N + 2) + 1) ≤ 2 ^ 128 ∧ 4 * (r.shape.N + 2) ≤ 2 ^ 64 := by
  decide +kernel
theorem fallsLive : FallsLive := fun x hx => by
  obtain ⟨r, hr, n, a, base⟩ := RimeEarned.Wit.rowsLive x hx
  obtain ⟨two, b, b'⟩ := found x hx r hr n
  refine ⟨r, hr, n, a, two, fun C => ?_⟩
  intro t G κ
  obtain ⟨sound, E, F, ⟨F', -⟩, -⟩ := base C
  have k : 0 ≤ κ.piece ∧ 0 < κ.nonce ∧ 0 ≤ κ.finer ∧ 0 < κ.d0 := by
    simp only [κ, Any.Ints.choice, Ints.choice]; norm_num
  obtain ⟨I⟩ : Nonempty (Places r.m) := Early.nonempty_places F'.sizes.2.2.1
  obtain ⟨c, ho⟩ : ∃ c : Challenge, c ∈ Ball := RimeCapped.Wit.exists_ball.elim fun _ h => ⟨_, h⟩
  refine ⟨sound, E, F, F', ?_, ?_⟩
  · obtain ⟨D, near, -, -, key, checks, -⟩ := Any.Wit.samplers_strong G κ k.1 k.2.1 k.2.2.1 k.2.2.2 ∅
    obtain ⟨s1, s2, g, -⟩ := F.widths
    have m : (Any.Key.of 0 0 : Any.Key G) ∈ D.key.support := key 0 0 (fun _ => by
        rw [Any.exactPiece]
        split_ifs
        · exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, Any.Wit.zero_key, smul_zero _⟩
        · exact Any.Wit.zero_gauss₂ (by positivity) (by positivity))
      fun X => by have v := (F.sizes.2.2 _ X.2).2.2; exact Any.Wit.zero_gauss₂ (by positivity) (by positivity)
    have s := checks (fun _ _ => some (I, c)) fun _ _ => ⟨(I, c), rfl, ho⟩
    refine ⟨D, near, fun o pick msg hp => ⟨Many.chooser_counted _ _ _ _, b, b', lt_of_lt_of_le (ENNReal.toReal_pos ?_ ?_)
      ((Many.fallsWinAny G _ D false o 0 msg).1 pick hp)⟩⟩
    · exact (Any.Wit.mean_pos m (Any.Wit.mean_pos s (by
        rw [ind_pos ⟨rfl, fun _ i _ S _ => (Any.Wit.rest_zero i S).symm ▸ Any.Wit.widest_check r _⟩]; exact zero_lt_one))).ne'
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)
  · obtain ⟨D, near, pos⟩ := RimeCapped.Wit.samplers G.ρ κ k.1 k.2.1 k.2.2.1 k.2.2.2
    obtain ⟨y, hy⟩ := search_some (pos 0 (by
        rw [Row.piece, if_neg (show ¬ G.ρ.stock = true from Bool.false_ne_true)]
        exact Any.Wit.zero_gauss₂ (mul_pos (by norm_num) F'.pieces.1).ne' (mul_pos (by norm_num) F'.pieces.2.1).ne')
      (fun _ => some (I, c)) (fun _ => ⟨(I, c), rfl, ho⟩) (show (Any.Wit.widest r).check (real 0) _ from RimeCapped.Wit.real_zero ▸ Any.Wit.widest_check r _))
    refine ⟨D, y.1, near, fun o pick msg hp => ⟨One.chooser_counted _ _ _ _, fun w => lt_of_lt_of_le (ENNReal.toReal_pos ?_ ?_)
      ((One.fallsWin G.ρ _ D 0 w o y.1 msg).1 pick hp)⟩⟩
    · exact (Any.Wit.mean_pos (a := fun _ => some y) (RimeCapped.Wit.mem_each fun _ => hy) (by
        rw [ind_pos ⟨fun _ => y, every_some _, rfl⟩]; exact zero_lt_one)).ne'
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mean_ind_le_one _ _)
theorem fallsWin : FallsWin := One.fallsWin
theorem fallShows : FallShows := One.fallShows
theorem fallsPlay : FallsPlay := One.fallsPlay
theorem fallsWinAny : FallsWinAny := Many.fallsWinAny
theorem fallShowsAny : FallShowsAny := Many.fallShowsAny
theorem fallsPlayAny : FallsPlayAny := Many.fallsPlayAny
end EarnedProperties.Wit
