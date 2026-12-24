import RimeEarned.Witness.Wins
/-! # Three rows at 2^44 attempts -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Real Common RimeCapped Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem found : ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∃ r ∈ Any.rows, r.number = x.1 ∧ r.Qa = 2 ^ 44 ∧ r.f1 = 1024 ∧ r.f2 = 1024 ∧ r.ns = r.K ∧
    1 ≤ x.2 ∧ r.Qa / x.2 ≤ r.Q ∧ 4 + (2 * r.shape.N + 3 * r.K + 7) * (4 * 1 + 1) ≤ 2 ^ 128 := by decide +kernel
theorem rowsLive : RowsLive := fun x hx => by
  obtain ⟨r, hr, n, a, f1, f2, ns, d, q, b⟩ := found x hx
  refine ⟨r, hr, n, a, fun C => ?_⟩
  intro t G κ
  have F : Any.Fit G κ r.shape.ℓ := Any.Rows.rowsFit r hr _ (Any.Wit.widest_sound r) C (1 / 2 ^ 60) 0
  have k : 0 ≤ κ.piece ∧ 0 < κ.nonce ∧ 0 ≤ κ.finer ∧ 0 < κ.d0 := by
    simp only [κ, Any.Ints.choice, Ints.choice]; norm_num
  obtain ⟨D, near, -, -, key, checks, -⟩ := Any.Wit.samplers_strong G κ k.1 k.2.1 k.2.2.1 k.2.2.2 ∅
  obtain ⟨I⟩ : Nonempty (Places r.m) := Early.nonempty_places F.row.1.sizes.2.2.1
  obtain ⟨c, ho⟩ : ∃ c : Challenge, c ∈ Ball := RimeCapped.Wit.exists_ball.elim fun _ h => ⟨_, h⟩
  obtain ⟨s1, s2, g, -⟩ := F.widths
  have m : (Any.Key.of 0 0 : Any.Key G) ∈ D.key.support := key 0 0 (fun _ => by
      rw [Any.exactPiece]
      split_ifs
      · exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, Any.Wit.zero_key, smul_zero _⟩
      · exact Any.Wit.zero_gauss₂ (by positivity) (by positivity))
    fun X => by have v := (F.sizes.2.2 _ X.2).2.2; exact Any.Wit.zero_gauss₂ (by positivity) (by positivity)
  have s := checks (fun _ _ => some (I, c)) fun _ _ => ⟨(I, c), rfl, ho⟩
  have p : (Any.Key.of 0 0 : Any.Key G).Passes fun _ _ => some (I, c) := fun i _ S _ => (Any.Wit.rest_zero i S).symm ▸ Any.Wit.widest_check r _
  refine ⟨Any.Wit.widest_sound r, ⟨?_, ?_, ns, by simp [price], .inl ⟨d, by simpa [price] using q⟩⟩, F,
    ⟨F.row.1, (RimeCapped.Wit.samplers G.ρ κ k.1 k.2.1 k.2.2.1 k.2.2.2).imp fun _ h => h.1⟩, D, near, fun u msg =>
    ⟨guessAny_counted D u _ _, b, fun w => lt_of_lt_of_le (ENNReal.toReal_pos ?_ ?_) (wins.2 G _ D Unit u false 0 w 0 msg)⟩⟩
  · show (1 - r.f1 / 2 ^ 10 : ℝ) = 0
    rw [f1]; norm_num
  · show (1 - r.f2 / 2 ^ 10 : ℝ) = 0
    rw [f2]; norm_num
  · exact (Any.Wit.mean_pos m (Any.Wit.mean_pos s (by rw [ind_pos ⟨rfl, p⟩]; exact zero_lt_one))).ne'
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)
end RimeEarned.Wit
