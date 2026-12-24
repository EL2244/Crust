import MoulinCores.Witness.Engine.When.Met
import MoulinCores.Witness.Engine.When.Mail
import MoulinCores.Proof.Engine.Rules

/-! # Serac on the engine: honest runs sign whenever the tests pass -/
namespace MoulinCores.Run
open Common SeedEngine SeedEngine.Setting Honest

theorem signsWhenOnRuns : SignsWhenOnRuns := fun p F C' X c a₀ g msg => ⟨coordinator_cut g msg, fun k ε N H T hash key t fit ap m hm => by
  obtain ⟨o, rid, e, cl⟩ := runs_closed programsGood fit ap g t m hm
  refine ⟨_, e, fun r hr => ?_⟩
  rw [e, ending] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [step_eq, after, show Honest.late = lateOn _ _ from funext fun x => by rcases x with _ | _ | _ <;> rfl] at hr
  convert signs_true x.2.2 msg fit (cl x hx) r hr using 2 with j
  cases (m.2.2.records rid).bind (·.priv j) <;> rfl⟩
theorem signsWhenOnEngine : SignsWhenOnEngine := fun p F C' X c write lead back a₀ g msg =>
  ⟨mail_cut _ _ _ _ _ a₀ g msg, fun k ε N H T hash key hid fit lay rd bk off m hm => by
    obtain ⟨g₀, g₁, b, e, cl⟩ := mail_closed programsGood g fit lay rd bk off m hm
    refine ⟨_, e, fun ne r hr => ?_⟩
    rw [e, mailEnding_eq] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    convert signs_true x.2.2 msg fit (cl ne x hx) r hr using 2 with j
    cases m.2.2.runs j 3 <;> rfl⟩
theorem testsMet : TestsMet := Honest.testsMet programsGood
open Classical Witness MoulinCores.Witness in
/-- **The premises of the two claims on the functionality hold together on the row 17 of 25 beside 8.** -/
theorem row_fits : ∃ F : Frame seventeen, ∀ C', ∃ (X : F.Rules ∅ C') (a₀ : F.Index) (_ : Fin 3 ↪ F.Dg),
    (∀ key, GoodKey key → Honest.Fit X (Common.q ^ 11) (bits 252) ⟨1, 1⟩ key a₀) ∧
    let x := 16 * ((Common.q - 1) / 2 ^ seventeen.r * (Honest.flat seventeen * 2 ^ (seventeen.r - seventeen.r₂)))
    x < Common.q ∧ (∀ i, seventeen.Inside i x) ∧ 2 * (49 * 4096 + 196) + seventeen.cellError + 2 * F.core.holders < 2 * 261888 := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  refine ⟨resize frame t a, fun C' => ?_⟩
  obtain ⟨layout, ok⟩ := layouts_exist (frame_ok _ _) room ∅ C' fun _ _ _ => none
  have sz := sized t a ∅ C'
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ (resize frame t a).Dg) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card (resize frame t a).Dg = _ from sz.1.digest]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  have x : 16 * ((Common.q - 1) / 2 ^ seventeen.r * (Honest.flat seventeen * 2 ^ (seventeen.r - seventeen.r₂))) = 4713984 := by decide +kernel
  have v : ((4713984 : ℕ) : Fq).val = 4713984 := by decide +kernel
  refine ⟨⟨layout, _⟩, ⟨0, by norm_num⟩, g, fun key gk => ⟨⟨seventeen_ok, frame_ok _ _, setting_ok _ _ (Finset.empty_subset _), ok, by norm_num, fun c => ?_⟩,
    rfl, rings_ok _ _, rfl, le_rfl, le_rfl, (by norm_num : 5 ≤ 11), gk.2.2.1, gk.2.2.2⟩, by rw [x]; norm_num, fun i => ?_, ?_⟩
  · rcases c with _ | _ | b
    · exact le_of_le_of_eq small sz.1.two.symm
    · exact sz.1.odd.choose_spec.1.2.ge
    · exact le_of_le_of_eq small (sz.2 b).symm
  · have := eight_short (eight.seat i).2
    rw [x, Profile.Inside, v]
    change eight.above _ + _ ≤ _ ∧ _ + eight.below _ + _ < 8380417
    omega
  · rw [show (resize frame t a).core.holders = 9 from core_holders]; decide +kernel

end MoulinCores.Run
