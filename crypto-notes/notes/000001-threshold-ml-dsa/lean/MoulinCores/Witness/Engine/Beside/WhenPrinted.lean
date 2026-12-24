import MoulinCores.Witness.Engine.Beside.Printed
import MoulinCores.Witness.Engine.Beside.WhenMail

/-! # The row 17 of 25 of the specification meets the premises of `SignsWhenBeside` -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinCores.Run.Printed
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness Run.Witness Honest

/-- The premises of `SignsWhenBeside` hold for each corrupt set inside a set of `f` holders and each set of signers, and the pool and the nonces end with different
digests on each path. -/
def FitsBeside {p : Profile} {F : Frame p} (D : F.Deployment) : Prop := ∀ (C' : Sets p.Party p.f) (C : Finset p.Party), C ⊆ C'.1 → ∀ c lead,
  ∃ write back a₀ hash, let X := D.rules C C'; (∀ key, GoodKey key → Run.Mixed.Fit X (Common.q ^ 11) (bits 252) ⟨1, 1⟩ key a₀) ∧
    (∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) ∧ (∀ P r y, X.read P r (write r y) = some y) ∧
    Run.Mixed.ReadsBack X c write lead back ∧ (∀ k g d, Run.Mixed.Misses X c hash k g d) ∧ ∀ H T key hid g, GoodKey key →
      ∀ m ∈ (lawWith (Run.Mixed.both X ⟨1, 1⟩ hash H T key) (Run.Mixed.opening X c write lead back g) (Run.Mixed.begun F C C' key hid)).support, m.1.1 ≠ m.1.2.1
/-- **On some deployment that meets `Runs` and `RunsBeside`, the premises of `SignsWhenBeside` hold beside each corrupt set.** -/
theorem fits_beside : ∃ (t a n : ℕ) (D : (sized t a n).Deployment), Runs D ∧ RunsBeside D ∧ FitsBeside D := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 256 * (6 * 256) * 23 + 9 * 66 ≤ 2 ^ 24)⟩
  let F := resize frame t a
  let n := Fintype.card F.Spot + (F.core.make.depth + F.core.carry.depth + F.nonce.gates.depth + F.kit.toss.depth + F.kit.add.depth + 3) + 1
  obtain ⟨e⟩ : Nonempty ((sized t a n).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans ((roomy n room).pairs.trans_eq (Fintype.card_prod _ _).symm))
  obtain ⟨C₀, hC⟩ : ∃ C' : Finset printed.Party, #C' = printed.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := Nine.setting_ok t a n (C := ∅) (C' := ⟨C₀, hC⟩) (empty_subset _)
  have z := Nine.sizes t a n ∅ ⟨C₀, hC⟩
  obtain ⟨e'⟩ := exists_pairs (roomy n room) ∅ ⟨C₀, hC⟩
  obtain ⟨read, rd⟩ := deployed_reads (sized t a n) (.refl _)
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ (sized t a n).Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card (sized t a n).Dg = _ from z.1.digest]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  let plain (o : (sized t a n).Order) : (sized t a n).Order := { o with salt := fun _ => g 0, nonce := fun a => (g 0, a), pool := some (g 0) }
  have same (o : (sized t a n).Order) (x) : (full e' o).Checked x ↔ (o.products x).isSome := by
    rw [← Deploy.checked_iff (C := ∅) (C' := ⟨C₀, hC⟩) (L := { Plain.plan e (bundles e' o) o with panel := fun _ => univ })]
    have : (full e' o).role x = (o.program' (Plan.at ∅ ⟨C₀, hC⟩ { Plain.plan e (bundles e' o) o with panel := fun _ => univ })).role x := by cases x <;> rfl
    simp only [Program.Checked, Program.Opens, this]
  have ok := frame_ok t a n
  have good (o : (sized t a n).Order) : (Plain.plan e (bundles e' o) o).Ok o := Plain.plan_ok ok (roomy n room) e _ o fun x b h =>
    ⟨spare t a n o, (same o x).1 (bundle_spec h).1, fun y hy => (bundle_spec hy).2.2.1.trans (bundle_spec h).2.2.1.symm⟩
  let D : (sized t a n).Deployment := ⟨fun o => Plain.plan e (bundles e' (plain o)) (plain o), read⟩
  have small : Common.q ^ 11 ≤ 2 ^ 256 := by norm_num
  have fine : D.Ok (Common.q ^ 11) := by
    refine ⟨printed_ok, ok, ⟨s.one, by decide⟩, ⟨s.field, s.char, s.order, s.free ()⟩, fun o _ => ?_, by norm_num, fun c => ?_⟩
    · have h := good (plain o)
      exact ⟨h.panels, h.wide, h.narrow, h.trees, h.rows, h.blocks, h.folds, h.groups, h.bundles, h.tags, h.rings, h.fair⟩
    · rcases c with _ | _ | b
      · exact le_of_le_of_eq small z.1.two.symm
      · obtain ⟨m, ⟨-, h⟩, -⟩ := z.1.odd
        exact le_of_eq h.symm
      · exact le_of_le_of_eq small (z.2 b).symm
  refine ⟨t, a, n, D, ⟨fine, fun o x h => all_packed (F := F) ⟨ok.engine, ok.circuits, ok.coins, ok.lift, ok.roles, ok.holders, ok.points, ok.slots,
    ok.sizes, nofun⟩ (by omega) (by omega) Bool.toNat_le ((same (plain o) x).2 h), rd _, fun C' c => ?_, fun C' c lead => ?_⟩, fun C' C hC c => ?_, fun C' C hC c lead => ?_⟩
  rotate_right 2
  · obtain ⟨write, wr⟩ := rd D.plan C C'
    choose back bk using fun k => reads_back (e := e') (o := plain (order c k (g 0) fun _ => g 0)) (packer_reads t a)
    exact ⟨fun _ => write, back, ⟨0, (by norm_num : 0 < 256)⟩, g 1, fun lead msg => Run.Mixed.signsBeside _ _ C C' _ c _ _ _ _ lead back _ g msg
      ((deploys _ _ D _ fine).1 C C' hC) rfl (by norm_num) (rings_ok t a n) rfl le_rfl le_rfl inside (fun _ _ _ => rfl) wr fun k _ => bk k⟩
  · obtain ⟨write, wr⟩ := rd D.plan C C'
    choose back bk using fun k => reads_back (e := e') (o := plain (order c k (g 0) fun _ => g 0)) (packer_reads t a)
    have J := (deploys _ _ D _ fine).1 C C' hC
    obtain ⟨hash, hh, nm⟩ := Run.Mixed.misses_met (c := c) J (by norm_num) (by norm_num : 0 < 256) (fun _ _ => rfl) (g.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    have fit (key) (gk : GoodKey key) : Run.Mixed.Fit (D.rules C C') (Common.q ^ 11) (bits 252) ⟨1, 1⟩ key ⟨0, (by norm_num : 0 < 256)⟩ :=
      ⟨J, rfl, rings_ok t a n, rfl, le_rfl, le_rfl, (by norm_num : 5 ≤ 11), gk.2.2.1, gk.2.2.2⟩
    exact ⟨fun _ => write, back, _, hash, fit, fun _ _ _ => rfl, wr, fun k _ => bk k, hh, fun _ _ key _ g' gk =>
      Run.Mixed.paths_differ g' (fit key gk) (fun _ _ _ => rfl) wr (fun k _ => bk k) hh nm⟩
  all_goals
    obtain ⟨write, wr⟩ := rd D.plan ∅ C'
    choose back bk using fun k => reads_back (e := e') (o := plain (order c k (g 0) fun _ => g 0)) (packer_reads t a)
  swap
  · have J := (deploys _ _ D _ fine).1 ∅ C' (empty_subset _)
    obtain ⟨hash, hh⟩ := misses_met c J (by norm_num) (by norm_num : 0 < 256) fun _ _ => rfl
    exact ⟨fun _ => write, back, ⟨0, (by norm_num : 0 < 256)⟩, hash, fun key gk => ⟨J, rfl, rings_ok t a n, rfl, le_rfl, le_rfl, (by norm_num : 5 ≤ 11), gk.2.2.1,
      gk.2.2.2⟩, fun _ _ _ => rfl, wr, fun k _ => bk k, hh⟩
  exact ⟨fun _ => write, back, ⟨0, (by norm_num : 0 < 256)⟩, g 1, fun lead msg => signsOnEngine _ _ C' _ c _ _ _ _ lead back _ g msg
    ((deploys _ _ D _ fine).1 ∅ C' (empty_subset _)) rfl (by norm_num) (rings_ok t a n) rfl le_rfl le_rfl inside (fun _ _ _ => rfl) wr fun k _ => bk k⟩

end MoulinCores.Run.Printed
