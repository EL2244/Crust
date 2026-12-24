import MoulinCores.Witness.Engine.Printed
import MoulinCores.Witness.Engine.Beside.Signs

/-! # The row 17 of 25 of the specification, beside corrupt parties on the messages of the engine -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinCores.Run.Printed
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness Run.Witness Honest

/-- For each corrupt set inside a set of `f` holders and each set of signers, the coordinator that plays the corrupt parties can sign. -/
def RunsBeside {p : Profile} {F : Frame p} (D : F.Deployment) : Prop := ∀ (C' : Sets p.Party p.f) (C : Finset p.Party), C ⊆ C'.1 →
  ∀ c, ∃ write back a₀ g, ∀ lead msg, 0 < (real (D.rules C C').profile).Pr
    (Run.Mixed.signing ⟨1, 1⟩ (Run.Mixed.coordinator (D.rules C C') ⟨1, 1⟩ c write lead back a₀ g msg) msg)
theorem runs_beside_of (beside : Run.Mixed.SignsBeside) : ∃ (t a n : ℕ) (D : (sized t a n).Deployment), Runs D ∧ RunsBeside D := by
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
    ok.sizes, nofun⟩ (by omega) (by omega) Bool.toNat_le ((same (plain o) x).2 h), rd _, fun C' c => ?_, fun C' c lead => ?_⟩, fun C' C hC c => ?_⟩
  rotate_right
  · obtain ⟨write, wr⟩ := rd D.plan C C'
    choose back bk using fun k => reads_back (e := e') (o := plain (order c k (g 0) fun _ => g 0)) (packer_reads t a)
    exact ⟨fun _ => write, back, ⟨0, (by norm_num : 0 < 256)⟩, g 1, fun lead msg => beside _ _ C C' _ c _ _ _ _ lead back _ g msg
      ((deploys _ _ D _ fine).1 C C' hC) rfl (by norm_num) (rings_ok t a n) rfl le_rfl le_rfl inside (fun _ _ _ => rfl) wr fun k _ => bk k⟩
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

/-- **On some deployment that meets `Runs`, a run on messages can sign beside corrupt parties that follow the steps,** for each corrupt set inside a set of eight holders and
each set of signers. The chance is positive and no more, with exact noise at the widths of the chains. -/
theorem runs_beside : ∃ (t a n : ℕ) (D : (sized t a n).Deployment), Runs D ∧ RunsBeside D :=
  runs_beside_of Run.Mixed.signsBeside
/-- For each set of signers, eight of them can be corrupt. -/
theorem eight_corrupt (c : printed.Crew) : ∃ (C' : Sets printed.Party printed.f) (C : Finset printed.Party),
    C ⊆ C'.1 ∧ #C = 8 ∧ C ⊆ printed.signers c := by
  obtain ⟨C, h, e⟩ := exists_subset_card_eq (s := printed.signers c) (n := 8) (by rw [show #(printed.signers c) = 17 from c.2]; norm_num)
  exact ⟨⟨C, e⟩, C, subset_rfl, e, h⟩

end MoulinCores.Run.Printed
