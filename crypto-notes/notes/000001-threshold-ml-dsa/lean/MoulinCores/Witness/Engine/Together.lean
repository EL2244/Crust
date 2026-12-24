import MoulinCores.Witness.Engine.Deployed
import MoulinCores.Witness.Engine.Chained
import MoulinCores.Witness.Engine.Cheap

/-! # One deployment at the widths of the chains, and the sizes of the frame with counted circuits -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness

/-- **All premises of the bound for one deployment hold together,** at the widths of the chains. -/
theorem deployed_chained : chains.Serve chained ⟨2 ^ 67, 2 ^ 65⟩ ∧ ∃ F : Frame chained, F.most = 128 ∧ F.rings.Ok (bits 252) ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (Common.q ^ 11) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize wider t a) := ⟨_, _, roomy_resize wider (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  obtain ⟨e⟩ : Nonempty ((resize wider t a).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans (room.pairs.trans_eq (Fintype.card_prod _ _).symm))
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  obtain ⟨C', hC⟩ : ∃ C' : Finset chained.Party, #C' = chained.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := wider_setting t a (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  have z := wider_sized t a ∅ ⟨C', hC⟩
  refine ⟨⟨met.2, met.1, rfl, le_rfl, le_rfl⟩, resize wider t a, rfl, wider_rings _ _, fun read => ⟨Plain.plan e (fun _ => none, fun _ _ => default), met.2, wider_ok _ _, ⟨s.one, by decide⟩,
    ⟨s.field, s.char, s.order, s.free ()⟩, fun o _ => Plain.plan_ok (wider_ok _ _) room e _ o nofun,
    by norm_num, fun c => ?_⟩⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small z.1.two.symm
  · exact (SeedEngine.Witness.residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small (z.2 b).symm

/-- The frame with counted circuits has one slot, the terms in round 1 and the sizes of the claim in numbers. -/
theorem cheap_sized : let F := resize frame 13 (2 ^ 13)
    F.core.Counted ∧ Fintype.card F.Position = 1 ∧ F.wait = 0 ∧ ∀ C C', (F.setting C C').Sized 260 ∧
      2 ^ 256 ≤ residues F.short.check.Λ ∧ 2 ^ 256 ≤ residues F.long.check.Λ :=
  ⟨exists_core.choose_spec.2.2, Fintype.card_fin 1, rfl, fun C C' => ⟨(sized _ _ C C').1,
    le_of_le_of_eq (pow_le (m := 256) (by norm_num)) (words_residues 16).symm,
    le_of_le_of_eq (pow_le (m := 256) (by norm_num)) (words_residues 40).symm⟩⟩

/-- Each program on this frame ends within 100 rounds before the levels. -/
theorem depth_small (o : (resize frame 13 (2 ^ 13)).Order) : o.depth ≤ 100 := by
  obtain ⟨-, ⟨-, a, -⟩, -, b, -⟩ := core_sizes
  obtain ⟨-, ⟨-, c, -⟩, -⟩ := nonceCircuit_small.choose_spec.2
  obtain ⟨-, ⟨-, d, -⟩, -, ⟨-, e, -⟩, -⟩ := (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2
  unfold Order.depth Order.ready Order.sends
  change (match o.program with
    | .attempts => max (if o.Fresh then 5 else 0) (max (if o.Fresh then core.make.depth + 1 else 0) (0 + 1) + core.carry.depth)
    | .nonces => nonceCircuit_small.choose.gates.depth + 2
    | .kits => max (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose.toss.depth 2 + (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose.add.depth) ≤ 100
  cases o.program <;> simp only <;> (try split_ifs) <;> omega

end MoulinCores.Run.Witness
