import MoulinCores.Main
import MoulinCores.Witness.Engine.Nine
import SeedEngine.Witness.ProgramReslot

/-! # Serac's programs with the sides of ties in other slots -/
noncomputable section
namespace MoulinCores.Run.Witness
open Finset Classical SeedEngine SeedEngine.Witness MoulinCores.Witness

/-- **The sides may stand in any slots.** On each frame in bounds, the program of each request still meets the engine's rules with the side
of each tie in any slot. It has a link if a column is new. -/
theorem serac_reslot (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (hp : p.Ok) (hF : F.Ok)
    (hX : X.Ok) (hC : C ⊆ C'.1) (o : F.Order) (ho : o.size ≤ F.most) (f : (F.setting C C').Ties → F.Position) :
    let P := reslot (o.program' (X.layout o)) f
    P.Good (X.matching (o.program' (X.layout o))) X.profile ∧ (∀ ι, (P.side ι).slot = f ι) ∧
      ∀ c : F.Column, o.New c.1 (F.home c.2.1) → P.Linked := by
  have g := ((Main.programsGood p F C C' X hp hF hX hC).1.good (.inl o) (o.request (X.layout o)) (if_pos ho)).1
  refine ⟨(good_reslot g rfl (fun ι s x e => ?_) f).1, fun _ => rfl, fun c hc => ⟨o.dealer c, mem_image.2 ⟨c, by simpa using hc, rfl⟩⟩⟩
  show (if _ then _ else _ : (F.setting C C').Wire _).carried s x e = none
  split_ifs <;> rfl

/-- **On nine slots.** The row 17 of 25 beside 8 has a frame with nine slots that meets these premises. -/
theorem nine_reslot : ∃ F : Frame seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧ seventeen.Ok ∧ F.Ok ∧
    ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 → (F.setting C C').Ok ∧ (F.setting C C').Sized 256 ∧
      ∀ read, ∃ layout, Frame.Rules.Ok (F := F) (C := C) (C' := C') ⟨layout, read⟩ := by
  obtain ⟨F, most, -, nine, -, -, -, h⟩ := joined_nine
  have any (C C') (hC : C ⊆ C'.1) (read) := (h C C' hC).2.2 read
  obtain ⟨C', -⟩ : ∃ C' : Sets seventeen.Party seventeen.f, True := ⟨⟨_, (exists_subset_card_eq (s := univ) (by decide)).choose_spec.2⟩, trivial⟩
  obtain ⟨_, j, -⟩ := any ∅ C' (empty_subset _) fun _ _ _ => none
  refine ⟨F, most, nine, j.profile, j.frame, fun C C' hC => ⟨?_, (h C C' hC).1, fun read => ?_⟩⟩
  · exact (any C C' hC fun _ _ _ => none).choose_spec.1.setting
  · exact ⟨_, (any C C' hC read).choose_spec.1.rules⟩

end MoulinCores.Run.Witness
