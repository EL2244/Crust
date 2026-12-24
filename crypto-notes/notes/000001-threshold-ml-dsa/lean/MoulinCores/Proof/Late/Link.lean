import MoulinCores.Proof.Late.LinkKeeps

/-! # The flat vault is the code on cells -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {key : Key}

theorem law_pure {α : Type} (a : α) (T : Cells p) : lawWith (ro (Cell.law key)) (pure a : OnCells p α) T = .pure (a, T) := rfl

namespace Link
variable {s : Pub p} {V : Vault p} {T : Cells p} (h : Link key s V T)
include h
theorem stepNonce {n known} (al : s.seen.Allows N (.nonce n known)) : LinkStep N key (.nonce n known) s V T := by
  unfold LinkStep
  rw [flat_allowed V al, onCells_allowed N key _ _ _ T al, atBirth, touch_none key (h.noNonce n al), Cell.law, PMF.map_comp, PMF.bind_map]
  show Coupled _ 1 0 ((table.bind fun x => (unif _).bind fun r => PMF.pure _).map _) _
  rw [PMF.map_bind]
  refine coupled_binds _ fun x _ => ?_
  simp only [Function.comp_def, Pub.body, atLastEntry, lawWith_sample, law_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map]
  refine coupled_seq (coupled_unif (Equiv.subLeft ((fun i => (cross x key.2.1 i : Short)) - ∑ U, known U))) ?_
  rintro r _ rfl
  exact Coupled.pure ⟨rfl, rfl, h.keepsNonce al x _ r (by simp)⟩
theorem stepKit {κ known} (al : s.seen.Allows N (.kit κ known)) : LinkStep N key (.kit κ known) s V T := by
  unfold LinkStep
  rw [flat_allowed V al, onCells_allowed N key _ _ _ T al, atBirth, lawWith_seq, touch_none key (h.noKit κ al).1, Cell.law, PMF.map_comp,
    PMF.bind_map, PMF.bind_bind]
  show Coupled _ 1 0 (((unif _).bind fun f => (coin p.k).bind fun E => PMF.pure _).map _) _
  rw [PMF.map_bind]
  refine coupled_binds _ fun f _ => ?_
  simp only [Function.comp_def]
  rw [touch_none key ((off (by simp)).trans (h.noKit κ al).2), Cell.law, PMF.map_comp]
  simp only [Function.comp_def, Pub.body, atLastEntry, law_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  exact coupled_binds _ fun E _ => Coupled.pure ⟨trivial, rfl, h.keepsKit al f E⟩
theorem stepBlock {b v} (al : s.seen.Allows N (.block b v)) : LinkStep N key (.block b v) s V T := by
  unfold LinkStep
  rw [flat_allowed V al, onCells_allowed N key _ _ _ T al, atBirth, touch_none key (h.noCore b v al), Cell.law, PMF.map_comp, PMF.bind_map,
    coreLaw, PMF.bind_bind]
  show Coupled _ 1 0 (((unif _).bind fun ξ => (p.coins v ξ).bind fun ω => PMF.pure _).map _) _
  simp only [Function.comp_def, Pub.body, atLastEntry, law_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  exact coupled_binds _ fun ξ _ => coupled_binds _ fun ω _ => Coupled.pure ⟨trivial, rfl, h.keepsBlock al (ξ, ω)⟩
theorem stepStart {a π} (al : s.seen.Allows N (.start a π)) : LinkStep N key (.start a π) s V T := by
  unfold LinkStep
  rw [flat_allowed V al, onCells_allowed N key _ _ _ T al, atBirth, touch_none key (h.noPlan a al.1), Cell.law, PMF.map_comp, PMF.bind_map]
  show Coupled _ 1 0 (((unif _).bind fun U => PMF.pure _).map _) _
  simp only [Function.comp_def, Pub.body, atLastEntry, law_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  exact coupled_binds _ fun U _ => Coupled.pure ⟨trivial, rfl, h.keepsStart al U⟩
theorem stepRound {a J υ v} (al : s.seen.Allows N (.round a J υ v)) : LinkStep N key (.round a J υ v) s V T := by
  unfold LinkStep
  rw [flat_allowed V al, onCells_allowed N key _ _ _ T al]
  show Coupled _ 1 0 ((PMF.pure _).map _) _
  simp only [atBirth, Pub.body, atLastEntry, law_pure, PMF.pure_map, PMF.pure_bind]
  exact Coupled.pure ⟨trivial, rfl, h.keepsRound al _ _ rfl rfl⟩
theorem stepEnter {a j R u} (al : s.seen.Allows N (.enter a j R u)) : LinkStep N key (.enter a j R u) s V T := by
  have pl := h.sound.plan_of_honest al.1
  have ne : s.seen.entered a ≠ (s.seen.plan a).honest := fun e => al.2 (e ▸ al.1)
  obtain ⟨e1, e2, e3⟩ := h.plan a pl
  have ent (d) : (s.note (.enter a j R u) d).seen.entered a = insert j (s.seen.entered a) := update_self ..
  have iff (d) : (s.note (.enter a j R u) d).seen.entered a = ((s.note (.enter a j R u) d).seen.plan a).honest ↔
      insert j (s.seen.entered a) = (s.seen.plan a).honest := by rw [ent]; rfl
  unfold LinkStep
  rw [flat_allowed V al, onCells_allowed N key _ _ _ T al]
  simp only [atBirth, Pub.body, law_pure, PMF.pure_bind, lawWith_sample, PMF.bind_map, Function.comp_def, atLastEntry]
  by_cases last : insert j (s.seen.entered a) = (s.seen.plan a).honest
  · let c : Vec 6 Fq := fun i => ((V.tries a).dither.modq i - Pub.residue (kept s V a) i) * 16⁻¹
    have cell (Ω : Vec 6 Fq) : (s.note (.enter a j R u) (Ω + (c + R - (V.tries a).terms))).noiseCell a
        (V.nonces (s.seen.plan a).nonce).x (V.tries a).dither (kept s V a) =
        .noi a (s.seen.plan a) (s.seen.moves a + u) (V.nonces (s.seen.plan a).nonce).x Ω := by
      have : s.seen.error a + (Ω + (c + R - (V.tries a).terms)) - R - c = Ω := by rw [h.terms a pl ne]; abel
      have b : (s.note (.enter a j R u) (Ω + (c + R - (V.tries a).terms))).base a =
          s.seen.error a + (Ω + (c + R - (V.tries a).terms)) - R := by simp only [Pub.note, Seen.note, update_self, if_pos last]
      have m : (s.note (.enter a j R u) (Ω + (c + R - (V.tries a).terms))).seen.moves a = s.seen.moves a + u := update_self ..
      rw [Pub.noiseCell, b, m]
      exact congrArg _ this
    rw [flatAnswer, if_pos (by rw [e1, e2]; exact last)]
    show Coupled _ 1 0 (((unif _).bind fun Ω => (smoothed _ _ _).bind fun z => (given _ _).bind fun y => PMF.pure _).map _) _
    rw [PMF.map_bind]
    refine coupled_seq (coupled_unif (Equiv.addRight (c + R - (V.tries a).terms))) ?_
    intro Ω d hd
    obtain rfl : Ω + (c + R - (V.tries a).terms) = d := hd
    have r1 : lawWith (ro (Cell.law key)) (Late.cell ((s.note (.enter a j R u) (Ω + (c + R - (V.tries a).terms))).xCell a)) T = _ :=
      cell_some key (h.xCell pl).1
    have r2 : lawWith (ro (Cell.law key)) ((s.note (.enter a j R u) (Ω + (c + R - (V.tries a).terms))).cores a univ) T = _ :=
      h.cores_univ pl
    rw [if_pos ((iff _).2 last), lawWith_seq, r1, PMF.pure_bind, lawWith_seq, r2, PMF.pure_bind, lawWith_seq, cell_some key e3,
      PMF.pure_bind, cell, touch_none key (h.noNoise a (.inr ne) _ _ _ _), Cell.law, PMF.map_comp, PMF.map_comp, noiseLaw,
      PMF.map_bind, PMF.map_bind, e1]
    refine coupled_binds _ fun z _ => ?_
    rw [PMF.map_bind, ← PMF.bind_pure_comp]
    refine coupled_binds _ fun y _ => ?_
    rw [PMF.pure_map]
    have d : Ω + (fun i => ((V.tries a).dither.modq i - (V.cores ((s.seen.plan a).block i)).residue i) * 16⁻¹) + R - (V.tries a).terms =
        Ω + (c + R - (V.tries a).terms) := by rw [add_assoc, add_sub_assoc]; rfl
    rw [d]
    have k := h.keepsEnter al (Ω + (c + R - (V.tries a).terms)) y
      (update T (.noi a (s.seen.plan a) (s.seen.moves a + u) (V.nonces (s.seen.plan a).nonce).x Ω) (some { y := y }))
      (fun z hz => off (hz _ _ _ _)) (fun n => absurd last n) fun _ => by rw [cell]; exact update_self ..
    dsimp only at k
    rw [e1] at k
    exact Coupled.pure ⟨rfl, rfl, k⟩
  · rw [flatAnswer, if_neg (by rw [e1, e2]; exact last)]
    show Coupled _ 1 0 (((unif _).bind fun d => PMF.pure _).map _) _
    rw [PMF.map_bind]
    refine coupled_binds _ fun d _ => ?_
    rw [if_neg (mt (iff d).1 last), law_pure, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, h.keepsEnter al d (V.tries a).noise T (fun _ _ => rfl) (fun _ => rfl) fun n => absurd n last⟩
end Link

theorem link_sim (hk : KeyTest key.2.1) : Sim (Linked key) (flat (p := p) N key) (onCells N key false atBirth atLastEntry) := by
  rintro x ⟨_, V⟩ ⟨s, T⟩ ⟨rfl, h⟩
  by_cases al : s.seen.Allows N x
  · cases x with
    | key => exact h.stepKey hk
    | nonce n known => exact h.stepNonce al
    | kit κ known => exact h.stepKit al
    | block b v => exact h.stepBlock al
    | start a π => exact h.stepStart al
    | enter a j R u => exact h.stepEnter al
    | round a J υ v => exact h.stepRound al
    | spoilBlock b => exact h.stepSpoilBlock al
    | spoilDither a => exact h.stepSpoilDither al
    | top a S => exact h.stepTop al
    | settle a m => exact h.stepSettle al
    | low a S c => exact h.stepLow al
    | mask a v => exact h.stepMask al
    | check a v => exact h.stepCheck al
    | truth a v => exact h.stepTruth al
    | verdict a v => exact h.stepVerdict al
  · rw [onCells_refused N key _ _ _ T al, flat, if_neg al]
    exact Coupled.pure ⟨rfl, rfl, h⟩

theorem links : Links := fun _ _ _ hk => (link_sim hk).under ⟨rfl, link_start⟩

end MoulinCores.Late
