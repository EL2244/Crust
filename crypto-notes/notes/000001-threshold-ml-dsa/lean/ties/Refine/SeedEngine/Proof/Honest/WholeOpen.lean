import Refine.SeedEngine.Proof.Honest.WholeAfter
/-! # A round after the levels -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator}

theorem open_in (ok : RunOk P) (pl : Placed P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y) {f : Folds} (hf : f ∈ P.folds.val)
    {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} (fo : FoldsOk C P f) (E : EndIn C pt slot P f (preparers P)) {σ : ℕ → Side R}
    (hands : ∀ j ∈ members (preparers P), ∀ a ∈ f.last, (step P a.2.val).round.val = done + 1 → Sends (step P a.2.val) j →
      (z j).mem.handed a.2.val = (σ j).left C (z j).mem)
    (tr : TrIn P T C pt slot f f.blocks.val.length done σ) : TrIn P T C pt slot f f.blocks.val.length (done + 1) σ := by
  obtain ⟨τ, t1, t2, t3⟩ := tr
  refine ⟨τ, t1, t2, fun a ha hr => ?_⟩
  by_cases old : (step P a.2.val).round.val ≤ done
  · exact t3 a ha old
  have now : (step P a.2.val).round.val = done + 1 := by omega
  have hP := h.sending.plain
  have last := fo.last
  rw [show f.last = some a from ha] at last
  obtain ⟨-, -, ⟨hp, hk, hring, hc, hs, hform⟩, -⟩ := last
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ((hP.mem_places (by omega) h.round).2 ⟨hp, now⟩)
  rw [← getElem!_pos (places P (done + 1)) i hi] at ei
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kd⟩ := hP.steps _ hp
  simp only [hk] at kd
  obtain ⟨⟨mk, -, pu⟩, -⟩ := kd
  obtain ⟨u, pu⟩ := Option.isSome_iff_exists.1 pu
  have sub : members (step P a.2.val).senders.val ⊆ members (preparers P) := fun j hj => by
    simp only [members, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hP.sender_prepares hp hj.2⟩
  have sh := (E (fun j => (z j).mem) T.mem σ τ t1).1
  have sum : partSum P z a.2.val = τ.left C T.mem := by
    refine termsAdd_holds P z _ P.terms.f.val hP _ hp (.inr (.inl hk))
      (fun j hj => ⟨(h.sending.state j (target_of (sub hj))).1, h.sending.me (target_of (sub hj))⟩) (by rw [hs, if_neg (by simp [hP.simple.batch])]; exact pl.panels.2.1) ?_
    rw [hring, hc, ((pl.folds f hf).1 a ha).2.2]
    refine (sh.subset sub).congr (fun j hj => ?_) rfl
    simp only [masked, hform, mk, Option.elim_none]
    exact (hands j (sub hj) a ha now (Finset.mem_filter.1 hj).2).symm
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hP.preparers_card)
  have got := (after_place ok pl h hi (.inr (ei ▸ hk)) (ei ▸ hform) (target_of hj)).2 u (ei ▸ pu)
  rw [ei, sum] at got
  rw [shownAt, pu, Option.elim_some, ← got]
  exact ((h.after j (target_of hj)).1.publics _ (got ▸ sh.1.there)).symm

theorem tr_open (ok : RunOk P) (pl : Placed P) (_so : T.Sound P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y)
    {f : Folds} (hf : f ∈ P.folds.val) (hw : P.weighed.val ≤ done) {cl : ℕ → Claimed} (tr : Tr P T f done cl)
    (hands : ∀ j ∈ members (preparers P), HandsIn P f done j (z j).mem (cl j)) (hl : ¬ done - P.weighed.val < f.levels.val.length) :
    Tr P T f (done + 1) cl := by
  have E := endTracks_holds P h.sending.plain ok.check f hf (preparers P)
  have len := Check.Proof.levels_length ok.check hf
  have l0 : level P f done = f.blocks.val.length := by unfold level; omega
  have l1 : level P f (done + 1) = f.blocks.val.length := by unfold level; omega
  unfold Tr at tr ⊢
  rw [l0] at tr
  rw [l1]
  by_cases r : f.ring = .K
  · rw [if_pos r] at tr E ⊢
    have fo := Check.Proof.foldsK ok.check hf r
    obtain ⟨σ, e, t⟩ := tr
    exact ⟨σ, e, open_in ok pl h hf fo E (fun j hj a ha n s => by rw [(hands j hj).2.2 a ha n s, e j hj]; rfl) t⟩
  · rw [if_neg r] at tr E ⊢
    have fo := Check.Proof.foldsF ok.check hf ((h.sending.plain.rings_whole (List.mem_map_of_mem hf)).resolve_left r)
    obtain ⟨σ, e, t⟩ := tr
    exact ⟨σ, e, open_in ok pl h hf fo E (fun j hj a ha n s => by rw [(hands j hj).2.2 a ha n s, e j hj]; rfl) t⟩

end Refine.SeedEngine.Batch.Proof.Whole
