import RobustTables.Proof.Chain.Over.Plan
import RobustTables.Proof.Batches.Over.Cover.Pass

/-! # The attempts that a run leaves out are those that its parties do not hold -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Spare
open Batch.Over.Cover
variable {X : Rules F C C'} {ε : ℝ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {l : Left Y E} {r : Right Y E} {j : p.Party} {a b : Name} {D : Cut}
omit [Fintype F.R.Slot] [Fintype F.R.R₁]
/-- A taker of a batch holds the attempts that the recorded request makes. -/
theorem has_iff (J : Joined Y E X ε) (L : Rel X g key c υ ω l r) (hj : j ∈ l.1.takers b) {rid o} (rec : Recorded X l.2.2 rid o) (e : b = Y.lot rid o.crew)
    (ha : a ∈ Y.firm.attempts b) : .attempt a ∈ l.1.has j ↔ o.Makes Y rid (.attempt a) := by
  have name {rid o} (rec : Recorded X l.2.2 rid o) (e : b = Y.lot rid o.crew) : ∃ i, a = Y.name rid o.crew i := by
    obtain ⟨i, h⟩ := ((J.names.lots rid o.crew (recorded_fits rec).2.1).2 _).1 (((J.fine.ok.items _).2 _).2 (((mem_attempts J).1 ha).trans e))
    exact ⟨i, at_attempt h⟩
  obtain ⟨i, hi⟩ := name rec e
  constructor
  · intro h
    obtain ⟨rid', o', rec', mk⟩ := L.noted.has j _ h
    obtain ⟨i', at', -⟩ := id mk
    obtain ⟨rfl, -, -⟩ := J.names.names _ _ _ _ _ _ (hi.symm.trans (at_attempt at'))
    exact recorded_one rec rec' ▸ mk
  · obtain ⟨rid', o', rec', e', all⟩ := L.noted.takers b j hj
    obtain ⟨i', hi'⟩ := name rec' e'
    obtain ⟨rfl, -, -⟩ := J.names.names _ _ _ _ _ _ (hi.symm.trans hi')
    exact recorded_one rec rec' ▸ all _
/-- The attempts that no taker holds are those that the recorded request does not make. -/
theorem spare_eq (J : Joined Y E X ε) (L : Rel X g key c υ ω l r) (h : (l.1.takers b).Nonempty) {rid o} (rec : Recorded X l.2.2 rid o) (e : b = Y.lot rid o.crew) :
    spare l.1 b = {a ∈ (Y.firm.attempts b).toFinset | ¬ o.Makes Y rid (.attempt a)} := by
  obtain ⟨i, hi⟩ := h
  refine filter_congr fun a ha => ⟨fun k m => k i hi ((has_iff J L hi rec e (List.mem_toFinset.1 ha)).2 m), fun k j hj m => k ((has_iff J L hj rec e (List.mem_toFinset.1 ha)).1 m)⟩
/-- An attempt is left out just if the party does not hold it. -/
theorem left_iff (J : Joined Y E X ε) (L : Rel X g key c υ ω l r) (hj : j ∈ l.1.takers b) (cuts : Cuts (Y := Y) X l.2.2 D) (h : D b ≠ none) (ha : a ∈ Y.firm.attempts b) :
    (Omitted Y.firm D a ↔ .attempt a ∉ l.1.has j) ∧ (a ∈ (D b).getD ∅ ↔ .attempt a ∉ l.1.has j) := by
  obtain ⟨K, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨rid, o, rec, lot, hK⟩ := cuts b K e
  have one : a ∈ K ↔ .attempt a ∉ l.1.has j := by rw [hK, has_iff J L hj rec lot ha, mem_filter, List.mem_toFinset, and_iff_right ha]
  refine ⟨Iff.trans ?_ one, by rw [e]; exact one⟩
  simp only [Omitted, (mem_attempts J).1 ha, e, Option.mem_def, Option.some.injEq, exists_eq_left']
end Spare

end RobustTables.Chain.Onto
