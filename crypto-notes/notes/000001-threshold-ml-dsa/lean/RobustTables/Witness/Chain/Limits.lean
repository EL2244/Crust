import RobustTables.Statement.Chain.Translator
import RobustTables.Proof.Batches.Numbers

/-! # The limits of the join of batches and the run, as theorems -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open Firm Firm.Course Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {X : Batch.Rules F C C'} {ε : ℝ} {Q : Type} {A : Q → Type}

/-- **The slots of the nonces that a request makes number at most `M - 2f` among `M` preparers.** The slot follows from the index alone. So where the first `f + 1` indices use all slots, fewer than
all holders make at most `M - 2f` nonces. -/
theorem slots_fit (T : Tied E R X ε) {t o} (h : X.request t = some o) (rid : F.Dg) :
    #(({a | a.val < o.nonces} : Finset F.Index).image fun a => F.nonceSlot a.val) + 2 * p.f ≤ #o.crew := by
  have fits : o.Fits := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
  obtain ⟨cr, its⟩ := T.joined.names.lots rid o.crew fits.2.1
  obtain ⟨z, l⟩ := T.course.layout (Y.lot rid o.crew)
  have sub : (({a | a.val < o.nonces} : Finset F.Index).image fun a : F.Index => F.nonceSlot a.val) ⊆ R.zone (Y.lot rid o.crew) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    rw [← T.slots t o rid a h (mem_filter.1 ha).2]
    exact (l _ (List.mem_filterMap.2 ⟨.attempt (Y.name rid o.crew a), (its _).2 ⟨a, .inl rfl⟩, rfl⟩)).1
  have := card_le_card sub
  change #(R.zone _) + 2 * p.f ≤ #(Y.crew _) at z
  rw [cr] at z; omega
/-- **A call on the name of a run is refused before the offer, and no offer stands before an honest party has taken its result.** -/
theorem name_refused (W : Ports E Q A) (code key) (s : Home Y) (T : R.Track) (b x o) :
    (T.offers b = none → running (C' := C') W code key s T (.ask (.inl (.name (b, x)))) = pure (none, T, none)) ∧
    (s.takers b = ∅ → running (C' := C') W code key s T (.offer b o) = pure ((), T, none)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [running]; rw [if_pos ⟨b, x, rfl, h⟩]; rfl
  · simp only [running]; rw [if_neg]; simp [h]
/-- **The premises hold for rules that read no request.** -/
theorem tied_mute (T : Tied E R X ε) : Tied E R { X with decode := fun _ => none } ε :=
  ⟨⟨T.joined.fine, T.joined.frame, T.joined.rules, T.joined.names, T.joined.one, T.joined.fields⟩, T.course, T.least, T.most,
    fun _ _ _ _ h => by simp [Rules.request] at h⟩
/-- The call of the chain on a first reply that marks the names that meet `φ`. -/
def marking (g : R.Dg) (φ : Name → Prop) : R.Extra C := .inl (.step 1 g (.first (fun a _ => if φ a then 1 else 0) ∅))
/-- **Two calls of the chain search all names.** The call is answered in each state, and it is the call on no mark just if no name meets `φ`. -/
theorem free_search (W : Ports E Q A) (code key) (s : Home Y) (T : R.Track) (g : R.Dg) (φ : Name → Prop) :
    running (C' := C') W code key s T (.ask (marking g φ)) = (fun r => (some r, T, none)) <$> extra (marking g φ) ∧
    (marking (C := C) g φ = marking g (fun _ => False) ↔ ¬ ∃ a, φ a) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [running]; rw [if_neg (by rintro ⟨b, x, h, -⟩; cases h)]; simp only [Functor.map_map]
  · rintro h ⟨a, ha⟩
    have := congrFun (congrFun (Reply.first.inj (SeedEngine.Hashing.step.inj (Sum.inl.inj h)).2.2).1 a) 0
    simp only [ha, if_true, if_false] at this
    exact absurd this (by decide)
  · rw [show φ = fun _ => False from funext fun a => eq_false fun ha => h ⟨a, ha⟩]
set_option exponentiation.threshold 600 in
/-- **The caps matter.** With exactly `2^256` residues, 25 holders and batches of 128, at `2^128` for each count the price of the run passes `2^-116`. -/
theorem run_beyond_caps (hl : R.least = 2 ^ 256) (hN : p.N = 25) (most : F.most = 128) :
    bits 116 < R.price C (2 ^ 128 + (p.N + 1) * 2 ^ 128) (2 * 2 ^ 128 + 3 * F.most * 2 ^ 128) := by
  rw [price, add_assoc, Numbers.b 116]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (by positivity))
  rw [hl, hN, most]; norm_num

end RobustTables.Chain.Witness
