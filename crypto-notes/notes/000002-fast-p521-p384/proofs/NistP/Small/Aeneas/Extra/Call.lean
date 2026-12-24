import NistP.Small.Aeneas.Extra.Contract
import NistP.Small.Aeneas.Glue.Call
/-! # A run of a program of an Extra -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
variable {C : Curve} {K : Kit C} {L : Usize}

/-- Plan::run is the run of a program that begins with program j of the dump, and then COLD is cleared. -/
theorem plan_eq {p words} (h : Planned K p words) {j : Usize} (hj : j.val < 34) (ne : K.D.extras.getD j.val [] ≠ []) : ∃ prog : Slice U64, K.D.extras.getD j.val [] <+: nl prog.val ∧
    ∀ m tb i out Q, (system.Field.run K.f prog m tb i out ⦃ y => Q (y.1, cool y.2.1, y.2.2) ⦄) → curve.public.Plan.run p words j m tb i out ⦃ Q ⦄ := by
  have q := h.programs j.val hj
  have lt : (p.start.val[j.val]!).val < words.length := by
    have := q.length_le; have := List.length_pos_iff.2 ne; simp [nl] at *; omega
  have : (do let i ← Array.index_usize p.start j
             core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U64) words { start := i }) ⦃ q => q.val = words.val.drop (p.start.val[j.val]!).val ⦄ := by
    have e := getElem!_pos p.start.val j.val (by scalar_tac)
    step*
  obtain ⟨s, hq, e⟩ := spec_imp_exists this
  refine ⟨s, by simpa [nl, e] using q, fun m tb i out Q k => ?_⟩
  have hq := fun k : Slice U64 → Result (Bool × machine.Memory × Slice U8) => congrArg (· >>= k) hq
  simp only [bind_assoc, bind_tc_ok] at hq
  unfold curve.public.Plan.run
  rw [hq, h.field]
  refine spec_bind k fun ⟨b, m1, o⟩ y => ?_
  have l1 := m1.property
  step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨w, hw⟩; step as ⟨z, hz⟩; step as ⟨a, hk⟩
  obtain rfl : j = 119#usize := UScalar.eq_of_val_eq hj
  have e : a = cool m1 := by rw [hk, cool, UScalar.eq_of_val_eq hz, hw, hu, getElem!_pos m1.val 119 (by simp)]; unfold machine.COLD; rfl
  exact e ▸ y

/-- The same with the contract: what holds of the memory that the machine leaves holds of its cells from 170 on. -/
theorem plan_run (f : Fine K) {p words} (h : Planned K p words) {i} (o : Performs C K.D K.X (system.Field.run K.f) K.free i) {j : Usize} (hj : j.val < 34)
    (pe : (K.D.run i).prog = K.D.extras.getD j.val []) (ne : (K.D.run i).prog ≠ []) {m} {tb : Slice U64} {a b out : Slice U8} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free)
    (ht : (K.D.run i).tables ≤ tb.length) (h0 : (K.D.run i).in0 ≤ a.length) (h1 : (K.D.run i).in1 ≤ b.length) (ho : out.length = (K.D.run i).out)
    (hg : ∀ g ∈ (K.D.run i).given, g.Holds K.X ι (argsOf (K.D.run i) m tb a b)) (hm : Meets C K.D.consts ι i) :
    curve.public.Plan.run p words j m tb (a, b) out ⦃ y => ∃ m', y.2.1 = cool m' ∧ y.2.2.length = out.length ∧ Same (K.D.run i).keeps m m' ∧ (¬ (K.D.run i).secret → Constant K.D y.2.1 K.free) ∧
      ∃ r, Shows K.X (resultsOf (K.D.run i) (y.1, m', y.2.2)) (K.D.run i).want r ∧ Says C K.D.consts ι i r ⦄ := by
  obtain ⟨prog, hp, q⟩ := plan_eq h hj (pe ▸ ne)
  exact q _ _ _ _ _ (spec_mono (o prog m tb a b out ι ⟨pe ▸ hp, hc, ht, h0, h1, ho⟩ hg hm) fun y ⟨l, k, x, s⟩ => ⟨_, rfl, l, k, fun n => (x n).cool f.free.2, s⟩)

end NistP.Small.Aeneas
