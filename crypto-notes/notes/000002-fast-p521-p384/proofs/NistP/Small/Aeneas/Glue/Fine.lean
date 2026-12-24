import NistP.Small.Aeneas.Glue
import NistP.Small.Aeneas.Params
/-! # The checks of the glue on the dumps, in general -/
set_option exponentiation.threshold 600
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

def allOk (D : Dump) (bits entry : ℕ) (divides : Bool) : Bool := D.divides == divides && bits == D.form.bits && entry == D.form.entry && D.constants.length == 170 && fineBase D && checked D && D.programs.length ≤ 22 && !(D.has 6 && divides)
theorem walks_cpu (D : Dump) (cpu i) : walks (forCpu D cpu) i = walks D i := by
  funext l
  induction l with
  | nil => funext p q; unfold walks; rfl
  | cons a l ih => funext p q; unfold walks; split <;> simp_all <;> rfl
theorem base_cpu (D : Dump) (cpu) : fineBase (forCpu D cpu) = fineBase D := by
  have : ((List.range 19).all fun i => ((forCpu D cpu).run i).prog != []) = (List.range 19).all fun i => (D.run i).prog != [] := by
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil, Dump.run, Dump.plain, apply_ite Run.prog]; rfl
  rw [fineBase, fineBase, this]; rfl
theorem allOk_cpu (D : Dump) (cpu a b c) : allOk (forCpu D cpu) a b c = allOk D a b c := by
  simp only [allOk, base_cpu, checked, fineComb, walks_cpu, show (forCpu D cpu).constants.length = D.constants.length by simp [forCpu]]; rfl

theorem aheads : ∀ s < 15, ∀ w < 2, choiceOf (w == 1) s / 2 ^ 56 ≤ (routines.AHEAD.val[s]!.val[w]!).val := by unfold routines.AHEAD; decide +kernel

theorem Fine.of {C} {K : Kit C} {D : Dump} {cpu w k d} (e : K.D = forCpu (D.chosen (choiceOf (w == 1) (setOf k cpu))) cpu) (h : allOk (D.chosen (choiceOf (w == 1) (setOf k cpu))) K.f.bits.val K.f.entry.val d)
    (c : K.free ⊆ [109, 119, 129] ∧ 119 ∈ K.free) (hs : K.f.set = ⟨.ofNat _ (setOf k cpu)⟩) (hw : K.f.bits.val / 521 = w) (w2 : w < 2) (rise : K.X.le 0 1) 
    (dv : field.Field.divides K.f = ok d := by rfl) (kd : K.f.kind = .Ifma521 ↔ d ∧ K.f.bits.val = 521 := by simp [kit384, kit521]) : Fine K ∧ checked K.D := by
  rw [← allOk_cpu _ cpu, ← e] at h
  simp only [allOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h6, h1⟩, h2⟩, l⟩, h3⟩, h4⟩, h5⟩, h7⟩ := h
  have sv : K.f.set.val = setOf k cpu := hs ▸ Param.set_val ..
  refine ⟨{ constants := l, bits := h1, entry := h2, base := h3, free := c, pace := ?_, programs := h5, rows := ⟨sv ▸ Param.set_lt .., by omega⟩, ahead := ?_, rise, opens := ⟨?_, fun q => by simpa [q, ← h6] using h7⟩, divides := by rw [h6, ← h1]; exact ⟨dv, kd⟩ }, h4⟩
  · rw [e] at l ⊢
    simp only [forCpu, List.length_set] at l ⊢
    rw [List.getD_eq_getElem _ _ (by simp [l]), List.getElem_set_ne (by decide), List.getElem_set_self]; omega
  · have := aheads _ (Param.set_lt k cpu) w w2
    have ch : K.D.choice = choiceOf (w == 1) (setOf k cpu) := e ▸ rfl
    rw [Dump.ahead, sv, hw]; split
    · rw [ch]; omega
    · omega
  · suffices field.Field.opens K.f ⦃ b => b = K.D.has 6 ⦄ by obtain ⟨_, q, e⟩ := spec_imp_exists this; exact e ▸ q
    unfold field.Field.opens
    apply spec_bind Param.sets_spec; intro t l
    have := Param.set_lt k cpu
    step as ⟨i, ei⟩; step as ⟨x, ex⟩
    refine Param.row_spec hw w2 sv (Param.set_lt ..) _ (fun r _ _ c => ?_) l i (ei.trans hw) x (by simp [ex, sv])
    step as ⟨y, ey⟩
    have := c 4 (by decide)
    rw [e]
    simp only [Dump.has, forCpu, Dump.chosen, ← this]
    simp [Param.pairs, ey, bne, UScalar.eq_equiv, List.getElem?_eq_getElem (show 4 < r.val.length by simp)]

end NistP.Small.Aeneas
