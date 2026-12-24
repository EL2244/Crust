import LargeTables.Proof.Join.Blank.Points

/-! # The points of lists 2 and 4 on both sides -/
noncomputable section
namespace LargeTables.Run.Blank.Case
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {c : Case} {μ b : Sums} {u v : Right c.F} (h : c.Pair' μ b u v)
include h

/-- A wire with equal slots, on a batch that has passed. -/
theorem Pair'.shift {o g sk} (a : Passed u.1.2 o g) (e : c.F.sketch o = some sk) {ρ x m} (hx : sk.made ρ x = some (.plain, m, true)) {d : (c.F.kind ρ).P}
    (hd : ∀ a, slotsAt u.1.2 g ρ x a = slotsAt v.1.2 g ρ x a + d) (j) :
    point (u.1.2.outs j g) ρ x = point (v.1.2.outs j g) ρ x + d * (c.F.kind ρ).fill univ c.C' 1 0 j := by
  obtain ⟨w, y, m₁⟩ := passed_outs c.ok (rewrites_setKey c.key) h.left a e
  obtain ⟨w', y', m₂⟩ := passed_outs c.ok (rewrites_blank c.dealer (shownKey c.key)) h.right (h.alike.funcs.passed_iff a) e
  refine point_shift c.ok h.alike.funcs m₁ m₂ ⟨_, hx, rfl⟩ ?_ hd j
  simp only [Sketch.program, hx, Option.map_some, Option.getD_some]; exact used_plain c.ok.frame ρ
/-- The copies modulo q differ by s + 4. -/
theorem Pair'.copy {g o g₂} (a : Passed u.1.2 (.second g o) g₂) (e j) : c.F.toQ (point (u.1.2.outs j g₂) .res (.copy e)) =
    c.F.toQ (point (v.1.2.outs j g₂) .res (.copy e)) + (coefficient c.key.2 e + 4 : ℤ) * c.F.toQ (c.F.res.fill univ c.C' 1 0 j) := by
  have := h.shift a rfl (ρ := .res) (x := .copy e) rfl (d := c.F.toQ.symm (coefficient c.key.2 e + 4 : ℤ))
    (fun z => c.F.toQ.injective (by rw [(h.alike.seconds _ _ _ a).copy, map_add, RingEquiv.apply_symm_apply])) j
  rw [this, map_add, map_mul, RingEquiv.apply_symm_apply]
theorem Pair'.second {g o g₂} (a₁ : Passed u.1.2 .first g) (a : Passed u.1.2 (.second g o) g₂) (tr : o = trueOpened u.1.2 g) (t : Tied c.key.2 c.W μ b u.1.2) (j) :
    secondList (u.1.2.outs j g) (u.1.2.outs j g₂) (c.W g₂) = secondList (v.1.2.outs j g) (v.1.2.outs j g₂) (c.W g₂) := by
  obtain ⟨fs, rows⟩ := h.alike.firsts g a₁
  have less := (h.alike.seconds _ _ _ a).less tr j (c.W g₂)
  have tie' := t _ _ _ a
  simp only [secondList, Entries.mk.injEq, true_and, and_true] at less ⊢
  refine ⟨less, funext fun k => ?_, funext fun k => ?_⟩
  · have eq (e) := h.shift a₁ rfl (ρ := .long) (x := .equal e) rfl (d := ((coefficient c.key.2 e + 4 : ℤ) : c.F.long.P))
      (fun z => by rw [(fs.equal e z).1, (fs.equal e z).2, zero_add]) j
    have m := h.shift a₁ rfl (ρ := .long) (x := .m k) rfl (d := (μ k : c.F.long.P) - b k) (fun z => by linear_combination (rows k z).1) j
    have := congrArg (Int.cast : ℤ → c.F.long.P) (tie' k)
    simp only [tie] at this; push_cast at this eq
    have s : ∑ e, ((c.W g₂ k e).val : c.F.long.P) * point (u.1.2.outs j g) .long (.equal e) = ∑ e, ((c.W g₂ k e).val : c.F.long.P) * point (v.1.2.outs j g) .long (.equal e) +
        (∑ e, ((c.W g₂ k e).val : c.F.long.P) * (coefficient c.key.2 e + 4)) * c.F.long.fill univ c.C' 1 0 j := by
      rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by rw [eq]; ring
    rw [s, m]
    linear_combination (-(c.F.long.fill univ c.C' 1 0 j)) * this
  · have m := h.shift a₁ rfl (ρ := .res) (x := .m k) rfl (d := c.F.toQ.symm ((μ k : Fq) - b k))
      (fun z => c.F.toQ.injective (by rw [map_add, RingEquiv.apply_symm_apply]; linear_combination (rows k z).2)) j
    have tq := congrArg (Int.cast : ℤ → Fq) (tie' k)
    simp only [tie] at tq; push_cast at tq
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at tq
    have cp (e) := h.copy a e j
    push_cast at cp
    rw [m, map_add, map_mul, RingEquiv.apply_symm_apply]
    have : ∑ e, c.W g₂ k e * (c.F.toQ (point (u.1.2.outs j g₂) .res (.copy e)) + 4) = ∑ e, c.W g₂ k e * (c.F.toQ (point (v.1.2.outs j g₂) .res (.copy e)) + 4) +
        (∑ e, c.W g₂ k e * (coefficient c.key.2 e + 4)) * c.F.toQ (c.F.res.fill univ c.C' 1 0 j) := by
      rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by rw [cp]; ring
    rw [this]
    linear_combination (-(c.F.toQ (c.F.res.fill univ c.C' 1 0 j))) * tq
theorem Pair'.fourth {g o g₂} (a : Passed u.1.2 (.second g o) g₂) (tr : ∀ e, c.F.toQ (slotsAt u.1.2 g₂ .res (.copy e) c.F.base) = coefficient c.key.2 e) (j) :
    fourthList (u.1.2.outs j g₂) c.key.1.2 j = moved c.C' v.1.2 g₂ c.key.pub (v.1.2.outs j g₂) j := by
  have low (e) : c.F.toQ (slotsAt v.1.2 g₂ .res (.copy e) c.F.base) = -4 := by
    have := (h.alike.seconds _ _ _ a).copy e c.F.base
    rw [tr] at this; push_cast at this; linear_combination -this
  simp only [fourthList, moved, low, Entries.mk.injEq, true_and, ← toQ_fill c.ok.frame]
  funext i
  split_ifs
  · rw [← sum_add_distrib]; refine sum_congr rfl fun ς _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun l _ => ?_
    set φ := c.F.toQ (c.F.res.fill univ c.C' 1 0 j)
    have one : (fun i => c.F.toQ (point (u.1.2.outs j g₂) .res (.copy (.inl i)))) =
        (fun i => c.F.toQ (point (v.1.2.outs j g₂) .res (.copy (.inl i)))) + φ • (modq c.key.2.1 - fun _ => -4) := by
      funext i; simp [h.copy a, coefficient, modq, φ, mul_comm]
    rw [one, app_add, app_smul, app_sub]
    simp only [KeyOnly.Key.pub, Common.image, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.copy a, coefficient, Sum.elim_inr, modq]
    push_cast; ring
  · simp

end LargeTables.Run.Blank.Case
