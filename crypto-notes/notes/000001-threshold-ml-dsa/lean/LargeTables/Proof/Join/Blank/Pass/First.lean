import LargeTables.Proof.Join.Blank.Plan
import LargeTables.Proof.Join.Blank.Pass.First.Both

/-! # The first pass of the first batch -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
namespace Case
variable (c : Case)

/-- The draws of a first batch, moved so that the masks R of the blank side are R + Y. -/
theorem first_pass (shift : c.F.setting.Vals) (P : c.F.setting.Program) : ∃ π : c.F.setting.Vals → c.F.setting.Vals,
    Coupled (fun a a' => a' = π a) 1 0 P.pieces P.pieces ∧
    ∀ {μ b u v rid B B' x i n g y piece}, c.Pair' μ b u v → u.1.2.records rid = some B → v.1.2.records rid = some B' → B.x = .inl (.first, x) → B.prog = P →
      (∀ j ∉ c.C, (B.priv j).isSome) → P.Within shift → piece ∈ P.pieces.support → π piece ∈ P.pieces.support →
      let f := c.S.change (firstAt u.1.2 i n rid g B (P.outs c.C' (valuesOf c.C' u.1.2 B piece shift) y)) g
      let f' := c.B.change (firstAt v.1.2 i n rid g B' (P.outs c.C' (valuesOf c.C' v.1.2 B' (π piece) shift) y)) g
      Firsts c.key.2 f f' g ∧ Rows μ b f f' g := by
  refine ⟨fun a => (a.1, moveBits (tested c.key.2) shift.2 a.2), coupled_pieces P _, ?_⟩
  intro μ b u v rid B B' x i n g y piece h hB hB' ex pr all hs hp hp'
  have v₀ := h.alike.funcs.records rid
  rw [hB, hB', Option.map_some, Option.map_some, Option.some.injEq] at v₀
  have pr' : B'.prog = P := (congrArg (·.prog) v₀).symm.trans pr
  obtain rfl : c.F.firstBatch.program (c.X .first) = P := (Option.some.inj (h.left.1.program hB ex)).trans pr
  have m (j) (hj : j ∉ c.C') : Masked c.C' c.key.2 j μ b ((B.priv j).getD 0) ((B'.priv j).getD 0) := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all j fun m => hj (c.ok.sets.1 m))
    have e := congrArg (fun B : c.F.setting.Record => (B.priv j).isSome) v₀
    simp only [veiled, Option.isSome_map, ha, Option.isSome_some] at e
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 e.symm
    rw [ha, ha']
    exact h.alike.masks rid B B' x j a a' hB hB' ex ha ha'
  have k : ((shownKey c.key).map (·.1.1)).getD 0 = c.key.1.1 := by rw [shownKey, if_pos c.test]; rfl
  simp only [Over.star, blank, k]
  refine both c.ok c.key m (giv := givenOf u.1.2 B.prog) (giv' := givenOf v.1.2 B'.prog) (y := y) hs hp hp' ?_ ?_
  · exact (update_self g _ _).trans (by rw [valuesOf, pr])
  · exact (update_self g _ _).trans (by rw [valuesOf, pr'])

end Case
end LargeTables.Run.Blank
