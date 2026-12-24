import LargeTables.Proof.Join.Blank.Plan
import Common.Tools.Ring

/-! # Points of outputs whose slots differ by a constant -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {X : F.Rules}

theorem fill_const {H σ : Type} (k : Ring H σ) (U : Finset σ) (B : Finset H) (c : k.P) (j : H) : k.fill U B (fun _ => c) 0 j = c * k.fill U B 1 0 j := by
  simp only [Ring.fill, lagrange, mul_sum]
  refine sum_congr rfl ?_
  rintro (s | l) - <;> simp
theorem Funcs.passed_iff {f f' : F.setting.Func} (h : Funcs C' f f') {o g} : Passed f o g → Passed f' o g := by
  rintro ⟨rid, B, x, a, ex, eg⟩
  have := h.records rid
  rw [a] at this
  obtain ⟨B', b, e⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨rid, B', x, b, (congrArg Record.x e).trans ex, (congrArg Record.first e).trans eg⟩
/-- The outputs of a batch that has passed, from a sketch. -/
theorem passed_outs {M : Mode F} {k₀ s} (ok : Setup F X C C') (hw : Rewrites C' M.change) (h : Reach C C' X M k₀ s) {o g} (a : Passed s.2 o g) {sk}
    (e : F.sketch o = some sk) : ∃ w y, s.2.made g = some ((sk.program (X o)).outs C' w y) := by
  obtain ⟨rid, B, x, a, ex, eg⟩ := a
  obtain ⟨⟨x', ex', pr⟩, -⟩ := h.1.record rid B a
  obtain rfl : x' = (o, x) := Sum.inl.inj (ex'.symm.trans ex)
  have : B.prog = sk.program (X o) := by simpa [Rules.program, e] using pr.symm
  exact this ▸ h.filled ok hw a eg
/-- A packed output is filled from its slots and the points of C'. -/
theorem point_fill (ok : Setup F X C C') {f : F.setting.Func} {g} {P : F.setting.Program} {w y} (h : f.made g = some (P.outs C' w y)) {ρ x} (ho : P.output ρ x)
    (hu : (P.shape ρ x).used = univ) (j : p.Party) :
    point (f.outs j g) ρ x = (F.kind ρ).fill univ C' (slotsAt f g ρ x) (fun l => point (f.outs l g) ρ x) j := by
  rw [point_outs h ho j, hu]
  refine congrFun (Ring.fill_congr (fun a _ => (slotsAt_outs ok h ho (hu ▸ mem_univ a)).symm) fun l hl => ?_) j
  rw [point_outs h ho l, Ring.fill_mem _ _ _ hl]
theorem point_shift (ok : Setup F X C C') {f f' : F.setting.Func} (e : Funcs C' f f') {g} {P : F.setting.Program} {w y w' y'} (h : f.made g = some (P.outs C' w y))
    (h' : f'.made g = some (P.outs C' w' y')) {ρ x} (ho : P.output ρ x) (hu : (P.shape ρ x).used = univ) {c : (F.kind ρ).P}
    (hc : ∀ a, slotsAt f g ρ x a = slotsAt f' g ρ x a + c) (j : p.Party) :
    point (f.outs j g) ρ x = point (f'.outs j g) ρ x + c * (F.kind ρ).fill univ C' 1 0 j := by
  rw [point_fill ok h ho hu, point_fill ok h' ho hu, ← fill_const, ← Ring.fill_add]
  exact congrFun (Ring.fill_congr (fun a _ => hc a) fun l hl => by simp [e.known l hl g]) j
theorem used_plain (ok : F.Ok) (ρ : Rg) : (F.shape ρ .plain).used = univ := (ok.shapes ρ .plain).1
theorem map_inverse {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') (a : R) : e (Ring.inverse a) = Ring.inverse (e a) := by
  by_cases h : IsUnit a
  · obtain ⟨u, rfl⟩ := h
    have := Ring.inverse_unit (Units.map (e : R →* R') u)
    simpa using this.symm
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ fun h' => h (by simpa using h'.map e.symm), map_zero]
theorem toQ_fill (ok : F.Ok) (j : p.Party) : F.toQ (F.res.fill univ C' 1 0 j) = lagrange (Sum.elim F.slotsQ.a F.ptsQ.x) (univ.disjSum C') (Sum.elim 1 0) (F.ptsQ.x j) := by
  have node (u : F.σ ⊕ p.Party) : F.toQ (Sum.elim F.res.slots.a F.res.pts.x u) = Sum.elim F.slotsQ.a F.ptsQ.x u := by
    cases u; exacts [ok.residues.2.2.2 _, ok.residues.2.2.1 _]
  simp only [Ring.fill, lagrange, map_sum, map_mul, map_prod, map_sub, map_inverse, node, ok.residues.2.2.1]
  refine sum_congr rfl ?_
  rintro (s | l) - <;> simp
/-- The points of the key read the named points on C' only. -/
theorem keyPoints_congr {R : Wire.Rings p} (s : Pair) {y y' : p.Party → Wire.KeyPoints R} (h : ∀ l ∈ C', y l = y' l) : Wire.keyPoints C' s y = Wire.keyPoints C' s y' := by
  funext j
  simp only [Wire.keyPoints, Wire.KeyPoints.mk.injEq]
  refine ⟨funext fun ς => funext fun i => ?_, funext fun k => congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => by rw [h l hl]) j⟩
  simp only [Wire.bundled]
  split_ifs
  · refine sum_congr rfl ?_
    rintro (a | l) hu
    · rfl
    · simp only [Sum.elim_inr]; rw [h l (by simpa using hu)]
  · rfl

end LargeTables.Run.Blank
