import NistP.Models.Link.ReplaySound
import NistP.Models.Scaled
/-! # P-521 on the words of AArch64, `[k]P`: the point at a scale, with entry, table and rescaling in one stage -/
namespace NistP.Models.P521A64
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Adx

def MulStages.cfgOne (g : MulStages) (τ : Bool) : Cfg := { g.cfg τ with rules := .real g.table.id tableOneSpec :: (g.cfg τ).rules.tail }

def tableOneActs : List Act :=
  .use { rule := 28, vars := [at' 0, at' 1, some (.smul (-3) (.sq (.sq (.var 2)))), at' 2] } :: tableActs.tail

def MulStages.progsOne (g : MulStages) : Bool :=
  tableOneSpec.checkProg withinAt g.table.prog g.table.acts && g.start.ok (startSpec g.κ) && g.double.ok (doubleSpec g.κ) && g.add.ok (addSpec g.κ) &&
    g.finish.ok (finishSpec g.κ)

theorem withinAt_sound (k y : Nat) (R) : ∀ r ∈ withinAt.rules, r.Sound (meaning k) y R :=
  List.forall_mem_append.2 ⟨within_sound k y R, List.forall_mem_singleton.2 (Specs.table_32_at_scale.sound _ _ y)⟩

def MulStages.stepsOne (g : MulStages) (fs : List FStep) (res : List Arith.Net.Lin) (τ : Bool) : Bool :=
  let lo := (Sched.Recoding.odd 522).lo params521.n 1
  let hi := (Sched.Recoding.odd 522).hi params521.n 1
  mulJobAt.passes (g.cfgOne τ) (fun _ _ => (List.range 6).map fun r => [.use { rule := r }]) fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ 522)) []

/-- as `MulStages.sound`, from Jacobian coordinates of `P`. -/
theorem MulStages.soundOne {g : MulStages} {fs : List FStep} {res : List Arith.Net.Lin} (h1 : g.progsOne = true)
    (h2 : ∀ τ, g.stepsOne fs res τ = true) {R} (hR : g.Runs R) {a b : List P521.F} (ha : a.length = 4)
    (h : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n) {P : P521.Point}
    (hP : Rep.jac P (a.getD 1 0) (a.getD 2 0) (a.getD 3 0)) :
    Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  subst hv
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ] at h0 hk hP ⊢
  generalize hkk : (v 0).val = k at *
  simp only [MulStages.progsOne, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h1
  have L := within_laws k
  have nz : P ≠ 0 := let ⟨_, _, q, _⟩ := hP; q.ne_zero
  have range := Sched.Recoding.range (r := .odd 522) (n := params521.n) (k₀ := 1) (odd_ok (by omega)) le_rfl h0 hk
  have := Job.passes_sound (sc := fun _ _ => []) (h2 (makeOdd P521.n k).2) (I := meaning k) (x := signBits 522 (makeOdd P521.n k).1)
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ ⟨?_, fun _ h => by cases h⟩ hs (P521.addOrderOf_eq nz) nz
    ?_ range.1 range.2 (by simp)
  · rw [signed_value nz hk (by omega)] at this
    generalize res.map _ = l at this
    match l, this with
    | [_, _, _], this => exact this
  · simp only [MulStages.cfgOne, MulStages.cfg, List.tail_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(Spec.checkProg_sound c1 (laws _ rfl rfl rfl) (withinAt_sound k)).imp fun a b _ _ e => (hR.table a b e).symm,
      (pick_sound hk).imp fun a b _ _ => hR.pick a b, Part.sound c2 hR.start k _,
      Part.sound c3 hR.double k _, Part.sound c4 hR.add k _, Part.sound c5 hR.finish k _⟩
  · simp only [mulJobAt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_⟩
    · change [v 0] = [((k : ℕ) : P521.F)]
      rw [← hkk, ZMod.natCast_zmod_val]
    · change Rep.jac _ (v 1) (v 2) (v 3)
      simpa [P521Adx.jac, Sched.Lin.eval] using hP

end NistP.Models.P521A64
