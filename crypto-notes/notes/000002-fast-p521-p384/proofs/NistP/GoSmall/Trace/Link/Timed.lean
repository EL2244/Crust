import NistP.GoSmall.Trace.Link.Fine
import NistP.GoSmall.Words.Time
/-! # The texts of the plans take constant time -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.Edge NistP.Edge.Sym
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

def Timed (P : Program) (u : Edge.Sym.Sum) : Prop := ∀ X, Quiet P X u.name (Time.entry u).2 []

def Text.jobs : Text → List Edge.Sym.Job | .elements => Elements.jobs | .modulus => Modulus.jobs | .bits => Bits.jobs
def among (jobs : List Edge.Sym.Job) (u : Edge.Sym.Sum) : Bool := Time.kept u.name && jobs.any (Time.entry ·.sum == Time.entry u)

theorem of {P jobs u} (h : ∀ X, ∀ e ∈ Time.entries jobs, Quiet P X e.1 e.2 []) (l : among jobs u) : Timed P u := by
  simp only [among, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at l
  obtain ⟨k, j, m, e⟩ := l
  exact fun X => h X _ (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨j, m, e⟩), k⟩)
theorem quiet (arm) {t : Text} {u} (l : among t.jobs u) : Timed (t.program arm) u := by
  cases t; exacts [of (Time.elements arm) l, of (Time.modulus arm) l, of Time.bits l]

theorem found {i u n want} (h : Bits.found i u n want = true) : Timed Bits.text u := by
  obtain ⟨j, hj, c⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨rfl, -⟩, -⟩ := c
  have m := List.mem_of_getElem? hj
  exact fun X => Time.bits X _ (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map_of_mem m), (by decide +kernel : ∀ j ∈ Bits.jobs, Time.kept j.sum.name) j m⟩)

theorem bits {c F r j arm} (hj : j ∈ texts c F r) (hr : r matches .leftmost | .digits ..) (hc : c.bits = 384 ∨ c.bits = 521 := by decide) : Timed (j.1.program arm) j.2.1 := by
  cases r <;> simp only [Bool.false_eq_true] at hr <;> simp only [texts] at hj
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hj
    exact found (List.all_eq_true.1 (by rcases hc with e | e <;> rw [e]; exacts [Bits.left384, Bits.left521] : (List.range 128).all (Bits.leftmostOk c.bits) = true) n hn)
  · split at hj; swap; · cases hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hy, e⟩ := List.mem_filter.1 hx
    obtain ⟨rfl, -⟩ : x.2 = _ ∧ _ := by simpa using e
    have all := Bits.shaped
    simp only [Bits.digitsOk, List.drop_zero, List.all_eq_true, Bool.and_eq_true, List.mem_range] at all
    exact found (all x hy _ ‹_›).2

/-- STATUS: the texts that `texts` lists for a relation are quiet (`Words/Time.lean`), but for the inversion of public numbers. -/
theorem texts_timed {C : Curve} {F arm} (h : Pair C F) (r : Rel) (hr : ¬ r matches .inverse _ _ _ true) : ∀ j ∈ texts C.toParams F r, Timed (j.1.program arm) j.2.1 := by
  intro j hj
  rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
  · replace hj : j ∈ texts params384 (forms384 {}) r := by cases r <;> exact hj
    cases r
    case leftmost | digits => exact bits hj rfl
    all_goals refine quiet arm ?_
    case put k => exact (by decide +kernel : ∀ k ∈ [1, 4], ∀ j ∈ texts params384 (forms384 {}) (.put k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case scan k => exact (by decide +kernel : ∀ k ∈ Elements.secretSizes "384", ∀ j ∈ texts params384 (forms384 {}) (.scan k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case pick k => exact (by decide +kernel : ∀ k ∈ Elements.publicSizes "384", ∀ j ∈ texts params384 (forms384 {}) (.pick k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case setBytes k => exact (by decide +kernel : ∀ k ∈ [33, 48, 66], ∀ j ∈ texts params384 (forms384 {}) (.setBytes k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case fillBytes k => exact (by decide +kernel : ∀ k ∈ [48, 66], ∀ j ∈ texts params384 (forms384 {}) (.fillBytes k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case inRange m | reduce m => rcases own hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> revert j <;> decide +kernel
    case inverse m s u b =>
      cases b; swap; · exact absurd rfl hr
      cases u; swap; · cases hj
      rcases own hj with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> obtain rfl := (one e).1 <;> clear e <;> revert j <;> decide +kernel
    all_goals first | (cases hj; done) | (revert j; decide +kernel)
  · replace hj : j ∈ texts params521 (forms521 {}) r := by cases r <;> exact hj
    cases r
    case leftmost | digits => exact bits hj rfl
    all_goals refine quiet arm ?_
    case put k => exact (by decide +kernel : ∀ k ∈ [1, 4], ∀ j ∈ texts params521 (forms521 {}) (.put k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case scan k => exact (by decide +kernel : ∀ k ∈ Elements.secretSizes "521", ∀ j ∈ texts params521 (forms521 {}) (.scan k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case pick k => exact (by decide +kernel : ∀ k ∈ Elements.publicSizes "521", ∀ j ∈ texts params521 (forms521 {}) (.pick k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case setBytes k => exact (by decide +kernel : ∀ k ∈ [33, 48, 66], ∀ j ∈ texts params521 (forms521 {}) (.setBytes k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case fillBytes k => exact (by decide +kernel : ∀ k ∈ [48, 66], ∀ j ∈ texts params521 (forms521 {}) (.fillBytes k), among j.1.jobs j.2.1) k (when hj).1 j hj
    case inRange m | reduce m => rcases own hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> revert j <;> decide +kernel
    case inverse m s u b =>
      cases b; swap; · exact absurd rfl hr
      cases u; swap; · cases hj
      rcases own hj with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> obtain rfl := (one e).1 <;> clear e <;> revert j <;> decide +kernel
    all_goals first | (cases hj; done) | (revert j; decide +kernel)

/-- STATUS: the texts of the relations of P-384 in planes (IFMA) are quiet. -/
theorem planes384_timed (r : Rel) : ∀ j ∈ vectors (forms384 (planes false)) r, Timed Vamd64.text j.1 := fun j hj => of Time.amd64 <| by
  cases r
  case split | merge => obtain rfl := (one hj).1; revert j; decide +kernel
  case entry k len =>
    obtain ⟨rfl, e, m⟩ := (one hj).1
    exact (by decide +kernel : ∀ e ∈ tableSizes "planes384", ∀ j ∈ vectors (forms384 (planes false)) (.entry _ (2 * (forms384 (planes false)).vec.planes * e)), among Vamd64.jobs j.1) _ m j (e ▸ hj)
  case weave => simp only [vectors] at hj; exact absurd (one hj).1.1 (by decide)
  all_goals cases hj
/-- STATUS: the texts of the relations of P-521 in planes (IFMA) are quiet. -/
theorem planes521_timed (r : Rel) : ∀ j ∈ vectors (forms521 (planes true)) r, Timed Vamd64.text j.1 := fun j hj => of Time.amd64 <| by
  cases r
  case split | merge => obtain rfl := (one hj).1; revert j; decide +kernel
  case entry k len =>
    obtain ⟨rfl, e, m⟩ := (one hj).1
    exact (by decide +kernel : ∀ e ∈ tableSizes "planes521", ∀ j ∈ vectors (forms521 (planes true)) (.entry _ (2 * (forms521 (planes true)).vec.planes * e)), among Vamd64.jobs j.1) _ m j (e ▸ hj)
  case weave => simp only [vectors] at hj; exact absurd (one hj).1.1 (by decide)
  all_goals cases hj
/-- STATUS: the texts of the relations of P-384 in pairs (AVX2) are quiet. -/
theorem pairs384_timed (r : Rel) : ∀ j ∈ vectors (forms384 (Trace.pairs false)) r, Timed Vamd64.text j.1 := fun j hj => of Time.amd64 <| by
  cases r
  case split | merge => obtain rfl := (one hj).1; revert j; decide +kernel
  case entry k len =>
    obtain ⟨rfl, e, m⟩ := (one hj).1
    exact (by decide +kernel : ∀ e ∈ tableSizes "pairs384", ∀ j ∈ vectors (forms384 (Trace.pairs false)) (.entry _ (2 * (forms384 (Trace.pairs false)).vec.planes * e)), among Vamd64.jobs j.1) _ m j (e ▸ hj)
  case weave x y o => exact (by decide +kernel : ∀ e ∈ wovenCalls, ∀ j ∈ vectors (forms384 (Trace.pairs false)) (.weave e.2.1 e.2.2.1 e.2.2.2), among Vamd64.jobs j.1) (_, x, y, o) (one hj).1.2 j hj
  all_goals cases hj
/-- STATUS: the texts of the relations of P-521 in pairs (AVX2) are quiet. -/
theorem pairs521_timed (r : Rel) : ∀ j ∈ vectors (forms521 (Trace.pairs true)) r, Timed Vamd64.text j.1 := fun j hj => of Time.amd64 <| by
  cases r
  case split | merge => obtain rfl := (one hj).1; revert j; decide +kernel
  case entry k len =>
    obtain ⟨rfl, e, m⟩ := (one hj).1
    exact (by decide +kernel : ∀ e ∈ tableSizes "pairs521", ∀ j ∈ vectors (forms521 (Trace.pairs true)) (.entry _ (2 * (forms521 (Trace.pairs true)).vec.planes * e)), among Vamd64.jobs j.1) _ m j (e ▸ hj)
  case weave x y o => exact (by decide +kernel : ∀ e ∈ wovenCalls, ∀ j ∈ vectors (forms521 (Trace.pairs true)) (.weave e.2.1 e.2.2.1 e.2.2.2), among Vamd64.jobs j.1) (_, x, y, o) (one hj).1.2 j hj
  all_goals cases hj
/-- STATUS: the texts of the relations of P-384 in trios (NEON or SVE2) are quiet. -/
theorem trios384_timed (r : Rel) : ∀ j ∈ vectors (forms384 (trios384)) r, Timed Varm64.text j.1 := fun j hj => of Time.arm64 <| by
  cases r
  case split | merge => obtain rfl := (one hj).1; revert j; decide +kernel
  case entry k len =>
    obtain ⟨rfl, e, m⟩ := (one hj).1
    exact (by decide +kernel : ∀ e ∈ tableSizes "trios384", ∀ j ∈ vectors (forms384 (trios384)) (.entry _ (2 * (forms384 (trios384)).vec.planes * e)), among Varm64.jobs j.1) _ m j (e ▸ hj)
  case weave => simp only [vectors] at hj; exact absurd (one hj).1.1 (by decide)
  all_goals cases hj
/-- STATUS: the texts of the relations of P-521 in trios (NEON or SVE2) are quiet. -/
theorem trios521_timed (r : Rel) : ∀ j ∈ vectors (forms521 (trios521)) r, Timed Varm64.text j.1 := fun j hj => of Time.arm64 <| by
  cases r
  case split | merge => obtain rfl := (one hj).1; revert j; decide +kernel
  case entry k len =>
    obtain ⟨rfl, e, m⟩ := (one hj).1
    exact (by decide +kernel : ∀ e ∈ tableSizes "trios521", ∀ j ∈ vectors (forms521 (trios521)) (.entry _ (2 * (forms521 (trios521)).vec.planes * e)), among Varm64.jobs j.1) _ m j (e ▸ hj)
  case weave => simp only [vectors] at hj; exact absurd (one hj).1.1 (by decide)
  all_goals cases hj

theorem plan_public {c F lanes Z k P} (e : plan c F lanes Z k = some P) (t : P.rel matches .touch .. | .readDER _ | .writeDER _) : k.name = "touch" ∨ k.name = "readDER" ∨ k.name = "writeDER" := by
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases t; done) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases t)
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases t; done) | (cases e; simp only [(‹k.name = _ ∧ _›).1, true_or, or_true]; done) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases t)

theorem plan_shown {c F lanes Z k P} (e : plan c F lanes Z k = some P) (t : P.rel matches .inverse _ _ _ true) :
    (k.name = "modulus.inverseGeneric" ∨ k.name = "modulus.inverseByUnits") ∧ k.args.getLast? = some (.int 1) := by
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases t; done) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases t)
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases t; done) | (cases e; refine ⟨(‹(_ ∨ _) ∧ _›).1, ?_⟩; split at t <;> simp_all; done) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases t)

/-- STATUS: a call that the runs on secrets accept is built into Go, has a plain meaning (`isPlain`), is a call of the standard library, a unit in assembly, an inversion by units (`Words/UnitsTime.lean`), or has texts,
which the theorems above cover; it is no inversion of a public number. -/
theorem quiet_texted {c F lanes k} (f : fine c F lanes k) (q : k.quiet) : isBuiltIn k ∨ isAssumed k ∨ isPlain F lanes k ∨
    ∃ P, plan c F lanes sizes k = some P ∧ ¬ P.rel matches .inverse _ _ _ true ∧ (P.rel matches .unit .. | .look .. | .six .. | .three _ | .inverse _ _ true _ ∨ texts c F P.rel ≠ [] ∨ vectors F P.rel ≠ []) := by
  simp only [fine, covered, tied, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at f
  rcases f.1.1 with ((a | a) | a) | ⟨P, e⟩
  exacts [.inl a, .inr (.inl a), .inr (.inr (.inl a)), .inr (.inr (.inr ⟨P, e, fun s => by obtain ⟨n | n, a⟩ := plan_shown e s <;> rw [Call.quiet, n, a] at q <;> simp [quietNames] at q, by
    have t := f.2
    simp only [e, Option.all_some, texted, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at t
    rcases t with ((t | t) | t) | t
    · left; revert t; cases r : P.rel <;> simp <;> rcases plan_public e (by rw [r]) with n | n | n <;> rw [Call.quiet, n] at q <;> simp [quietNames] at q
    exacts [.inr (.inl t), .inr (.inr t), .inl (by split at t <;> simp_all)]⟩))]

end NistP.GoSmall.Trace.Link.Tie
