import NistP.Small.Text.Units
import NistP.Edge.Sym.PathSound
import NistP.Edge.Sym.FormsSound
import NistP.Small.Api
/-! # Whole calls (statements and soundness of the checks) -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Arith NistP.Edge NistP.Edge.Sym
open NistP.SmallBase.Words (Acts ActsOn)
open NistP.SmallBase.Words.Modulus (Gives mulFn idFn)
set_option exponentiation.threshold 700
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p} {x : List W}

/-- The function that the driver has for function a of fastp.h and digests of n bytes (of which h has those that are read) ends, keeps to its two arrays, and answers as the specification says. -/
def Answers (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (a n : ℕ) : Prop := ∀ ι d k h x y r s valid, Strings C D.consts ι (min n D.form.size) d k h x y r s valid a →
  ActsOn P (entry D a n) (fun w => ∀ g ∈ given D a (min n D.form.size), g.Holds X ι w) fun _ o => ∃ out, Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s valid a out

/-- From a point on the curve, the runs and calls that the dump lists write its comb i. -/
def Writes (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (i : ℕ) : Prop := ∀ ι (a b : ℕ) (Q : C.Point), a < C.p → b < C.p → ι 10 = [a] → ι 11 = [b] → ι 13 = [(4 * C.b : C.F).val] →
  IsAff Q (a : C.F) b → Factor C ι i → ActsOn P (writes D i) (fun w => ∀ g ∈ D.writer.given, g.Holds X ι w) fun _ o => ∃ r, Shows X (o.drop 1) (entriesWant D i) (r.take (entriesWant D i).length) ∧ Spread C D.consts (factorOf C ι i) i Q r

theorem means_sound {R : C.S} {cls} {S : Scans} (fit : S.Fit C.p cls) {T bases judges} (G : Gives F T)
    (hb : ∀ e ∈ bases, Small.Means (limbFormat C.p cls S.place) (ideal C R) (F.fn e.1) (width T e.1) e.2) {g : Fn} (k : calls T g) (f args n) (hf : .app f args n ∈ g.body) :
    Small.Means (limbFormat C.p cls S.place) (ideal C R) (F.fn f) n ((allMeans T S bases judges).getD f []) := by
  unfold allMeans
  have base : ∀ i, Small.Means (limbFormat C.p cls S.place) (ideal C R) (F.fn i) (width T i) (lanesOf bases i) := fun i => by
    unfold lanesOf
    cases e : bases.lookup i with
    | none => exact fun _ _ => nofun
    | some l => exact hb (i, l) (by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])
  obtain rfl : n = width T f := by simpa using List.all_eq_true.1 k _ hf
  by_cases lt : f < T.length
  · simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, means]
    split
    · rename_i jd h _ eh
      cases et : jd.test (width T) (lanesOf bases) S (pickTable (fun _ => true) T 0) h with
      | none => exact fun _ _ => nofun
      | some r =>
        rw [show F.fn f = h.eval F from funext (G f h eh), show width T f = h.outs.length by simp [width, eh]]
        exact (Judge.test_sound fit base jd _ h r (G.inlines _) et).1
    · exact base f
  · simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_none (l := List.range T.length) (by simpa using lt)]
    exact fun _ _ => nofun

omit rt in
theorem rules_ok : ∀ r ∈ rules, r.Ok F := fun r h => (List.mem_append.1 h).elim (smallRules_ok r) fun h => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h; exact smallRules_ok s hs

omit rt in
theorem units_sound {P T jobs} (c : unitsOk P T jobs = true) : ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F T ∧ ∀ Y, ∀ v ∈ jobs.map (·.sum), v.Holds P Y F := by
  simp only [unitsOk, Bool.and_eq_true] at c
  have M := Sym.Means.of (close_implements ⟨fun _ _ => [], fun _ _ => True⟩ _ c.1)
  exact ⟨_, M.1, M.2, fun Y v hv => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv; exact checkJobs_sound ⟨rfl, rfl, rules_ok⟩ M (by simp) c.2 j hj⟩

omit rt in
theorem conclude {P Y} {u : Sum} {m args w} {π : List Bool} {ks out want} {g h : Fn} (e : statusFirst π.length h = some g)
    (call : (∀ y ∈ (h.eval F w).zip π, (y.1 ≠ 0 ↔ y.2 = true)) → Edge.Call P Y u.name args m (u.Gives m args ((h.eval F w).drop π.length))) (oc : Expect.Outcomes ks π)
    (s1 : Shows X ((g.eval F w).take π.length) (testsWant π.length) ks) (s2 : Shows X ((g.eval F w).drop π.length) want out) :
    ∃ r, Shows X (r.getLastD 0 :: r.dropLast) want out ∧ Edge.Call P Y u.name args m (u.Gives m args r) := by
  unfold statusFirst at e
  split at e <;> cases e
  rename_i lt
  have l : π.length < (h.eval F w).length := by simpa [Fn.eval] using lt
  have ev : Fn.eval F { h with outs := h.outs.take π.length ++ h.outs.getLastD (.c 0) :: (h.outs.drop π.length).dropLast } w =
      (h.eval F w).take π.length ++ (h.eval F w).getLastD 0 :: ((h.eval F w).drop π.length).dropLast := by
    simp only [Fn.eval, Fn.nodes, List.map_append, List.map_cons, List.map_take, List.map_dropLast, List.map_drop, List.getLastD_eq_getLast?, List.getLast?_map]
    cases h.outs.getLast? <;> rfl
  generalize h.eval F w = E at *
  rw [ev, List.take_left' (by simp; omega)] at s1
  rw [ev, List.drop_left' (by simp; omega)] at s2
  refine ⟨_, by rwa [List.getLastD_eq_getLast?, List.getLast?_drop, if_neg (by omega), ← List.getLastD_eq_getLast?], call fun q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  simp only [List.length_zip, lt_min_iff] at hi
  obtain ⟨vs, v1, rfl⟩ := s1
  have lv : vs.length = π.length := by simpa [testsWant] using v1.length_eq.symm
  have a1 := v1.get (i := i) (by simpa [testsWant] using hi.2) (lv ▸ hi.2)
  obtain ⟨v, a2, a3⟩ := oc.get (i := i) (by simpa [lv] using hi.2) hi.2
  simp only [testsWant, List.get_eq_getElem, List.getElem_map, List.getElem_range, Arg.Holds, Format.has, if_true, words, List.map, number, mul_zero, add_zero] at a1 a2 a3
  rw [a1] at a2
  simp only [List.getElem_zip, ← a3, ← List.cons.inj a2 |>.1]
  simp [hi.1, hi.2, BitVec.toNat_eq]

end NistP.Small.Text
