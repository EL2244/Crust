import NistP.Arith.NetSound
/-! # A sequence of steps as a function -/
namespace NistP.Link
open NistP.Arith.Net

variable {m : Nat}

/-- All elements after the steps; stage `id` computes `fn id`. -/
def runNet (fn : Nat → List (ZMod m) → List (ZMod m)) : List FStep → List (ZMod m) → List (ZMod m)
  | [], env => env
  | f :: r, env => runNet fn r (env ++ fn f.id (f.args.map (·.eval fun i => env.getD i 0)))

/-- The results. -/
def evalNet (fn : Nat → List (ZMod m) → List (ZMod m)) (fs : List FStep) (res : List Lin) (a : List (ZMod m)) :
    List (ZMod m) :=
  let env := runNet fn fs a
  res.map (·.eval fun i => env.getD i 0)

/-- Each step reads earlier elements only, and its results get the next numbers. -/
def netOk (len : Nat → Nat) : List FStep → Nat → Bool
  | [], _ => true
  | f :: r, n => f.base == n && f.n == len f.id && f.args.all (·.terms.all (·.1 < n)) && netOk len r (n + f.n)

theorem runNet_prefix (fn : Nat → List (ZMod m) → List (ZMod m)) :
    ∀ (fs : List FStep) (env : List (ZMod m)), ∃ l, runNet fn fs env = env ++ l
  | [], env => ⟨[], by simp [runNet]⟩
  | f :: r, env => by
    obtain ⟨l, h⟩ := runNet_prefix fn r (env ++ fn f.id (f.args.map (·.eval fun i => env.getD i 0)))
    exact ⟨_, by rw [runNet, h, List.append_assoc]⟩

theorem linSum_congr {v w : Nat → ZMod m} : ∀ {l : List (Nat × Int)}, (∀ e ∈ l, v e.1 = w e.1) → linSum v l = linSum w l
  | [], _ => rfl
  | (i, c) :: l, h => by
    rw [linSum, linSum, h _ (List.mem_cons_self ..), linSum_congr fun e he => h e (List.mem_cons_of_mem _ he)]

theorem runNet_holds {fn : Nat → List (ZMod m) → List (ZMod m)} {len : Nat → Nat}
    (hl : ∀ id a, (fn id a).length = len id) : ∀ {fs : List FStep} {env : List (ZMod m)},
      netOk len fs env.length = true →
      ∀ f ∈ fs, f.Holds (fun id a b => fn id a = b) fun i => (runNet fn fs env).getD i 0
  | f :: r, env, h, g, hg => by
    simp only [netOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · obtain ⟨l, e⟩ := runNet_prefix fn r (env ++ fn g.id (g.args.map (·.eval fun i => env.getD i 0)))
      have ha : g.args.map (·.eval fun i => (runNet fn (g :: r) env).getD i 0) =
          g.args.map (·.eval fun i => env.getD i 0) := List.map_congr_left fun a ha => by
        rw [Lin.eval, Lin.eval, linSum_congr (w := fun i => env.getD i 0) fun t ht => by
          rw [runNet, e, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (h3 a ha t ht),
            ← List.getD_eq_getElem?_getD]]
      rw [FStep.Holds, ha, runNet, e]
      have hn := (hl g.id (g.args.map (·.eval fun i => env.getD i 0))).trans h2.symm
      generalize fn g.id _ = o at hn
      refine List.ext_getElem (by simp [hn]) fun i hi _ => ?_
      simp [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left hi, hi]
    · exact runNet_holds hl (fs := r) (by rw [List.length_append, hl, ← h2]; exact h4) g hg

/-- STATUS: A well-formed sequence of steps whose stages are functions relates its inputs to the results of running it. -/
theorem rel_evalNet {fn : Nat → List (ZMod m) → List (ZMod m)} {len : Nat → Nat}
    (hl : ∀ id a, (fn id a).length = len id) {fs : List FStep} {res : List Lin} {a : List (ZMod m)}
    (h : netOk len fs a.length = true) : Rel (fun id a b => fn id a = b) fs res a (evalNet fn fs res a) := by
  refine ⟨_, ?_, runNet_holds hl h, rfl⟩
  obtain ⟨l, e⟩ := runNet_prefix fn fs a
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [e, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi]

end NistP.Link
