import NistP.Small.Check.Wipe
import NistP.Small.Served.Witness
import NistP.Small.Text.Across
/-! # The program that only clears; the C text joined to the assembly (statements) -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Isa.Sym

/-- On the constants the call of END 1 alone ends with status 0 and shows nothing of what it finds; below FIELD_AT the memory is zero, from there on it is as it was;
16 KiB of stack and the registers that need not be kept are zero (those of AVX-512 if wide). -/
def Cleans (env : Isa.Core.Env) (p : Program) (A : Abi) (g : Call) (wide := false) : Prop :=
  g.prog = [256] ∧ g.secret = true ∧ ∃ c, Isa.Valid env p c (fun _ => [0]) (fun _ => True) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧
    g.wipes A p.data.length 16384 c ∧ g.spares p.data.length c ∧ zeroed (scratch A wide) c

omit rt in
theorem cleans {env p A g wide us} (hl : Loaded env p) (a : g.prog = [256]) (b : g.secret = true) (hu : ∀ u ∈ us, Isa.Valid env p u.c (fun _ => []) fun _ => True)
    (h : cleansOk p A g wide us = true) : Cleans env p A g wide := by
  unfold cleansOk at h
  obtain ⟨n, h⟩ := foundOk_elim h
  simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨c, f⟩, e, ⟨⟨⟨⟨k, o⟩, x⟩, y⟩, z⟩, w⟩ := h
  refine ⟨a, b, c, (check_sound (F := ⟨fun _ _ => [], fun _ _ => True⟩) hl e hu).mono (fun _ _ s hs => ?_) fun _ _ => ?_, x, y, z, w⟩
  · have := List.all_eq_true.1 k s hs
    cases s <;> first | trivial | cases this
  · simp only at o; simp [Fn.eval, o, Atom.eval]

omit rt in
/-- STATUS: all runs ask for the constants that this one asks for. -/
theorem asked (D : Dump) (i : ℕ) : (D.runOf i).consts = (wipeRun D).consts := by
  unfold Dump.runOf; split
  · unfold Dump.run Dump.plain; split <;> first | rfl | (split_ifs <;> rfl)
  · rfl

namespace Text
/-- With each word v of paces in PACE the calls of the assembly perform functions g v on all their words.  With functions outside the C text that yield the results of g v
for the v that they find, whatever else the calls leave (J) and whatever the control word, what is shown over functions that obey holds.
END 1 alone does what the shims put in its place. -/
def Joined (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : List ℕ) : Prop :=
  (∀ v ∈ paces, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ v ∈ paces, ∀ i ∈ D.numbers, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → ∀ P a n, AnswersOver C D R X P a n →
      AnswersWith (outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf paces (D.runOf i) x) i x).getD · 0)) J control) C D X P a n

def fit (D : Dump) : Bool := D.numbers.all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)

omit rt in
theorem run_with (D : Dump) (k : List ℕ) (i : ℕ) : Dump.run { D with constants := k } i = { D.run i with consts := k.zipIdx.map (·.swap) } := by
  have c : Dump.cells { D with constants := k } = D.cells := by funext x; cases x <;> rfl
  have l (l n) : Dump.places { D with constants := k } n l = D.places n l := by induction l generalizing n <;> simp only [Dump.places, *]
  have m (i a b j x y z s) : Dump.make { D with constants := k } i a b j x y z s = { D.make i a b j x y z s with consts := k.zipIdx.map (·.swap) } := by
    simp only [Dump.make, c, l]; rfl
  have b (j) : Dump.batch { D with constants := k } j = { D.batch j with consts := k.zipIdx.map (·.swap) } := by
    unfold Dump.batch; simp only [c, m]; split <;> rfl
  simp only [Dump.run, Dump.plain, Dump.idle, c, m, b, show Dump.has { D with constants := k } = D.has from rfl, show Dump.sums { D with constants := k } = D.sums from rfl]
  split <;> first | rfl | (split_ifs <;> rfl)

omit rt in
theorem fit_with {D : Dump} (h : fit D) (l) : fit { D with constants := l } := by
  have r := run_with D l
  simpa only [fit, Dump.numbers, Dump.wantOf, Dump.refusing, Dump.runOf, r, digestRun, Run.results, apply_ite Run.out, apply_ite Run.memOut] using h

theorem Joined.of {env p A call C D R X wide paces} (ne : paces ≠ []) (w : ∀ v ∈ paces, Cleans env p A (call (wipeRun (D.paced v))) wide)
    (h : ∀ v ∈ paces, ∀ i ∈ D.numbers, Serves env p A call C (D.paced v) R X i) (c : fit D) (e : ∀ r, (call r).nArg = r.all) : Joined env p A call C D R X wide paces := by
  obtain ⟨g, a, b⟩ := Serves.paced ne h (named_all D) c
  exact ⟨w, g, fun v hv i hi => ⟨by rw [e, run_paced]; rfl, a v hv i hi⟩, fun J control l P a n k => k _ _ J control (b J control l).1 (b J control l).2⟩

end Text
end NistP.Small
