import NistP.Small.Macro
import NistP.Small.Over
import NistP.Edge.Sym.PathSound
/-! # What the glue takes of the assembly (statements) -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86 NistP.Edge.Sym
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

/-- The programs, and 100 + n for the run that reads n bytes of a digest. -/
def Dump.runOf (D : Dump) (i : ℕ) : Run := if i < 100 then D.run i else digestRun D (i - 100)
def Dump.numbers (D : Dump) : List ℕ := List.range 19 ++ List.range' 100 (D.form.size + 1)
def Run.results (r : Run) : ℕ := 1 + cellsOf r.out + r.memOut.length
/-- All words on which a call depends, as in Call: those of the run, the control word, the memory and the output before. -/
def Run.all (r : Run) : ℕ := r.nArg + 1 + memoryWords + cellsOf r.out

/-- The call ends, keeps to its regions and returns with the results f x; but for the programs on secrets it leaves the constants and the cells of keeps alone;
for those on secrets the output may lie on the inputs. -/
def Performs (env : Isa.Core.Env) (p : Program) (A : Abi) (g : Call) (i : ℕ) (f : List W → List W) : Prop :=
  ∃ c, (ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∨ Isa.Valid env p c f (fun _ => True) ∧ ¬ (g.secret = true ∧ i < 100)) ∧
    g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ (100 ≤ i → g.unwritten p.data.length c)

/-- Run i of the assembly computes its program. -/
def Serves (env : Isa.Core.Env) (p : Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (i : ℕ) : Prop :=
  ∃ f, Performs env p A (call (D.runOf i)) i f ∧ ∀ x, Computes C D R X i x (f x)

/-- The function outside the C program that stands for run i: from the words that the run is given to those that it gives, with the status as its value. -/
def machineSum (D : Dump) (i id : ℕ) : Sum :=
  ⟨s!"fastp_machine{i}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (D.runOf i).all, false⟩, ⟨8, 8 * ((D.runOf i).results - 1), true⟩], false, true, id, none⟩

/-- What run i leaves in the memory that it does not promise, and the control word of the caller. -/
def leftSum (D : Dump) (i id : ℕ) : Sum :=
  ⟨s!"fastp_left{i}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (D.runOf i).all, false⟩, ⟨8, 8 * memoryWords, true⟩], false, false, id, none⟩
def controlSum (id : ℕ) : Sum := ⟨"fastp_control", [], [], false, true, id, none⟩

/-- The function outside gives the results f x. -/
def Returns (Y : Edge.Outside) (u : Sum) (f : List W → List W) : Prop :=
  ∀ m args x, Edge.Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → ∃ v m', Y u.name args m = some (v, m') ∧ u.Gives m args (f x) v m'

def Leaves (Y : Edge.Outside) (D : Dump) (J : ℕ → List W → List W) (control : W) : Prop :=
  (∀ i ∈ D.numbers, Returns Y (leftSum D i 0) (J i)) ∧ Returns Y (controlSum 0) fun _ => [control]

omit rt in
theorem Returns.holds {Y P} {F : Calls} {u : Sum} {id f} (h : Returns Y u f) (v : ∀ x, F.fn id x = f x) (n : P.funcs.lookup u.name = none) : Sum.Holds P Y F { u with id, fault := none } := by
  intro m args x _ I pw _
  obtain ⟨r, m', e, a, b, y, c, d⟩ := h m args x I pw
  refine ⟨r, m', Edge.ran_bounded.2 ⟨1, [.call u.name args], fun k hk w s => ?_⟩, a, b, y, (v x).trans c, d⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [Edge.run, n, Edge.see, Edge.act, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, e]

def Yields (Y : Edge.Outside) (u : Sum) (f : List W → List W) : Prop :=
  ∀ m args x, Edge.Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
    ∃ m', Y u.name args m = some (.int ((f x).headD 0).toNat, m') ∧ m'.size = m.size ∧ Frame m m' (Outside' u args) ∧ Edge.Sym.Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 (f x).tail

/-- What the C program takes of these functions.  Serves gives it for the assembly, but for the step from one memory to the other. -/
def Obeys (Y : Edge.Outside) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (f : ℕ → List W → List W) : Prop :=
  ∀ i ∈ D.numbers, Yields Y (machineSum D i 0) (f i) ∧ ∀ x, Computes C D R X i x (f i x) ∧ (f i x).length = (D.runOf i).results

omit rt in
theorem Yields.holds {Y P} {F : Calls} {i id f} (h : Yields Y (machineSum D i 0) f) (v : ∀ x, F.fn id x = (f x).tail ++ [(f x).headD 0]) (n : P.funcs.lookup (machineSum D i id).name = none) : (machineSum D i id).Holds P Y F := by
  intro m args x _ I pw _
  obtain ⟨m', e, a, b, c⟩ := h m args x I pw
  refine ⟨.int ((f x).headD 0).toNat, m', Edge.ran_bounded.2 ⟨1, [.call (machineSum D i id).name args], fun k hk w s => ?_⟩, a, b, _, by simp [machineSum, v, Edge.Val.nat], c, _, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : Y (machineSum D i id).name args m = some (.int ((f x).headD 0).toNat, m') := e
  simp [Edge.run, n, Edge.see, Edge.act, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, e]

omit rt in
theorem tree_digest (K : Consts) (n : ℕ) : (digestTree n : SmallBase.Trace.Sig (Option SmallBase.Trace.Poly) (Option SmallBase.Trace.DT) → _) = treeOf K (100 + n) := by
  funext S; simp [treeOf, digestTree]

def Arg.inside (k : ℕ) : Arg → Bool
  | .elem _ l | .data _ l => l.all (· < k)
  | .bits j .. => j < k
  | .const _ => true

omit rt in
theorem Shows.cut {y want r k} (h : Shows X y want r) (c : want.all (Arg.inside k)) : Shows X ((List.range k).map (y.getD · 0)) want r := by
  obtain ⟨vs, h, e⟩ := h
  refine ⟨vs, ?_, e⟩
  have g {j} (hj : j < k) : ((List.range k).map (y.getD · 0)).getD j 0 = y.getD j 0 := by simp [hj]
  have w {l : List ℕ} (hl : l.all (· < k)) : words ((List.range k).map (y.getD · 0)) l = words y l :=
    List.map_congr_left fun j hj => g (by simpa using List.all_eq_true.1 hl j hj)
  clear e
  induction h with
  | nil => exact .nil
  | @cons a _ _ _ h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at c
    refine .cons ?_ (ih c.2)
    cases a <;> simp only [Arg.Holds, Arg.inside, decide_eq_true_eq] at h c ⊢
    exacts [by rwa [w c.1], by rwa [w c.1], by rwa [g c.1], h]

theorem Computes.within {i x y k} (h : Computes C D R X i x y) (c : (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside k)) :
    Computes C D R X i x ((List.range k).map (y.getD · 0)) := fun ι G => by
  rw [List.all_append, Bool.and_eq_true] at c
  refine ⟨fun r k => ((h ι G).1 r k).cut c.1, fun j hj b => ((h ι G).2 j hj b).cut ?_⟩
  rw [← c.2, if_pos (by unfold refusable inRows at hj; split_ifs at hj <;> first | omega | cases hj)]

omit rt in
theorem run_paced (v i) : (D.paced v).runOf i = { D.runOf i with consts := (D.paced v).constants.zipIdx.map (·.swap) } := by
  unfold Dump.runOf; split
  exacts [Dump.run_paced .., digestRun_paced ..]
theorem computes_paced {v i x y} (h : Computes C (D.paced v) R X i x y) : Computes C D R X i x y := by
  have r (i) (h : i < 100) := run_paced (D := D) v i
  simp only [Dump.runOf] at r
  have g : (D.paced v).givenOf i = D.givenOf i := by unfold Dump.givenOf; split <;> [rw [(if_pos ‹_›).symm.trans (r i ‹_›), if_pos ‹_›]; rfl]
  have w : (D.paced v).wantOf i = D.wantOf i := by unfold Dump.wantOf; split <;> [rw [(if_pos ‹_›).symm.trans (r i ‹_›), if_pos ‹_›]; rfl]
  have k : (D.paced v).consts = D.consts := by simp only [Dump.consts, constant_paced]; rfl
  intro ι G
  have := h ι (g ▸ G)
  rw [k, w] at this
  refine ⟨this.1, fun j hj b => ?_⟩
  have lt : i < 100 := by unfold refusable inRows at hj; split_ifs at hj <;> first | omega | cases hj
  have e : (D.paced v).refusing i = D.refusing i := by unfold Dump.refusing; rw [(if_pos lt).symm.trans (r i lt), if_pos lt]
  exact e ▸ this.2 j hj (by simpa only [Spoilt, Bad8, Bad, k, constant_paced, show (D.paced v).form = D.form from rfl] using b)

/-- STATUS: runs that the assembly serves give functions on words as Obeys asks them. -/
theorem Serves.family {env p A call} (h : ∀ i ∈ D.numbers, Serves env p A call C D R X i)
    (c : D.numbers.all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)) :
    ∃ f g : ℕ → List W → List W, ∀ i ∈ D.numbers, Performs env p A (call (D.runOf i)) i (g i) ∧ ∀ x, f i x = (List.range (D.runOf i).results).map ((g i x).getD · 0) ∧
      Computes C D R X i x (f i x) ∧ (f i x).length = (D.runOf i).results := by
  choose! g hg using h
  exact ⟨fun i x => (List.range (D.runOf i).results).map ((g i x).getD · 0), g, fun i hi => ⟨(hg i hi).1, fun x => ⟨rfl, ((hg i hi).2 x).within (List.all_eq_true.1 c i hi), by simp⟩⟩⟩

end NistP.Small
