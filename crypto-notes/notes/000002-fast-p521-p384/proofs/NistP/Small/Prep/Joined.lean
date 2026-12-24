import NistP.Small.Prep.Sound
import NistP.Kernel.All
import NistP.Small.Check.A64Whole
import NistP.Small.Check.X86
import NistP.Small.Served.Joined
/-! # prepare_key and prepare_peer over the functions that the calls of the assembly perform -/
namespace NistP.Small.Prep
variable [Routines]
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

/-- The calls of the assembly on the programs of the writer of comb i, which take and give the cells st, perform functions g, for each word PACE in now.  With functions outside the text that
give the results of g in these cells, whatever else the calls leave (J) and whatever the control word, what is shown over functions that build holds.
The call of END 1 alone does what the shim puts in its place, for each word PACE in all. -/
def Joined (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (i : ℕ) (wide : Bool) (all now : List ℕ) : Prop :=
  (∀ v ∈ all, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → List W → List W, (∀ v ∈ now, ∀ k (hk : k < (D.pieces i).length), let c := call (run (D.paced v) (D.pieces i)[k].1)
      (c.prog, c.memIn, c.memOut, c.nArg) = ((D.pieces i)[k].1, st, st, st.length + 1 + memoryWords) ∧ Performs env p A c 0 (g k)) ∧
    (∀ J : ℕ → List W → List W, Builds C X D i fun k => merged st (g k) (J k)) ∧
    ∀ (J : ℕ → List W → List W) control P, Prepares C X D P i → PreparesWith (outside (D.pieces i).length (fun k => merged st (g k) (J k)) control) C X D P i

def fit (D : Dump) (st : List ℕ) (move : Arg → Arg) (i : ℕ) : Bool := placed D st move i
theorem fit_set (D : Dump) (k st move i) : fit { D with constants := k } st move i = fit D st move i := rfl

variable {env : Isa.Core.Env} {p : Isa.Core.Program} {C : Curve} {X : Format C.p} {D : Dump}

theorem Joined.of {A call run st move R i wide all now} (w : ∀ v ∈ all, Cleans env p A (call (wipeRun (D.paced v))) wide)
    (s : Stepped (fun l f => ∀ v ∈ now, Performs env p A (call (run (D.paced v) l)) 0 f) C R X D st move i) (c : fit D st move i) (nd : st.Nodup)
    (e : ∀ v l, let c := call (run (D.paced v) l); (c.prog, c.memIn, c.memOut, c.nArg) = (l, st, st, st.length + 1 + memoryWords)) : Joined env p A call run st C X D i wide all now := by
  obtain ⟨g, a, b⟩ := s.builds c
  have lt : ∀ c ∈ st, c < memoryWords := fun k hk => by
    have : placed D st move i := c
    simp only [placed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    have := this.1.2 k hk
    unfold memoryWords; omega
  exact ⟨w, g, fun v hv k hk => ⟨e v _, a k hk v hv⟩, fun J => b _ fun k x => merged_at nd lt _ _ x, fun J control P k => k _ _ control (outside_serves (named_all _) fun _ _ => by simp [merged, Nat.add_comm 1]) (b _ fun k x => merged_at nd lt _ _ x)⟩

theorem a64_nodup : A64.state.Nodup := List.nodup_append.2 ⟨List.nodup_range', List.nodup_range', fun a ha b hb => by
  have := List.mem_range'_1.1 ha; have := List.mem_range'_1.1 hb; simp only [slot, fieldAt, t0] at *; omega⟩
theorem x86_nodup (D : Dump) : (X86.state D).Nodup := a64_nodup.sublist (List.filter_sublist.append_left _)

theorem a64_form (F l) : let c := A64.call p F (A64.writerRun D l); (c.prog, c.memIn, c.memOut, c.nArg) = (l, A64.state, A64.state, A64.state.length + 1 + memoryWords) := by
  generalize e : A64.state = st
  simp only [A64.call, A64.writerRun, e, Call.nArg, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, cellsOf, Nat.reduceAdd, Nat.reduceDiv, Nat.add_zero]
theorem x86_form (F l) : let c := X86.call p F (X86.writerRun D l); (c.prog, c.memIn, c.memOut, c.nArg) = (l, X86.state D, X86.state D, (X86.state D).length + 1 + memoryWords) := by
  generalize e : X86.state D = st
  simp only [X86.call, X86.writerRun, e, Call.nArg, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, cellsOf, Nat.reduceAdd, Nat.reduceDiv, Nat.add_zero]

theorem Stepped.mono {Q Q' : List ℕ → (List W → List W) → Prop} {R st move i} (h : Stepped Q C R X D st move i) (k : ∀ l f, Q l f → Q' l f) : Stepped Q' C R X D st move i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, a.imp fun _ _ ⟨w, f, q, r⟩ => ⟨w, f, k _ _ q, r⟩, b⟩

theorem Stepped.unpaced {Q R st move i v} (h : Stepped Q C R X (D.paced v) st move i) : Stepped Q C R X D st move i := by
  have : (D.paced v).consts = D.consts := by simp only [Dump.consts, constant_paced]; rfl
  unfold Stepped at h ⊢
  rwa [this] at h

theorem x86_stepped {F : X86.Field} {Q : ℕ → List ℕ → (List W → List W) → Prop} {R st move} (h : ∀ x ∈ F.each [0, 1, 3], Stepped (fun l f => ∀ v ∈ x.1, Q v l f) C R X D st move x.2) (cpu) {i} (hi : i ∈ [0, 1, 3]) :
    Stepped (fun l f => ∀ v ∈ [paceOf cpu, paceOf cpu + 4], Q v l f) C R X D st move i := by
  obtain ⟨vs, a, low, b⟩ : ∃ vs ∈ F.paces, vs.headD 0 < 16 ∧ ∀ v ∈ [paceOf cpu, paceOf cpu + 4], v ∈ vs := by
    have : cpu / 64 % 4 < 4 ∧ cpu / 512 % 2 < 2 := by omega
    unfold paceOf X86.Field.paces
    generalize cpu / 64 % 4 = a, cpu / 512 % 2 = b at *
    obtain ⟨h, k⟩ := this
    split_ifs <;> (revert b; revert a; decide)
  exact (h (vs, i) (List.mem_flatMap.2 ⟨vs, a, List.mem_map_of_mem (List.mem_filter.2 ⟨hi, by simp only [low, decide_true, Bool.true_or]⟩)⟩)).mono fun l f q v hv => q v (b v hv)

end NistP.Small.Prep
