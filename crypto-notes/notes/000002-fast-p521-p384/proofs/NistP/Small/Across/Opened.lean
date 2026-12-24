import NistP.Small.Across.Both
import NistP.Small.Across.Routed
/-! # The crossing on x86-64 where one program runs on fastp_run_open384 -/
namespace NistP.Small.Across
open Isa Isa.Core Isa.X86 Aeneas.Join Small.X86 Small.X86.Routine
set_option maxRecDepth 100000
variable {env : Isa.Core.Env} {C : Curve} {R : C.S} {X : Format C.p} {D : Dump} {c : ℕ} {f : String} {free : List ℕ}

def entryOpen : ℕ := (machine.labels.lookup "fastprun_open384").getD 0
/-- Room on the stack for the routines for public numbers -/
def roomOpen : ℕ := 32768 + 120
/-- And for those that c names -/
def roomBoth (c : ℕ) : ℕ := max roomOpen (room86 c)
def callAt (f : String) (r : Run) : Call := { call machine (field f) r with entry := if opens r.prog then entryOpen else entry86 f }
def depthAt (c : ℕ) (l : List ℕ) (out : ℕ) : ℕ := if opens l then roomOpen else depth86 c l out
/-- Programs that open are on public data. -/
def overt (D : Dump) : Bool := D.numbers.all fun i => !((D.runOf i).opens && (D.runOf i).secret)

theorem callAt_eq {r : Run} (h : (r.opens && r.secret) = false) : callAt f r = call machine (field f) r := by
  have o : opens r.prog = r.opens := rfl
  cases a : r.opens <;> simp only [a, Bool.true_and] at h <;>
    simp only [callAt, call, entry86, entryOpen, o, a, h, if_true, if_false, Bool.false_eq_true, Bool.and_false, Bool.not_false, Bool.and_self, show (default : Run).opens = false from rfl]
  rfl
theorem callAt_run (h : overt D) (v) {i} (hi : i ∈ D.numbers) : callAt f ((D.paced v).runOf i) = call machine (field f) ((D.paced v).runOf i) :=
  callAt_eq (by rw [run_paced]; exact (Bool.not_eq_true' _).mp (List.all_eq_true.1 h i hi))
theorem callAt_wipe : callAt f (wipeRun D) = call machine (field f) (wipeRun D) := callAt_eq (by simp [Run.opens, wipeRun])

theorem opened86 {T : Routines} [Routines] {R' S wide} (M : @Assembly T Paces.low env machine [sysV] (entry86 f) S (call86 f) C D R' X free) (cl : closed D) (ov : overt (D.chosen c)) (len : 169 < D.constants.length)
    (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (s : @sound (.routed (D.chosen c) (below 256 (pacesAt (D.chosen c) 0 0))) (D.chosen c)) (a : agree (D.chosen c) (below 256 (pacesAt (D.chosen c) 0 0)))
    (k : D.numbers.all fun i => (D.chosen c).own.contains i || !routed (D.runOf i) && (below 256 (pacesAt (D.chosen c) 0 0) i).all (Paces.low.of (D.runOf i)).contains)
    (served : (∀ u ∈ pacesAt (D.chosen c) 0 0 99, Cleans env machine sysV (call machine (field f) (wipeRun ((D.chosen c).paced u))) wide) ∧
      ∀ i ∈ (D.chosen c).numbers, ∀ u ∈ pacesAt (D.chosen c) 0 0 i, Serves env machine sysV (call machine (field f)) C ((D.chosen c).paced u) R X i)
    (own : ∀ i ∈ (D.chosen c).own, ∀ u ∈ pacesAt (D.chosen c) 0 0 i, Told env machine sysV (call machine (field f) (((D.chosen c).paced u).runOf i))) :
    @AssemblyAt _ (.routed (D.chosen c) (below 256 (pacesAt (D.chosen c) 0 0))) env machine [sysV] (if opens · then entryOpen else entry86 f) (depthAt c) (callAt f) C (D.chosen c) R X free :=
  letI := Paces.routed (D.chosen c) (below 256 (pacesAt (D.chosen c) 0 0))
  { some := by simp
    form := fun r => by
      obtain ⟨mo, sh, un, e, a, b, z⟩ := @AssemblyAt.form T Paces.low _ _ _ _ _ _ _ _ _ _ _ M r
      have t : (call86 f r).toRun = (callAt f r).toRun ∧ (call86 f r).shown = (callAt f r).shown := by unfold call86; split <;> exact ⟨rfl, rfl⟩
      refine ⟨mo, sh, un, ?_, a, b, ?_⟩
      · rw [e] at t; dsimp only at t; rw [t.1, t.2]; rfl
      · simp only [callAt, call, depth, margin]; split_ifs <;> omega
    deep := fun r u e s => by
      have z := choice_of (l := ((D.chosen c).paced u).constants) (c := c) (by simp [Dump.paced, Dump.chosen, len]) (fun e => e.1 != 109 && e.1 != 129 && ((field f).ifma || e.1 != 119) && (routed r || e.1 != 169)) fun _ _ => rfl
      rw [← e] at z
      replace s : level r.prog r.secret r.out = true := s
      have q (x y) : routed { prog := r.prog, consts := x, secret := y } = routed r := rfl
      simp only [level, q, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at s
      have o (x y) : Run.opens { prog := r.prog, consts := x, secret := y } = r.opens := rfl
      have o' (x) : Run.opens { r with consts := x } = r.opens := rfl
      have o'' : opens r.prog = r.opens := rfl
      cases op : r.opens <;> simp only [callAt, depthAt, depth86, call, depth, roomOpen, z, q, o, o', o'', op, if_true, if_false, Bool.false_eq_true, List.lookup_cons_self, Option.getD_some]
      rcases s with s | ⟨⟨s, -⟩, n⟩
      · simp [s]
      · simp only [s, n, if_true]; simp [margin]
    sound := s
    serves := List.forall_mem_singleton.2 fun u i hi hv => by
      rw [Serves, callAt_run ov u hi, ← Serves]; exact served.2 i hi u (List.mem_filter.1 ((agree_elim a).2 i hi u hv)).1
    told := List.forall_mem_singleton.2 fun u i hi hv => by
      replace hv := (agree_elim a).2 i hi u hv
      rw [callAt_run ov u hi]
      by_cases o : i ∈ (D.chosen c).own; · exact own i o u (List.mem_filter.1 hv).1
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k
      obtain ⟨x, y⟩ := (k i hi).resolve_left o
      rw [paced_chosen, run_chosen (D := D.paced u) p0 o, run_paced, call_chosen (D := D.paced u) x c, ← run_paced]
      exact call86_run cl u hi ▸ @AssemblyAt.told T Paces.low _ _ _ _ _ _ _ _ _ _ _ M _ (.head _) u i hi (y u hv)
    cleans := List.forall_mem_singleton.2 fun u hv => let w := served.1 u (List.mem_filter.1 ((agree_elim a).1 u hv)).1; callAt_wipe ▸ ⟨⟨_, w⟩, let ⟨_, _, _, a, o, r, _⟩ := w; .sysV (.of_valid a o rfl) o r⟩ }

theorem silent_opened86 [Routines] {paces} (Z : @Silent Paces.low env machine [sysV] (call86 f) D) (cl : closed D) (ov : overt (D.chosen c)) (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (a : agree (D.chosen c) paces) (b : hushed D (D.chosen c) paces)
    (own : ∀ i ∈ (D.chosen c).own, ∀ u ∈ paces i, Keeps env machine C X (field f) ((D.chosen c).paced u) i) : @Silent (.routed (D.chosen c) paces) env machine [sysV] (callAt f) (D.chosen c) :=
  letI := Paces.routed (D.chosen c) paces
  { wipes := List.forall_mem_singleton.2 fun u i hi hv s => by
      replace hv := (agree_elim a).2 i hi u hv
      have lt : i < 100 := of_decide_eq_true (Bool.and_eq_true_iff.1 s).2
      rw [callAt_run ov u hi]
      by_cases o : i ∈ (D.chosen c).own
      · have := own i o u hv
        rw [Dump.runOf, if_pos lt] at s ⊢
        rw [Keeps, if_pos (by rw [Dump.run_paced]; exact (Bool.and_eq_true_iff.1 s).1)] at this
        obtain ⟨c, y, a, o, r, w, -⟩ := this
        exact ⟨c, y, _, .of_over a, o, r, w⟩
      obtain ⟨⟨⟨x, y⟩, -⟩, z⟩ := (hushed_elim b hi s).2.resolve_left o
      rw [paced_chosen, run_chosen (D := D.paced u) p0 o, run_paced, call_chosen (D := D.paced u) y c, ← run_paced, ← call86_run cl u hi]
      exact @Silent.wipes Paces.low _ _ _ _ _ Z _ (.head _) u i hi (z u hv) (by simp [x, lt])
    bare := fun i hi s => (hushed_elim b hi s).1 }

theorem unwiped_no (Q : Paces) (x : Handed) : ¬ @Handed.Fits Q.unwiped x (wipeRun D) free := fun F => by
  have : (x.mem.getD 119 0).toNat ∈ [2 ^ 64] := @Handed.Fits.pace Q.unwiped _ _ _ F
  have := (x.mem.getD 119 0).isLt
  simp_all

/-- Where the machine does not ask for PACE, END 1 alone clears whatever it is. -/
theorem AssemblyAt.unwiped [Routines] {Q : Paces} {e stack} (M : AssemblyAt env machine [sysV] e stack (callAt f) C D R X free) (nf : (field f).ifma = false) (k : (reach D).all fun i => (D.runOf i).prog != [256]) :
    @AssemblyAt _ Q.unwiped env machine [sysV] e stack (callAt f) C D R X free :=
  have of {i v} (hi : i ∈ reach D) (h : v ∈ Q.unwiped.of (D.runOf i)) : v ∈ Q.of (D.runOf i) := by
    have := List.all_eq_true.1 k i hi
    replace h : v ∈ if ((D.runOf i).secret && (D.runOf i).prog == [256]) = true then [2 ^ 64] else Q.of (D.runOf i) := h
    rwa [if_neg (by simp [bne_iff_ne.1 this])] at h
  have ⟨a, b, c, s, d, t, o, z⟩ := M
  @AssemblyAt.mk _ Q.unwiped _ _ _ _ _ _ _ _ _ _ _ a b c s (fun A hA v i hi hv => d A hA v i hi (of hi hv)) (fun A hA v i hi hv => t A hA v i hi (of hi hv))
    (fun A hA v i hi hv => o A hA v i hi (of (List.mem_append_left _ hi) hv)) fun A hA v _ => by
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (Q.some (wipeRun D))
      have e (w) : ((D.paced w).constants.zipIdx.map (·.swap)).filter (fun e => e.1 != 109 && e.1 != 129 && e.1 != 119 && e.1 != 169) = (D.constants.zipIdx.map (·.swap)).filter (fun e => e.1 != 109 && e.1 != 129 && e.1 != 119 && e.1 != 169) :=
        A64.filter_set (q := fun i => i != 109 && i != 129 && i != 119 && i != 169) _ 0 119 rfl
      have same (w) : callAt f (wipeRun (D.paced w)) = callAt f (wipeRun D) := by
        have r (x) : routed { prog := [256], consts := x, secret := true } = false := rfl
        simp only [callAt, call, wipeRun, nf, r, Bool.false_or, e]
        rfl
      exact (same v).trans (same u).symm ▸ z A hA u hu

/-- STATUS: witness: the two premises hold together, with the output at the address of an input. -/
theorem met_twofold [Paces] {e e' s s' S} {more : ℕ → List Edge.Val} {j} (ne : s ≠ s') (t : told D) (m : moderate machine sysV S) (hj : j < 2) : ∃ env, Loaded env machine ∧ ∀ skew control, ∃ place Y,
    Twofold D free env machine e e' S [sysV] s s' (more skew) control place Y ∧ ∀ x, x.Shares j → (place x).2 (machine.data.length + 4 + j) = (place x).2 (machine.data.length + 6) :=
  (aliased_met m (by decide) (by decide) (asked_tells (fr := free) t) hj).imp fun _ h => ⟨h.1, fun k c => by
    obtain ⟨pl, Y, a, b⟩ := h.2 e c
    obtain ⟨pl', Y', a', b'⟩ := h.2 e' c
    refine ⟨fun x => if opens x.prog then pl' x else pl x, beside s' Y' Y, ⟨fun x m pr w t i0 i1 o q i => ?_, fun x m pr w t i0 i1 o q i => ?_⟩, fun x z => by dsimp only; split; exacts [b' x z, b x z]⟩
    · simpa only [q.2, Bool.false_eq_true, if_false, beside, ne] using a s (more k) x m pr w t i0 i1 o q.1 i
    · simpa only [q.2, if_true, beside] using a' s' (more k) x m pr w t i0 i1 o q.1 i⟩

/-- STATUS: witness: and at places that do not depend on secrets. -/
theorem blind_twofold [Routines] [Paces] {e e' s s' S} {more : ℕ → List Edge.Val} (ne : s ≠ s') (m : moderate machine sysV S) : ∃ env, Loaded env machine ∧ ∀ skew control, ∃ place Y,
    Blind D place ∧ Twofold D free env machine e e' S [sysV] s s' (more skew) control place Y :=
  (foreign_met m (by decide)).imp fun _ h => ⟨h.1, fun k c => by
    obtain ⟨z, Y, a⟩ := h.2 e s c
    obtain ⟨z', Y', a'⟩ := h.2 e' s' c
    refine ⟨fun x => if opens x.prog then z' else z, beside s' Y' Y, fun _ _ _ _ _ p q _ _ => by simp only [p, q], fun x m pr w t i0 i1 o q i => ?_, fun x m pr w t i0 i1 o q i => ?_⟩
    · simpa only [q.2, Bool.false_eq_true, if_false, beside, ne] using a (more k) x m pr w t i0 i1 o i
    · simpa only [q.2, if_true, beside] using a' (more k) x m pr w t i0 i1 o i⟩

end NistP.Small.Across
