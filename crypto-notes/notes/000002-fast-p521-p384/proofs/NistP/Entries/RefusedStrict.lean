import NistP.Entries.Refused
import NistP.Machine.Strict.Order
/-!
# Functions that break one rule do not meet `Strict` or `Ordered`

The functions of `refused_strict.S` are run from the state of `Witness.premises`, while others write one byte below the red zone.
`runB` is `watched` in a form that can be evaluated.
-/
namespace NistP.Entries.RefusedStrict
open Isa Isa.Core Isa.X86 Witness
x86_program prog "refused_strict.S"

def sig (e : Nat) : Sig := { entry := e, args := [output 8, input 8], stack := 8192, «alias» := true }
def st (e : Nat) : State := ⟨reg (sig e), fun _ => 0x11, BitVec.ofNat 64 e⟩
def u0 : Nat → Loc → W := fun _ _ => 0
/-- Others write 0x77 to one byte 136 below the return address before every step. -/
def a0 : Writes := fun _ x => if x = BitVec.ofNat 64 (2^62 + 8 - 136) then some 0x77 else none

theorem noData (x) : ¬ InData (env prog) prog x := fun ⟨j, d, h, _⟩ => by simp [show prog.data = [] from rfl] at h
theorem pre (e) : (sig e).Pre (env prog) prog (st e) :=
  Refused.pre_mem (premises prog (sig e) (show moderate prog (sig 0) = true by decide +kernel)).2
    fun j d hj => by simp [show prog.data = [] from rfl] at hj

def openB (g : Sig) (r : Loc → W) (sp x : W) : Bool :=
  (!decide (Within x (g.floor r) (g.stack + 8)) || x.toNat + redZone < sp.toNat) && g.holders r false x ≤ 1
theorem open_iff {e r sp x} : (sig e).Open (env prog) prog r sp x ↔ openB (sig e) r sp x = true := by
  simp only [Sig.Open, openB, noData, not_false_eq_true, true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, show (sig e).alias = true from rfl, reduceCtorEq, false_imp_iff, and_true]
  tauto

abbrev Wb := List W × Nat × Bool × Bool
def seen (w : Watch) : Wb := (w.calls, w.low, w.wide, w.flags)
def stepB (g : Sig) (r : Loc → W) (u : Loc → W) (a : W → Option Byte) (s : State) (w : Wb) : Option (State × Event × Wb) :=
  match (env prog).code s.rip, Isa.Core.step (env prog) u { s with mem := fun x => if openB g r (s.reg 4) x && a x != none then (a x).getD 0 else s.mem x } with
  | some (i, nx), some (s', e) =>
    let onStack := 0 < e.size ∧ Within e.addr (g.floor r) g.stack
    let low := if onStack ∧ i.mask = 0 then min w.2.1 e.addr.toNat else w.2.1
    match shadow i nx s'.rip w.1 with
    | some calls =>
      if Within (s.reg 4) (g.floor r) (g.stack + 1) ∧ w.2.1 ≤ (s.reg 4).toNat + pageSize ∧ (onStack → w.2.1 ≤ e.addr.toNat + pageSize) then
        some (s', e, calls, low, i.mn ≠ .v .vzeroupper ∧ i.mn ≠ .v .vzeroall ∧ (w.2.2.1 ∨ i.wide), !i.zeroes ∧ (w.2.2.2 ∨ (sem i).any (·.flags)))
      else none
    | none => none
  | _, _ => none
def runB (g : Sig) (r : Loc → W) : Nat → (Nat → Loc → W) → Writes → State → Wb → Option (State × List Event × Wb)
  | 0, _, _, s, w => some (s, [], w)
  | n + 1, u, a, s, w =>
    match stepB g r (u 0) (a 0) s w with
    | none => none
    | some (s', e, w') =>
      match runB g r n (fun t => u (t + 1)) (fun t => a (t + 1)) s' w' with
      | none => none
      | some (s'', es, w'') => some (s'', e :: es, w'')

theorem step_b {e r u a s} {w : Watch} : (w.step (env prog) prog (sig e) r u a s).map (fun x => (x.1, x.2.1, seen x.2.2)) = stepB (sig e) r u a s (seen w) := by
  have m (d : ∀ x, Decidable _) : (fun x => @ite _ ((sig e).Open (env prog) prog r (s.reg Isa.rsp) x ∧ a x ≠ none) (d x) ((a x).getD 0) (s.mem x)) =
      fun x => if openB (sig e) r (s.reg 4) x && a x != none then (a x).getD 0 else s.mem x := by
    funext x; simp [open_iff, Isa.rsp]
  unfold Watch.step stepB
  simp only []
  rw [m]
  generalize (env prog).code s.rip = c
  generalize Isa.Core.step _ u _ = q
  rcases c with _ | ⟨i, nx⟩ <;> rcases q with _ | ⟨s', ev⟩ <;> try rfl
  simp only [seen, Isa.rsp]
  cases shadow i nx s'.rip w.calls with
  | none => rfl
  | some c => 
    simp only []
    by_cases q : Within (s.reg 4) ((sig e).floor r) ((sig e).stack + 1) ∧ w.low ≤ (s.reg 4).toNat + pageSize ∧
        (0 < ev.size ∧ Within ev.addr ((sig e).floor r) (sig e).stack → w.low ≤ ev.addr.toNat + pageSize)
    · refine (congrArg _ (if_pos q)).trans (Eq.trans ?_ (if_pos q).symm)
      refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))))
      · exact if_congr Iff.rfl rfl rfl
      · exact decide_eq_decide.2 Iff.rfl
      · exact decide_eq_decide.2 Iff.rfl
    · exact (congrArg _ (if_neg q)).trans (if_neg q).symm

theorem run_b {e r} : ∀ {n u a s} {w : Watch} {h tr w'}, watched (env prog) prog (sig e) r n u a s w = some (h, tr, w') →
    runB (sig e) r n u a s (seen w) = some (h, tr, seen w')
  | 0, _, _, _, _, _, _, _, k => by cases k; rfl
  | n + 1, u, a, s, w, h, tr, w', k => by
    simp only [watched] at k
    simp only [runB, ← step_b]
    split at k
    · cases k
    · rename_i s1 e1 w1 q
      split at k
      · cases k
      · rename_i q2
        cases k
        simp only [q, Option.map_some, run_b q2]

def probe : List W := [BitVec.ofNat 64 (2^60 + 2^32 * 6), BitVec.ofNat 64 (2^60 + 2^32 * 7)]
/-- After `n` steps: the call has returned, leaves no call open, no upper half dirty, no data in PF and AF, touches a byte of each
buffer no more often than `Once` allows, and gives the status of the plain call. -/
def parts (e n : Nat) : List Bool :=
  let s := st e
  match run (env prog) n u0 s, runB (sig e) s.reg n u0 a0 s (seen (Watch.start s)) with
  | some (s', _), some (h, tr, w) =>
    [s'.reg 4 == s.reg 4 + 8, w.1.isEmpty, !w.2.2.1, !w.2.2.2,
      probe.all (fun x => [true, false].all fun out => tr.countP (fun e => e.isStore == out && e.touches x) ≤ (sig e).holders s.reg out x),
      h.reg 0 == s'.reg 0]
  | _, _ => [false]

def orderB (e n : Nat) : Option (Bool × Bool) := (run (env prog) n u0 (st e)).bind fun r =>
  if r.1.reg 4 == (st e).reg 4 + 8 then
    some ((( instrsOf (env prog) r.2).foldlM (fenceStep Instr.isLfence) (true, false)).isSome,
      ((instrsOf (env prog) r.2).foldlM (loadStep Instr.isLfence) fun _ => false).isSome) else none

theorem bounded {e n r} (h : (run (env prog) 24 u0 (st e)).isNone = true) (k : run (env prog) n u0 (st e) = some r) : n < 24 := by
  refine Nat.lt_of_not_le fun c => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
  rw [Refused.run_none (Option.isNone_iff_eq_none.1 h) j] at k; cases k

theorem notStrict {e spec} (h : ((run (env prog) 24 u0 (st e)).isNone && (List.range 24).all fun n => !(parts e n).all id) = true) :
    ¬ Strict (env prog) prog (sig e) spec := by
  rintro ⟨T, R, K, -, k⟩
  obtain ⟨m, n, s', hh, w, hm, ⟨r, post, -⟩, wt, -, hr, -, hc, hw, ho⟩ := k (st e) u0 a0 (pre e) fun x _ => noData x
  have : m = (st e).mem := funext fun x => (hm x).elim id fun ⟨_, b, t, _, c⟩ => by
    simp only [a0] at c
    split at c
    · rename_i q; subst q
      exact absurd b (show ¬ (sig 0).holders (reg (sig 0)) false _ = 1 by decide +kernel)
    · cases c
  subst this
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have r : run (env prog) n u0 (st e) = some (s', _) := r
  have := h.2 n (List.mem_range.2 (bounded h.1 r))
  simp only [parts, r, run_b wt] at this
  simp only [seen, hc, (hw rfl).1, (hw rfl).2, hr, List.all_cons, List.all_nil, id, Bool.and_true,
    beq_self_eq_true, List.isEmpty_nil, Bool.not_false, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq] at this
  have o (x out) (hx : ¬ Within x ((sig e).floor (st e).reg) ((sig e).stack + 8)) := ho rfl x out (noData x) hx
  have := this post.rsp
  simp only [probe, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at this
  have w1 : ¬ Within (BitVec.ofNat 64 (2^60 + 2^32 * 6)) ((sig 0).floor (st 0).reg) ((sig 0).stack + 8) := by decide +kernel
  have w2 : ¬ Within (BitVec.ofNat 64 (2^60 + 2^32 * 7)) ((sig 0).floor (st 0).reg) ((sig 0).stack + 8) := by decide +kernel
  exact this ⟨o _ _ w1, o _ _ w1⟩ (o _ _ w2) (o _ _ w2)

theorem notOrdered {e spec} (h : ((run (env prog) 24 u0 (st e)).isNone && (List.range 24).all fun n => orderB e n != some (true, true)) = true) :
    ¬ Ordered Instr.isLfence (env prog) prog (sig e) spec true := by
  rintro ⟨T, R, K, k1, k2⟩
  obtain ⟨n, s', r, post, -⟩ := k1 _ u0 (pre e)
  obtain ⟨f, l⟩ := k2 _ (pre e) fun x _ => noData x
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 n (List.mem_range.2 (bounded h.1 r))
  have p : s'.reg 4 = (st e).reg 4 + 8 := post.rsp
  have f : (List.foldlM (fenceStep Instr.isLfence) (true, false) _).isSome = true := f
  have l : (List.foldlM (loadStep Instr.isLfence) (fun _ => false) _).isSome = true := l rfl
  simp [orderB, r, p, f, l] at this

def passes (test : Nat → Nat → Bool) (name : String) : Bool := (prog.labels.lookup name).any fun e => (List.range 24).any (test e)

theorem controls : passes (fun e n => (parts e n).all id) "strict_right" = true ∧
    ∀ f ∈ ["fences_right", "loaded_pointer_fenced"], passes (fun e n => orderB e n == some (true, true)) f = true := by decide +kernel

/-- STATUS: none of nine functions that break one rule of `Strict` (a buffer read or written twice, an output read, an upper half or the
flags left dirty, a word kept below the red zone, a return without its call, a page of the stack skipped) meets it, with any specification. -/
theorem not_strict : ∀ f ∈ ["input_read_twice", "output_written_twice", "output_read", "upper_half_dirty", "flags_not_cleared",
      "below_red_zone", "return_without_call", "page_skipped", "stack_pointer_skips_page"],
    ∃ e, prog.labels.lookup f = some e ∧ ∀ spec, ¬ Strict (env prog) prog (sig e) spec := fun f m => by
  have : (prog.labels.lookup f).any (fun e => (run (env prog) 24 u0 (st e)).isNone && (List.range 24).all fun n => !(parts e n).all id) = true := by
    revert f; decide +kernel
  obtain ⟨e, a, b⟩ := (Option.any_eq_true _ _).1 this
  exact ⟨e, a, fun _ => notStrict b⟩

/-- STATUS: none of three functions (two lack one of the fences around MXCSR, one stores through a loaded pointer before a fence)
meets `Ordered`, with any specification. -/
theorem not_ordered : ∀ f ∈ ["first_fence_missing", "second_fence_missing", "loaded_pointer"],
    ∃ e, prog.labels.lookup f = some e ∧ ∀ spec, ¬ Ordered Instr.isLfence (env prog) prog (sig e) spec true := fun f m => by
  have : (prog.labels.lookup f).any (fun e => (run (env prog) 24 u0 (st e)).isNone && (List.range 24).all fun n => orderB e n != some (true, true)) = true := by
    revert f; decide +kernel
  obtain ⟨e, a, b⟩ := (Option.any_eq_true _ _).1 this
  exact ⟨e, a, fun _ => notOrdered b⟩

end NistP.Entries.RefusedStrict
