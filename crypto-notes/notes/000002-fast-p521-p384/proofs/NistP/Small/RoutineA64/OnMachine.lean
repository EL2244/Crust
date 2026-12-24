import NistP.Small.RoutineA64.Sound
import NistP.Small.A64.Frame.Runs
import NistP.Small.A64.Unmarked
import NistP.Small.A64.LeftOnMachine
/-! # The programs that call routines, on the text as it is assembled: clearing, and witnesses -/
namespace NistP.Small.A64.Routed
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000
variable {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d : Done} {g : Call} {dit : W} {D : Dump} {c : ℕ} {F : Field}

/-! ## From the text without SVE to the text -/

theorem kept_base [Routines] {E m i} (h : Kept (onlyEnv plain env) base C R X F E m i) : Kept env machine C R X F E m i := by
  obtain ⟨a, b, k, f, v, w⟩ := h
  rw [base_call] at a b k v
  exact ⟨keeps_base a, fun s t => under_base (b s t), offered_base k, f, base_performs v, w⟩

theorem arrives_base {o} (h : Arrives (onlyEnv plain env) (cutAt base) (authAt base) g dit o) : Arrives env (cutAt machine) (authAt machine) g dit o := by
  rw [auth_base, ← cut_plain] at h
  obtain ⟨c, f, v, r⟩ := h
  refine ⟨c, f, ?_, r⟩
  cases o
  exacts [only_valid v, only_over v]

theorem own_framed [Routines] (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {groups : List (List Mode)} {l : List ℕ}
    (h : groups.all fun ms => l.all fun i => framePasses p (only (offered 0) p) U d D ms secret (·.run i)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ l, Framed env p (call p U.F ((inMode D m.1 cpu pace).run i)) m.2 := fun m hm cpu pace i hi => by
  obtain ⟨_, a, b⟩ := of_groups (q := fun ms i => framePasses p (only (offered 0) p) U d D ms secret (·.run i)) h hm hi
  rw [call_run]; exact framePasses_sound hl rfl P b m a

/-! ## All runs on secrets under a word CHOICE -/

/-- The runs that the routines do not change ask for no CHOICE. -/
def apart (D : Dump) (c : ℕ) : Bool := (D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) && D.numbers.all fun i => i ∈ (D.chosen c).own || !(D.runOf i).asksChoice

theorem call_other (q : apart D c) {m a b i} (hi : i < 19) (h : i ∉ (D.chosen c).own) :
    call p F ((inMode (D.chosen c) m a b).run i) = call p F ((inMode D m a b).run i) ∧ ((D.chosen c).run i).secret = (D.run i).secret := by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at q
  have lt : i < 100 := by omega
  have e (E : Dump) (p0 : E.has 2 = false ∧ E.has 3 = false ∧ E.has 6 = false) (h : i ∉ (E.chosen c).own) := run_chosen (D := E) p0 h
  simp only [Dump.runOf, if_pos lt] at e
  have z := q.2 i (List.mem_append_left _ (List.mem_range.2 hi))
  simp only [Dump.runOf, if_pos lt] at z
  have r : (inMode D m a b).run i = _ := run_with D _ i
  refine ⟨?_, by rw [e D q.1 h]⟩
  rw [mode_chosen, e (inMode D m a b) q.1 h]
  exact call_chosen (by rw [r]; show (D.run i).asksChoice = false; simpa [h] using z) (by rw [r]; rfl)

theorem call_digest (q : apart D c) {m a b n} (hn : n ≤ D.form.size) :
    call p F { digestRun (inMode (D.chosen c) m a b) n with keeps := [] } = call p F { digestRun (inMode D m a b) n with keeps := [] } := by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at q
  have z := q.2 (100 + n) (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  have h : 100 + n ∉ (D.chosen c).own := by unfold Dump.own; split_ifs <;> simp <;> omega
  simp only [Dump.runOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left] at z
  rw [mode_chosen]
  exact call_chosen (r := { digestRun (inMode D m a b) n with keeps := [] }) (by show (digestRun D n).asksChoice = false; simpa [h] using z) rfl

/-- The other calls of E are those of E₀. -/
def Same (F : Field) (E E₀ : Dump) : Prop :=
  (∀ i < 19, i ∉ E.own → call machine F (E.run i) = call machine F (E₀.run i)) ∧ (∀ n ≤ E₀.form.size, ∀ k, call machine F { digestRun E n with keeps := k } = call machine F { digestRun E₀ n with keeps := k }) ∧
    (∀ i < 4, ∀ x ∈ E₀.pieces i, call machine F (writerRun E x.1) = call machine F (writerRun E₀ x.1)) ∧ call machine F (wipeRun E) = call machine F (wipeRun E₀)

theorem same (q : apart D c) (w : (List.range 4).all fun i => (D.pieces i).all fun x => !(writerRun D x.1).asksChoice) (m a b) : Same F (inMode (D.chosen c) m a b) (inMode D m a b) := by
  refine ⟨fun i hi h => (call_other q hi h).1, fun n hn k => ?_, fun i hi x hx => ?_, wipe_chosen.symm⟩
  · simp only [apart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at q
    have z := q.2 (100 + n) (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by have : n ≤ D.form.size := hn; omega⟩))
    have h : 100 + n ∉ (D.chosen c).own := by unfold Dump.own; split_ifs <;> simp <;> omega
    simp only [Dump.runOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left] at z
    rw [mode_chosen]
    exact call_chosen (r := { digestRun (inMode D m a b) n with keeps := k }) (by show (digestRun D n).asksChoice = false; simpa [h] using z) rfl
  · rw [mode_chosen]
    exact call_chosen (r := writerRun (inMode D m a b) x.1) (by show (writerRun D x.1).asksChoice = false; simpa using List.all_eq_true.1 (List.all_eq_true.1 w i (List.mem_range.2 hi)) x hx) rfl

/-- What `digest_forgotten`, `unmarked_machine` and `frame_cleared` say of a dump -/
def Cleared (env : Env) (F : Field) (E : Dump) (dit : W) : Prop :=
  Forgets env F E dit ∧ AllUnmarked env F E dit ∧ ∀ i < 19, (E.run i).secret → Emptied env machine (call machine F (E.run i)) dit

theorem cleared [Routines] (hl : Loaded env machine) (five : (F, D) ∈ five) (q : apart D c) {m} (hm : m ∈ modes) (cpu pace)
    (k : ∀ i ∈ (D.chosen c).own, Kept env machine C R X F (inMode (D.chosen c) m.1 cpu pace) m i)
    (b : ∀ i ∈ (D.chosen c).own.filter fun i => ((D.chosen c).run i).secret, Framed env machine (call machine F ((inMode (D.chosen c) m.1 cpu pace).run i)) m.2) :
    Cleared env F (inMode (D.chosen c) m.1 cpu pace) m.2 := by
  obtain ⟨f1, f2, f3⟩ := digest_forgotten hl _ five m hm cpu pace
  obtain ⟨u1, u2⟩ := unmarked_machine hl _ five m hm cpu pace
  have sec (E : Dump) (i) : ((inMode E m.1 cpu pace).run i).secret = (E.run i).secret := by rw [show (inMode E m.1 cpu pace).run i = _ from run_with E _ i]
  have each {Q : Call → Prop} (own : ∀ i ∈ (D.chosen c).own, ((D.chosen c).run i).secret → Q (call machine F ((inMode (D.chosen c) m.1 cpu pace).run i)))
      (rest : ∀ i < 19, (D.run i).secret → Q (call machine F ((inMode D m.1 cpu pace).run i))) :
      ∀ i < 19, ((inMode (D.chosen c) m.1 cpu pace).run i).secret → Q (call machine F ((inMode (D.chosen c) m.1 cpu pace).run i)) := fun i hi s => by
    rw [sec] at s
    by_cases h : i ∈ (D.chosen c).own
    · exact own i h s
    · obtain ⟨e, z⟩ := call_other (p := machine) (F := F) (m := m.1) (a := cpu) (b := pace) q hi h
      exact e ▸ rest i hi (z ▸ s)
  refine ⟨⟨fun n hn => (call_digest q hn).symm ▸ f1 n hn, each (Q := fun g => Clears env machine g m.2 ∧ Blind env machine g m.2) (fun i h s => ?_) fun i h s => f2 i h (sec D i ▸ s), wipe_chosen ▸ f3⟩,
    ⟨each (Q := (Unmarked env machine · m.2)) (fun i h s => (k i h).1.unmarked ((sec _ i).trans s)) fun i h s => u1 i h (sec D i ▸ s), wipe_chosen ▸ u2⟩,
    each (Q := (Emptied env machine · m.2)) (fun i h s => (b i (List.mem_filter.2 ⟨h, s⟩)).emptied) (frame_cleared hl _ five m hm cpu pace)⟩
  exact (k i h).1.clears ((sec _ i).trans s) ((Nat.le_add_right _ 16).trans (Nat.le_add_right _ (frame machine)))

/-! ## Witnesses -/

theorem texts : [machine, base].all (fun p => loads p && frame p == 624) = true := by kernel_decide

def moderate (D : Dump) : Bool := D.own.all fun i => sized { D.run i with entry := 0, stack := 0 } && (!(D.run i).secret || 0 < (D.run i).in0 && (D.run i).in0 ≤ (D.run i).out)

theorem own_met (h : moderate D) : ∀ p ∈ [machine, base], ∀ m dit cpu pace, ∀ i ∈ D.own, let g := call p F ((inMode D m cpu pace).run i)
    Met p dit g ∧ Met (cutAt p) dit g ∧ ((D.run i).secret → MetOver p dit g) := fun p hp m dit cpu pace i hi => by
  have a := List.all_eq_true.1 texts p hp
  have b := List.all_eq_true.1 h i hi
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at a b
  have n : loads (cutAt p) := by simpa only [loads, cutAt, List.length_set] using a.1
  have four : p.data.length = 4 := by have := a.1; simp only [loads, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
  intro g
  have r : (inMode D m cpu pace).run i = _ := run_with D _ i
  have s : sized g := by simp only [g]; rw [r]; simpa [sized, call, a.2, deep_sized] using b.1
  refine ⟨met a.1 s _, met n s _, fun t => ?_⟩
  have z := b.2.resolve_left (by simp [t])
  refine (met a.1 s _).over four ?_ ?_ <;> simp only [g] <;> rw [r]
  exacts [z.1, z.2]

end NistP.Small.A64.Routed
