import NistP.Small.Across.PiecesOn
/-! # The crossing of the writers, whatever the word CHOICE is -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86 Prep
set_option maxRecDepth 100000

def asks (l : List ℕ) : Bool := let r : Run := { prog := l, consts := [] }; X86.routed r || r.asksChoice
/-- No run and no piece asks for CHOICE. -/
def unasking (D : Dump) : Bool := D.numbers.all (fun i => !asks (D.runOf i).prog) && [0, 1, 3].all fun i => (D.pieces i).all fun x => !asks x.1

/-- The call, for the programs that do not ask for CHOICE; no other is made. -/
def sparing (call : Run → Call) (free : List ℕ) (entry stack : ℕ) (r : Run) : Call :=
  if asks r.prog then { toRun := { r with consts := r.consts.filter (!(169 :: free).contains ·.1), keeps := [119] ++ r.keeps }, entry, stack, shown := [] } else call r
def Omits (call : Run → Call) : Prop := ∀ r, asks r.prog = false → ∀ e ∈ (call r).consts, e.1 ≠ 169

omit [Routines] in
theorem omits86 {f} : Omits (call86 f) := fun r h e he => by
  have a : X86.routed r = false := (Bool.or_eq_false_iff.1 h).1
  have : e ∈ (X86.call X86.machine (X86.field f) r).consts := by unfold call86 at he; split at he <;> exact he
  have := (List.mem_filter.1 this).2
  simp [a] at this; tauto
omit [Routines] in
theorem omits64 {F} : Omits (A64.call A64.machine F) := fun r h e he => by
  have a : r.asksChoice = false := (Bool.or_eq_false_iff.1 h).2
  have := (List.mem_filter.1 he).2
  simp [A64.unasked, a] at this; exact this.2.2

variable {env : Isa.Core.Env} {C : Curve} {D R} {X : Format C.p} {p As at' stack call free st pace P control place Y} {R' : C.S}

theorem spared {r : Run} (h : asks r.prog = false) : sparing call free at' stack r = call r := by simp only [sparing, h, Bool.false_eq_true, if_false]

theorem AssemblyBy.unchosen (M : Assembly env p As at' stack call C D R X free) (s : Omits call) (u : unasking D) : Assembly env p As at' stack (sparing call free at' stack) C D R X (169 :: free) :=
  have run (v i) (hi : i ∈ reach D) : sparing call free at' stack ((D.paced v).runOf i) = call ((D.paced v).runOf i) :=
    spared (by rw [run_paced]; simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 u).1 i (by simpa [reach, Paces.beyond] using hi))
  have wipe (E) : sparing call free at' stack (wipeRun E) = call (wipeRun E) := spared (show asks [256] = false by decide)
  { some := M.some
    form := fun r => by
      cases a : asks r.prog
      · obtain ⟨mo, sh, un, e, b, c, d⟩ := M.form r
        rw [spared a]
        refine ⟨mo, sh, 169 :: un, ?_, List.cons_subset_cons _ b, List.forall_mem_cons.2 ⟨.inl ⟨.head _, by decide⟩, fun k hk => (c k hk).imp_left fun q => ⟨.tail _ q.1, q.2⟩⟩, d⟩
        have : r.consts.filter (!(169 :: un).contains ·.1) = r.consts.filter (!un.contains ·.1) := List.filter_congr fun x hx => by
          cases q : un.contains x.1
          · have := s r a x (by rw [e]; exact List.mem_filter.2 ⟨hx, by simp only [q]; rfl⟩)
            simp only [List.contains_cons, q, beq_eq_false_iff_ne.2 this]; rfl
          · simp only [List.contains_cons, q, Bool.or_true]
        rw [this]; exact e
      · obtain ⟨_, _, _, -, -, -, d⟩ := M.form (wipeRun (D.paced 0))
        rw [M.deep (wipeRun (D.paced 0)) 0 rfl Paces.wipes] at d
        refine ⟨[119], [], 169 :: free, by simp only [sparing, a, if_true], fun _ h => h, fun k hk => ?_, by simpa only [sparing, a, if_true] using d⟩
        by_cases z : k = 119
        exacts [.inr (z ▸ .head _), .inl ⟨hk, z⟩]
    deep := fun r v e h => by
      cases a : asks r.prog
      · rw [spared a]; exact M.deep r v e h
      · simp only [sparing, a, if_true]
    sound := M.sound
    serves := fun A hA v i hi hv => by rw [Serves, run v i hi, ← Serves]; exact M.serves A hA v i hi hv
    told := fun A hA v i hi hv => run v i hi ▸ M.told A hA v i hi hv
    cleans := fun A hA v hv => wipe _ ▸ M.cleans A hA v hv }

theorem Writers.unchosen (W : Writers env p As call C D R' X free st pace) (u : unasking D) : Writers env p As (sparing call free at' stack) C D R' X (169 :: free) st pace :=
  have piece {i} (hi : i ∈ [0, 1, 3]) {x} (hx : x ∈ D.pieces i) (v) : sparing call free at' stack (onCells (D.paced v) st x.1) = call (onCells (D.paced v) st x.1) :=
    spared (by simpa [onCells, plain] using List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 u).2 i hi) x hx)
  { once := W.once
    stepped := fun i hi => let ⟨m, a, b⟩ := W.stepped i hi
      ⟨m, a, b.among fun _ hx _ q A hA v hv => piece hi hx v ▸ q A hA v ⟨hv.1, fun n => hv.2 (by simpa using n)⟩⟩
    told := fun i hi x hx A hA v hv => piece hi hx v ▸ W.told i hi x hx A hA v hv }

variable (M : Assembly env p As at' stack call C D R X free) (W : Writers env p As call C D R' X free st pace) (s : allSmall D) (c : Omits call) (u : unasking D)
include M W s c u
/-- STATUS: `Readies.crossed_on` where the stand-in and the premise leave the word CHOICE free. -/
theorem Readies.unchosen {i} (h : ∀ u, ForeignOn (Built D (169 :: free) [i]) env p at' stack As "fastp_code" [u] control place Y) (hi : i ∈ [0, 3]) (k : Readies C X D (169 :: free) pace P i) : PreparesFrom Y C X D P i :=
  k.whole_on (AssemblyBy.unchosen M c u) (W.unchosen u) s h hi
/-- STATUS: and `Starts.crossed_on`. -/
theorem Starts.unchosen {head known} (h : ∀ u, ForeignOn (Built D (169 :: free) [0, 1]) env p at' stack As "fastp_code" [u] control place Y) (k : Starts C X D (169 :: free) pace P head known) : MakesFrom Y C X D P head known :=
  k.whole_on (AssemblyBy.unchosen M c u) (W.unchosen u) s h

end NistP.Small.Across
