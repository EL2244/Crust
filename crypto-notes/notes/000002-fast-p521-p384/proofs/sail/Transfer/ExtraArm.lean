import Transfer.SmallArm
import NistP.Small.Extra.Arm
/-! # The statements on the programs of fastp_extend on AArch64, on a processor -/
namespace Compose.Arm
open NistP Isa Isa.Core Isa.Sym NistP.Word NistP.Small NistP.Small.A64
variable [Routines]

/-! ## Statements (trusted): those of Extra/Arm.lean, without the observer -/

def HandsOn (E : Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (D : Dump) (dit : W) (i : ℕ) : Prop :=
  let g := call p F (D.run i); let n := p.data.length
  (∃ c f, ValidOverOn E sym p c (n + 6) [n + 4, n + 5] f ∧ g.opens (aapcs dit) n c ∧ g.returns (aapcs dit) n c ∧ keeps dit c ∧
    (∀ x, Promise C D X i x (f x) ∧ Computes C D R X i x (f x)) ∧ ∀ x, f x = f (words x (List.range g.nArg))) ∧
  ∃ c f, ValidOverOn E sym p c (n + 6) [n + 4, n + 5] f ∧ g.opens (aapcs dit) n c ∧ g.returns (aapcs dit) n c ∧ g.settles n c ∧ ∀ x, f x = f (words x (List.range g.nArg))

def EightOn (E : Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (D : Dump) (dit : W) : Prop :=
  let g := call p F (D.run 98); let n := p.data.length
  (∃ c f, ValidOn E sym p c f (fun _ => True) ∧ g.secret ∧ g.opens (aapcs dit) n c ∧ g.returns (aapcs dit) n c ∧ keeps dit c ∧ confined n c g.memOut ∧ ∀ x, Promise C D X 98 x (f x)) ∧
  (∃ f, RunsOn E sym p (aapcs dit) g 100 f ∧ ∀ x, Computes C D R X 98 x (f x)) ∧ ∃ f, SettledOn E sym p (aapcs dit) g f

/-- The further programs of fastp_extend in all modes: on secrets, on public data (more), with the output on the input, and on eight digests -/
def ExtraOn (E : ℕ → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (D₀ : Dump) (more : List ℕ) : Prop :=
  ProgramsOn E sym p C R X F D₀ (extraSecrets ++ more) ∧ ∀ m ∈ modes, ∀ cpu pace, let D := inMode D₀ m.1 cpu pace
    (∀ i ∈ more, ∃ f, SettledOn (E m.1) sym p (aapcs m.2) (call p F (D.run i)) f) ∧ (∀ i ∈ lifts, HandsOn (E m.1) sym p C R X F D m.2 i) ∧
    ∀ n ∈ strides, EightOn (E m.1) sym p C R X F (inMode (D₀.strided n) m.1 cpu pace) m.2
omit [Routines] in
def ExtraCarried (E : ℕ → Cpu) (sym : Sym → W) (p : Program) (F : Field) (D₀ : Dump) (more : List ℕ) : Prop :=
  ProgramsCarried E sym p F D₀ (extraSecrets ++ more) ∧ ∀ m ∈ modes, ∀ cpu pace, (∀ i ∈ lifts, CarriedAs true (E m.1) sym p (aapcs m.2) (call p F ((inMode D₀ m.1 cpu pace).run i))) ∧
    ∀ n ∈ strides, CarriedAs false (E m.1) sym p (aapcs m.2) (call p F ((inMode (D₀.strided n) m.1 cpu pace).run 98))

/-! ## Proofs -/
variable {Z : Plan} {E : ℕ → Cpu} {sym : Sym → W} {p : Program} {C : Curve} {U : Setup} {d : Done} {D : Dump} {groups : List (List A64.Mode)} {F : Field} {more : List ℕ}

omit [Routines] in
def ExtraCome (Z : Plan) (p : Program) (sym : Sym → W) (F : Field) (D : Dump) (more : List ℕ) : Prop := ∀ m ∈ modes, ∀ cpu pace,
  (∀ i ∈ extraSecrets ++ more, RunComes Z p sym F (inMode D m.1 cpu pace) m i) ∧ (∀ i ∈ lifts, Comes Z p (only (offered m.1) p) sym (call p F ((inMode D m.1 cpu pace).run i)) m.2 true) ∧
    ∀ n ∈ strides, Comes Z p (only (offered m.1) p) sym (call p F ((inMode (D.strided n) m.1 cpu pace).run 98)) m.2 false

theorem extra_come {R : C.S} {X : Format C.p} (L : Inj p sym) (P : Planned (envOf (Z.guarded (only (offered 0) p)) sym) (Z.guarded (only (offered 0) p)) C R X d) (gs : groups.flatten = modes)
    {v0 v8 v16 v24} (e : Z.guarded (only (offered 0) p) = v0 ∧ Z.guarded (only (offered 8) p) = v8 ∧ Z.guarded (only (offered 16) p) = v16 ∧ Z.guarded p = v24)
    (a : groups.all fun ms => (extraSecrets ++ more).all fun i => passes Z p v0 v8 v16 v24 U d d D ms (kind D i) (·.run i))
    (b : groups.all fun ms => lifts.all fun i => passes Z p v0 v8 v16 v24 U d d D ms handing (·.run i))
    (c : groups.all fun ms => strides.all fun n => passes Z p v0 v8 v16 v24 U d d (D.strided n) ms (eight (D.strided n)) (·.run 98)) : ExtraCome Z p sym U.F D more := fun m hm cpu pace => by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rw [← gs] at hm
  refine ⟨some_come L P a m hm cpu pace, fun i hi => ?_, fun n hn => ?_⟩
  · obtain ⟨ms, x, y⟩ := of_groups b hm hi; rw [call_run]; exact passes_sound L P y m x
  · obtain ⟨ms, x, y⟩ := of_groups c hm hn; rw [call_run]; exact passes_sound L P y m x

theorem extra_on {R : ℕ} {X : Format C.p} (Y : Follows Z E sym p) (h : ExtraCome Z p sym F D more) (lt : ∀ i ∈ extraSecrets ++ more, i < 100)
    (a : ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ extraSecrets ++ more, A64.Extra (envOf p sym) p C R X F (inMode D m.1 cpu pace) m i)
    (b : ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ more, ∃ f, Settled (envOf p sym) p (aapcs m.2) (call p F ((inMode D m.1 cpu pace).run i)) f)
    (c : ∀ m ∈ modes, ∀ cpu pace, ∀ i ∈ lifts, Hands (envOf p sym) p C R X F (inMode D m.1 cpu pace) m i)
    (r : ∀ m ∈ modes, ∀ cpu pace, ∀ n ∈ strides, Reads (envOf p sym) p C R X F (inMode (D.strided n) m.1 cpu pace) m)
    (s : ∀ m ∈ modes, ∀ cpu pace, ∀ n ∈ strides, ∃ f, Settled (envOf p sym) p (aapcs m.2) (call p F ((inMode (D.strided n) m.1 cpu pace).run 98)) f) : ExtraOn E sym p C R X F D more := by
  refine ⟨programs (env := envOf p sym) lt (fun m hm cpu pace i hi => Y.link ((h m hm cpu pace).1 i hi)) fun m hm cpu pace i hi => ⟨(a m hm cpu pace i hi).1, (a m hm cpu pace i hi).2.2.1⟩,
    fun m hm cpu pace => ⟨fun i hi => ?_, fun i hi => ?_, fun n hn => ?_⟩⟩
  · have t := Y.link ((h m hm cpu pace).1 i (List.mem_append_right _ hi))
    generalize ((inMode D m.1 cpu pace).run i).secret = o at t
    exact (b m hm cpu pace i hi).imp fun _ => Link.settled (by cases o; exacts [t, t.less])
  · have t := Y.link ((h m hm cpu pace).2.1 i hi)
    obtain ⟨⟨f, ⟨⟨k, v, o, r, w, -⟩, -⟩, z⟩, g, k', v', o', r', z'⟩ := c m hm cpu pace i hi
    exact ⟨⟨k, f, t.lap o r v, o, r, w, z⟩, k', g, t.lap o' r' v', o', r', z'⟩
  · have t := Y.link ((h m hm cpu pace).2.2 n hn)
    obtain ⟨⟨k, f, v, w, o, q, z⟩, -, ⟨g, x, y⟩, -⟩ := r m hm cpu pace n hn
    exact ⟨⟨k, f, t.valid o q v, w, o, q, z⟩, ⟨g, Link.runs (by simpa using t) x, y⟩, (s m hm cpu pace n hn).imp fun _ => t.settled⟩

/-- Whatever holds of these calls wherever the text lies -/
theorem extra_carried (Y : Follows Z E sym p) (h : ExtraCome Z p sym F D more) : ExtraCarried E sym p F D more :=
  ⟨fun m hm cpu pace i hi => carried_as Y.loaded (Y.link ((h m hm cpu pace).1 i hi)),
    fun m hm cpu pace => ⟨fun i hi => carried_as Y.loaded (Y.link ((h m hm cpu pace).2.1 i hi)), fun n hn => carried_as Y.loaded (Y.link ((h m hm cpu pace).2.2 n hn))⟩⟩

end Compose.Arm
