import Transfer.Small
import NistP.Small.X86.Settled
import NistP.Small.Extra.Quiet
import NistP.Small.Extra.Over
/-! # The statements on calls of machine_x86_64.S, on a processor -/
namespace Compose.X86
open NistP Isa Isa.Core Isa.X86 Isa.Sym NistP.Word NistP.SmallBase NistP.SmallBase.Trace NistP.Small NistP.Small.X86

/-! ## Statements (trusted): those of Small/Over.lean, X86/Main.lean, X86/Settled.lean, X86/Parts/Joined*.lean and Extra/, without the observer -/

variable [rt : Routines]
def KeepsOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop :=
  let g := call p F (D.run i); let n := p.data.length
  if (D.run i).secret then ∃ c f, ValidOverOn (E g) sym p c (n + 6) [n + 4, n + 5] f ∧ g.opens sysV n c ∧ g.returns sysV n c ∧
    g.wipes sysV n (depth g.toRun) c ∧ zeroed (scratch sysV F.ifma) c ∧ p.forSecrets g.entry ∧ ∀ x, Promise C D X i x (f x)
  else ∃ c, ValidROn (E g) sym p c (fun _ => True) (Promise C D X i) ∧ g.opens sysV n c ∧ g.returns sysV n c

def LeavesOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop :=
  (D.run i).secret = false ∧ ∃ f, SettledOn (E (call p F (D.run i))) sym p sysV (call p F (D.run i)) f ∧ ∀ x, Promise C D X i x (f x) ∧ Computes C D R X i x (f x)

def DigestsOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (X : Format C.p) (F : Field) (D : Dump) (n : ℕ) : Prop :=
  let g := call p F (digestRun D n)
  ∀ cold, ∃ c f, ValidOn (E g) sym p c f (fun y => F.ifma ∨ (y.getD (g.atControl + 1 + 119) 0).getLsbD 2 = cold) ∧ g.secret ∧ g.opens sysV p.data.length c ∧ g.returns sysV p.data.length c ∧
    g.tidy sysV p.data.length c ∧ g.unwritten p.data.length c ∧ p.forSecrets g.entry ∧
    ∀ y ι (b : Bytes), (∀ g ∈ Dump.bytesGiven 0 0 n, g.Holds X ι y) → ι 0 = values b → b.length = n → Shows X (f y) [.data 0 [0], .data 0 (number9 1)] [[0], [beNat b]]

def WipesOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (F : Field) (D : Dump) : Prop :=
  let g := call p F (wipeRun D)
  ∃ c f, ValidOn (E g) sym p c f (fun _ => True) ∧ g.opens sysV p.data.length c ∧ g.returns sysV p.data.length c ∧ g.wipes sysV p.data.length margin c

/-- All that is stated of the entry of a field without routines: its programs on secrets and on public data, what the proofs of the C and the Rust take, digests, the program that only clears, and the writers of combs. -/
def FieldOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D₀ : Dump) : Prop :=
  (∀ v < 16, let D := D₀.paced v
    (∀ i ∈ X86.secrets, KeepsOn E sym p C X F D i) ∧ (∀ i ∈ publics, LeavesOn E sym p C R X F D i) ∧ ∀ i ∈ D₀.numbers, ComputesOn E sym p sysV (call p F) C D R X i) ∧
  (∀ v ∈ pacesOf 2, let D := D₀.paced v
    KeepsOn E sym p C X F D 2 ∧ ComputesOn E sym p sysV (call p F) C D R X 2 ∧ (∀ n ≤ D₀.form.size, DigestsOn E sym p C X F D n ∧ ComputesOn E sym p sysV (call p F) C D R X (100 + n)) ∧
    WipesOn E sym p F D ∧ CleansOn (E (call p F (wipeRun D))) sym p sysV (call p F (wipeRun D)) F.ifma) ∧
  ∀ x ∈ F.each [0, 1, 3], Prep.Stepped (fun l f => ∀ v ∈ x.1, let g := call p F (writerRun (D₀.paced v) l); SettledOn (E g) sym p sysV g f) C R X D₀ (state D₀) (inState D₀) x.2

omit rt in
/-- What is stated of the entry of a field under the word CHOICE of D: the runs that call routines, and what the proof of the C takes of all runs. -/
def SetOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : ℕ) (X : Format C.p) (F : Field) (D : Dump) (paces : ℕ → List ℕ) : Prop :=
  ∃ _ : Routines, D.Ok C R ∧ (∀ i ∈ D.own, ∀ v ∈ paces i, KeepsOn E sym p C X F (D.paced v) i) ∧ JoinedOn E sym p sysV (call p F) C D R X F.ifma paces ∧
    AnyOn E sym p sysV (call p F) C D D R X F.ifma paces

def HandsOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop :=
  let g := call p F (D.run i); let n := p.data.length
  ∃ f, (∃ c, ValidOverOn (E g) sym p c (n + 6) [n + 4, n + 5] f ∧ g.opens sysV n c ∧ g.returns sysV n c ∧ g.settles n c ∧ ∀ x, f x = f (words x (List.range g.nArg))) ∧
    ∀ x, Promise C D X i x (f x) ∧ Computes C D R X i x (f x)

def EightOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D : Dump) : Prop :=
  let g := call p F (D.run 98); let n := p.data.length
  (∃ c f, ValidOn (E g) sym p c f (fun _ => True) ∧ g.secret ∧ g.opens sysV n c ∧ g.returns sysV n c ∧ g.unwritten n c ∧ g.narrow n c ∧ p.forSecrets g.entry ∧ ∀ x, Promise C D X 98 x (f x)) ∧
  (∃ f, RunsOn (E g) sym p sysV g 100 f ∧ ∀ x, Computes C D R X 98 x (f x)) ∧ ∃ f, SettledOn (E g) sym p sysV g f

/-- The further programs of fastp_extend: on secrets, on public data (more), with the output on the input, and on eight digests; all lists those that the proof of the C takes. -/
def ExtraOn (E : Small.Call → Cpu) (sym : Sym → W) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D₀ : Dump) (more all : List ℕ) : Prop :=
  ∀ v < 16, let D := D₀.paced v
    (∀ i ∈ extraSecrets, KeepsOn E sym p C X F D i) ∧ (∀ i ∈ more, LeavesOn E sym p C R X F D i) ∧ (∀ i ∈ extraOutputs, HandsOn E sym p C R X F D i) ∧
    (∀ i ∈ all, ComputesOn E sym p sysV (call p F) C D R X i) ∧ ∀ l ∈ strides, EightOn E sym p C R X F ((D₀.strided l).paced v)

/-! ## Proofs -/
variable {env : Env} {E : Small.Call → Cpu} {p : Program} {C : Curve} {R : C.S} {X : Format C.p} {F : Field} {D : Dump}

omit rt in
/-- Calls that return wherever the text lies carry over to E. -/
def Carry (env : Env) (E : Small.Call → Cpu) (p : Program) (F : Field) : Prop := ∀ r ov P, (∀ env, Loaded env p → Back env p sysV (call p F r) ov P fun _ _ => True) → Link env (E (call p F r)) p sysV (call p F r) ov P

variable (t : Carry env E p F)
include t
omit rt in
theorem Carry.carried (L : Loaded env p) (r : NistP.Small.Run) : let g := call p F r; Carried (E g) env.sym p sysV g := Compose.carried L (t r)
theorem Carry.keeps (v : X86.Keeps env p C X F D i) (a : ∀ env, Loaded env p → ∃ _ : Routines, X86.Keeps env p C X F D i) : KeepsOn E env.sym p C X F D i := by
  unfold KeepsOn X86.Keeps at *
  cases s : (D.run i).secret <;> simp only [s, if_true, Bool.false_eq_true, if_false] at v a ⊢
  · obtain ⟨c, v, o, r⟩ := v
    exact ⟨c, (t _ _ _ fun _ l => let ⟨_, _, v, o, r⟩ := a _ l; .validR o r v).validR o r v, o, r⟩
  · obtain ⟨c, f, v, o, r, w⟩ := v
    exact ⟨c, f, (t _ _ _ fun _ l => let ⟨_, _, _, v, o, r, _⟩ := a _ l; .lap o r v fun _ _ _ _ _ _ _ => trivial).lap o r v, o, r, w⟩
omit rt in
theorem Carry.settled (v : Settled env p sysV (call p F r) f) (a : ∀ env, Loaded env p → ∃ f, Settled env p sysV (call p F r) f) : SettledOn (E (call p F r)) env.sym p sysV (call p F r) f :=
  (t _ _ _ fun _ l => let ⟨_, _, v, o, r, _⟩ := a _ l; .valid o r v fun _ _ _ _ _ _ _ => trivial).settled v
theorem Carry.leaves (v : X86.Leaves env p C R X F D i) (a : ∀ env, Loaded env p → ∃ _ : Routines, X86.Leaves env p C R X F D i) : LeavesOn E env.sym p C R X F D i :=
  let ⟨w, f, x, z⟩ := v; ⟨w, f, t.settled x fun _ l => let ⟨_, _, f, x, _⟩ := a _ l; ⟨f, x⟩, z⟩
omit rt in
theorem Carry.runs (v : Performs env p sysV (call p F r) i f) (a : ∀ env, Loaded env p → ∃ f, Performs env p sysV (call p F r) i f) : RunsOn (E (call p F r)) env.sym p sysV (call p F r) i f :=
  (t _ _ _ fun _ l => let ⟨_, z⟩ := a _ l; performs_back z fun _ _ _ _ _ _ _ _ => trivial).runs v
theorem Carry.computes (a : ∀ env, Loaded env p → Serves env p sysV (call p F) C D R X i) (L : Loaded env p) : ComputesOn E env.sym p sysV (call p F) C D R X i :=
  let ⟨g, x, y⟩ := a _ L; ⟨g, t.runs x fun _ l => (a _ l).imp fun _ => And.left, y⟩
omit rt in
theorem Carry.cleans (a : ∀ env, Loaded env p → Cleans env p sysV (call p F r) w) (L : Loaded env p) : CleansOn (E (call p F r)) env.sym p sysV (call p F r) w :=
  (t _ _ _ fun _ l => let ⟨_, _, _, v, o, r, _⟩ := a _ l; .valid o r v fun _ _ _ _ _ _ _ => trivial).cleans (a _ L)
theorem Carry.digests (v : Digests env p C X F D n) (a : ∀ env, Loaded env p → ∃ _ : Routines, Digests env p C X F D n) : DigestsOn E env.sym p C X F D n := fun cold => by
  obtain ⟨c, f, x, w, o, r, z⟩ := v cold
  refine ⟨c, f, (t _ _ _ fun _ l => ?_).valid o r x, w, o, r, z.1, z.2.1, z.2.2.1, z.2.2.2⟩
  obtain ⟨_, k⟩ := a _ l; obtain ⟨_, _, x, -, o, r, -⟩ := k cold; exact .valid o r x fun _ _ _ _ _ _ _ => trivial
theorem Carry.joined (L : Loaded env p) (v : Text.JoinedAt env p sysV (call p F) C D R X w paces) (a : ∀ env, Loaded env p → ∃ _ : Routines, Text.JoinedAt env p sysV (call p F) C D R X w paces) :
    JoinedOn E env.sym p sysV (call p F) C D R X w paces :=
  let ⟨_, g, y, z⟩ := v
  ⟨fun u m => t.cleans (fun _ l => let ⟨_, k⟩ := a _ l; k.1 u m) L, g, fun i m u n => ⟨(y i m u n).1, t.runs (y i m u n).2 fun _ l => let ⟨_, _, _, k, _⟩ := a _ l; ⟨_, (k i m u n).2⟩⟩, z⟩
theorem Carry.any (L : Loaded env p) (v : Text.JoinedAny env p sysV (call p F) C D D₀ R X w paces) (a : ∀ env, Loaded env p → ∃ _ : Routines, Text.JoinedAny env p sysV (call p F) C D D₀ R X w paces) :
    AnyOn E env.sym p sysV (call p F) C D D₀ R X w paces :=
  let ⟨_, g, y, z⟩ := v
  ⟨fun u m => t.cleans (fun _ l => let ⟨_, k⟩ := a _ l; k.1 u m) L, g, fun i m u n => ⟨(y i m u n).1, t.runs (y i m u n).2 fun _ l => let ⟨_, _, _, k, _⟩ := a _ l; ⟨_, (k i m u n).2⟩⟩, z⟩
theorem Carry.field {D₀ : Dump} (L : Loaded env p)
    (a : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ X86.secrets, X86.Keeps env p C X F (D₀.paced v) i) (b : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ publics, X86.Leaves env p C R X F (D₀.paced v) i)
    (f : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ D₀.numbers, Serves env p sysV (call p F) C (D₀.paced v) R X i)
    (a' : ∀ {env}, Loaded env p → ∀ v ∈ pacesOf 2, X86.Keeps env p C X F (D₀.paced v) 2) (f' : ∀ {env}, Loaded env p → ∀ v ∈ pacesOf 2, Serves env p sysV (call p F) C (D₀.paced v) R X 2)
    (d : ∀ {env}, Loaded env p → ∀ v ∈ pacesOf 2, ∀ n ∈ List.range (D₀.form.size + 1), Digests env p C X F (D₀.paced v) n)
    (d' : ∀ {env}, Loaded env p → ∀ v ∈ pacesOf 2, ∀ n ≤ D₀.form.size, Serves env p sysV (call p F) C (D₀.paced v) R X (100 + n)) (e : ∀ {env}, Loaded env p → ∀ v ∈ pacesOf 2, Wipes env p F (D₀.paced v))
    (k : ∀ {env}, Loaded env p → ∀ v ∈ pacesOf 2, Cleans env p sysV (call p F (wipeRun (D₀.paced v))) F.ifma)
    (c : ∀ {env}, Loaded env p → ∀ x ∈ F.each [0, 1, 3], Prep.Stepped (fun l f => ∀ v ∈ x.1, Settled env p sysV (call p F (writerRun (D₀.paced v) l)) f) C R X D₀ (state D₀) (inState D₀) x.2) :
    FieldOn E env.sym p C R X F D₀ := by
  refine ⟨fun v hv => ⟨fun i hi => t.keeps (a L v hv i hi) fun _ l => ⟨rt, a l v hv i hi⟩, fun i hi => t.leaves (b L v hv i hi) fun _ l => ⟨rt, b l v hv i hi⟩, fun i hi => t.computes (fun _ l => f l v hv i hi) L⟩,
    fun v hv => ⟨t.keeps (a' L v hv) fun _ l => ⟨rt, a' l v hv⟩, t.computes (fun _ l => f' l v hv) L, fun n hn => ⟨t.digests (d L v hv n (List.mem_range.2 (by omega))) fun _ l => ⟨rt, d l v hv n (List.mem_range.2 (by omega))⟩, t.computes (fun _ l => d' l v hv n hn) L⟩, ?_, t.cleans (fun _ l => k l v hv) L⟩,
    fun x hx => stepped (c L x hx) fun y hy _ q v m => t.settled (q v m) fun _ l => let ⟨_, z, _⟩ := c l x hx; let ⟨_, _, f, z, _⟩ := piece z y hy; ⟨f, z v m⟩⟩
  · obtain ⟨c, f, x, o, r, w⟩ := e L v hv
    exact ⟨c, f, (t _ _ _ fun _ l => let ⟨_, _, x, o, r, _⟩ := e l v hv; .valid o r x fun _ _ _ _ _ _ _ => trivial).valid o r x, o, r, w⟩

theorem Carry.extra {D₀ : Dump} {more all : List ℕ} (L : Loaded env p) (a : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ extraSecrets, X86.Keeps env p C X F (D₀.paced v) i)
    (b : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ more, X86.Leaves env p C R X F (D₀.paced v) i) (c : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ extraOutputs, X86.Hands env p C R X F (D₀.paced v) i)
    (d : ∀ {env}, Loaded env p → ∀ v < 16, ∀ i ∈ all, Serves env p sysV (call p F) C (D₀.paced v) R X i)
    (e : ∀ {env}, Loaded env p → ∀ v < 16, ∀ l ∈ strides, let D := (D₀.strided l).paced v; Reads8 env p sysV (call p F) C X D ∧ Serves8 env p sysV (call p F) C D R X)
    (f : ∀ {env}, Loaded env p → ∀ v < 16, ∀ l ∈ strides, ∃ f, Settled env p sysV (call p F (((D₀.strided l).paced v).run 98)) f) : ExtraOn E env.sym p C R X F D₀ more all := by
  refine fun v hv => ⟨fun i hi => t.keeps (a L v hv i hi) fun _ l => ⟨rt, a l v hv i hi⟩, fun i hi => t.leaves (b L v hv i hi) fun _ l => ⟨rt, b l v hv i hi⟩, fun i hi => ?_,
    fun i hi => t.computes (fun _ l => d l v hv i hi) L, fun n hn => ⟨?_, ?_, (f L v hv n hn).imp fun _ x => t.settled x fun _ l => f l v hv n hn⟩⟩
  · obtain ⟨g, ⟨k, x, o, r, w⟩, z⟩ := c L v hv i hi
    exact ⟨g, ⟨k, (t _ _ _ fun _ l => let ⟨_, ⟨_, x, o, r, _⟩, _⟩ := c l v hv i hi; .lap o r x fun _ _ _ _ _ _ _ => trivial).lap o r x, o, r, w⟩, z⟩
  · obtain ⟨k, g, x, w, o, r, z⟩ := (e L v hv n hn).1
    exact ⟨k, g, (t _ _ _ fun _ l => let ⟨_, _, x, _, o, r, _⟩ := (e l v hv n hn).1; .valid o r x fun _ _ _ _ _ _ _ => trivial).valid o r x, w, o, r, z⟩
  · exact (e L v hv n hn).2.imp fun _ x => ⟨t.runs x.1 fun _ l => (e l v hv n hn).2.imp fun _ => And.left, x.2⟩

omit rt in
theorem Carry.set {R : ℕ} {paces} (L : Loaded env p) (a : ∀ {env}, Loaded env p → ∃ _ : Routines, D.Ok C R ∧ (∀ i ∈ D.own, ∀ v ∈ paces i, X86.Keeps env p C X F (D.paced v) i) ∧
    Text.JoinedAt env p sysV (call p F) C D R X F.ifma paces ∧ Text.JoinedAny env p sysV (call p F) C D D R X F.ifma paces) : SetOn E env.sym p C R X F D paces :=
  let ⟨T, o, x, y, z⟩ := a L
  ⟨T, o, fun i m v n => t.keeps (x i m v n) fun _ l => (a l).imp fun _ h => h.2.1 i m v n, t.joined L y fun _ l => (a l).imp fun _ h => h.2.2.1, t.any L z fun _ l => (a l).imp fun _ h => h.2.2.2⟩

end Compose.X86
