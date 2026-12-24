import Compose.Met
import NistP.Small.Served.JoinedAt
import NistP.Small.Text.AnyJoin
import NistP.Small.Settle
import NistP.Small.Call
import NistP.Small.Prep.Builds
/-! # The statements on calls of the C and Rust code's assembly, on a processor -/
namespace Compose
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Small

/-! ## Statements (trusted): those of Isa/Reach.lean, Small/Overlap.lean, Settle.lean and Served/, without the observer -/

def ValidROn (E : Cpu) (sym : Sym → W) (p : Program) (c : Contract) (P : List W → Prop) (R : List W → List W → Prop) : Prop :=
  ∀ β x s, Layout (bare sym) p c β → c.Pre (bare sym) p β x s → P x → E s (bytes (Event.Safe β (c.all p))) fun s' => ∃ y, c.Post (bare sym) p β x y s s' ∧ R x y

def ValidOverOn (E : Cpu) (sym : Sym → W) (p : Program) (c : Contract) (out : Nat) (ins : List Nat) (f : List W → List W) : Prop :=
  ∀ β x s, Layout (bare sym) p { c with regions := apartFrom [out] c.regions } β → Layout (bare sym) p { c with regions := apartFrom ins c.regions } β → c.Pre (bare sym) p β x s →
    E s (bytes (Event.Safe β (c.all p))) (c.Post (bare sym) p β x (f x) s)

def RunsOn (E : Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (g : Call) (i : ℕ) (f : List W → List W) : Prop :=
  ∃ c, (ValidOverOn E sym p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∨ ValidOn E sym p c f (fun _ => True) ∧ ¬ (g.secret = true ∧ i < 100)) ∧
    g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ (100 ≤ i → g.unwritten p.data.length c)

/-- Whatever contract that opens and returns the call g, with any further property K, holds wherever the text lies, holds on E. -/
def Carried (E : Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (g : Call) : Prop := let n := p.data.length; ∀ K : Contract → (List W → List W) → Prop,
  (∀ P, (∀ env, Loaded env p → ∃ c f, Isa.Valid env p c f P ∧ g.opens A n c ∧ g.returns A n c ∧ K c f) → ∃ c f, ValidOn E sym p c f P ∧ g.opens A n c ∧ g.returns A n c ∧ K c f) ∧
  ((∀ env, Loaded env p → ∃ c f, ValidOver env p c (n + 6) [n + 4, n + 5] f ∧ g.opens A n c ∧ g.returns A n c ∧ K c f) →
    ∃ c f, ValidOverOn E sym p c (n + 6) [n + 4, n + 5] f ∧ g.opens A n c ∧ g.returns A n c ∧ K c f)

def SettledOn (E : Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (g : Call) (f : List W → List W) : Prop :=
  ∃ c, ValidOn E sym p c f (fun _ => True) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.settles p.data.length c ∧ ∀ x, f x = f (NistP.Small.words x (List.range g.nArg))

def CleansOn (E : Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (g : Call) (wide : Bool) : Prop :=
  g.prog = [256] ∧ g.secret = true ∧ ∃ c, ValidOn E sym p c (fun _ => [0]) (fun _ => True) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧
    g.wipes A p.data.length 16384 c ∧ g.spares p.data.length c ∧ zeroed (scratch A wide) c

def ComputesOn [Routines] (E : Call → Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (call : Run → Call) (C : NistP.Curve) (D : Dump) (R : C.S) (X : Format C.p) (i : ℕ) : Prop :=
  ∃ f, RunsOn (E (call (D.runOf i))) sym p A (call (D.runOf i)) i f ∧ ∀ x, Computes C D R X i x (f x)

open Text in
def JoinedOn [Routines] (E : Call → Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (call : Run → Call) (C : NistP.Curve) (D : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) : Prop :=
  (∀ v ∈ paces 99, CleansOn (E (call (wipeRun (D.paced v)))) sym p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ RunsOn (E (call ((D.paced v).runOf i))) sym p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → ∀ P a n, AnswersOver C D R X P a n →
      AnswersWith (outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)) J control) C D X P a n

open Text in
def AnyOn [Routines] (E : Call → Cpu) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (call : Run → Call) (C : NistP.Curve) (D D₀ : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) : Prop :=
  (∀ v ∈ paces 99, CleansOn (E (call (wipeRun (D.paced v)))) sym p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ RunsOn (E (call ((D.paced v).runOf i))) sym p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → let f i x := (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)
      Obeys (outside D f J control) C D₀ R X f ∧ ∀ P a short, AnswersAny C D₀ R X P a short → AnyWith (outside D f J control) C D₀ X P a short

/-- The premises can hold. -/
def CallMet (Ready : State → May → Prop) (Away : W → Prop) (sym : Sym → W) (p : Program) (A : NistP.Small.Abi) (g : Call) : Prop :=
  ∀ c, g.opens A p.data.length c → g.returns A p.data.length c → Met Ready Away sym p c g.atControl

/-! ## Proofs -/
variable {env env' : Env} {E : Cpu} {p : Program} {A : NistP.Small.Abi} {g : Call} {c c' : Contract} {P : List W → Prop}

def plainVal : Val → Bool | .code _ => false | _ => true
theorem known_plain (g : Call) k v (h : g.known.get k = some v) : plainVal v = true := by
  have step {α} (l : List α) (a : α → Nat) (b : α → Val) (hb : ∀ x, plainVal (b x) = true) (t : Trie Val) (ht : ∀ k v, t.get k = some v → plainVal v = true) :
      ∀ k v, (l.foldl (fun t e => t.set (a e) (b e)) t).get k = some v → plainVal v = true := by
    induction l generalizing t with
    | nil => exact ht
    | cons x l ih => exact ih _ fun k v h => by rw [Trie.get_set] at h; split at h; (cases h; exact hb x); exact ht k v h
  exact step _ _ _ (fun _ => rfl) _ (step _ _ _ (fun _ => rfl) _ fun _ _ h => by simp at h) k v h
theorem pre_plain : ∀ e ∈ g.pre A n, plainVal e.2 = true := fun e h => by
  simp only [Call.pre, Call.cells, List.mem_append, List.mem_cons, List.mem_map, or_assoc] at h
  rcases h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> try rfl
  cases z : g.known.get k; exacts [rfl, known_plain g k _ z]
theorem opened (h : g.opens A n c = true) : c.entry = g.entry ∧ c.regions = g.regions A n ∧ c.aligns = g.aligns A n ∧ c.pre = g.pre A n := by
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
theorem exits (h : g.returns A n c = true) : c.exit = .inp g.nArg := by
  simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2
def Lay (ov : Bool) (env : Env) (p : Program) (c : Contract) (β : ℕ → W) : Prop :=
  if ov then Layout env p { c with regions := apartFrom [p.data.length + 6] c.regions } β ∧ Layout env p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } β else Layout env p c β
/-- From the states in which the call begins, runs in env carry ov to E. -/
def Link (env : Env) (E : Cpu) (p : Program) (A : NistP.Small.Abi) (g : Call) (ov : Bool) (P : List W → Prop) : Prop :=
  ∀ β x s c, g.opens A p.data.length c → Lay ov (bare env.sym) p c β → c.Pre (bare env.sym) p β x s → P x →
    ∀ may Q, (∀ t, Q t → t.rip = x.getD g.nArg 0) → Gets env s (fun s' es => Q s' ∧ Keeps may es) → E s may Q
theorem Carries1.link (h : Carries1 env E) : Link env E p A g ov P := fun _ _ _ _ _ _ _ _ _ _ _ => h _ _ _
theorem post_rip (r : g.returns A n c = true) (k : c.Post env p β x y s t) : t.rip = x.getD g.nArg 0 := by have := k.1; rwa [exits r] at this
theorem Link.valid (t : Link env E p A g false P) (o : g.opens A p.data.length c = true) (r : g.returns A p.data.length c = true) (v : Isa.Valid env p c f P) : ValidOn E env.sym p c f P := fun β x s L a b => let ⟨_, v⟩ := v
  t β x s c o L a b _ _ (fun _ => post_rip r) fun u => let ⟨n, s', r, k, l⟩ := v β x s u (layout_bare L) (pre_bare a) b; ⟨n, s', _, r, post_bare k, safe_keeps l⟩
theorem Link.lap (t : Link env E p A g true fun _ => True) (o : g.opens A p.data.length c = true) (r : g.returns A p.data.length c = true) (v : ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f) :
    ValidOverOn E env.sym p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f := fun β x s L L' a => let ⟨_, v⟩ := v
  t β x s c o ⟨L, L'⟩ a trivial _ _ (fun _ => post_rip r) fun u => let ⟨n, s', r, k, l⟩ := v β x s u (layout_bare L) (layout_bare L') (pre_bare a); ⟨n, s', _, r, post_bare k, safe_keeps l⟩
theorem Link.validR (t : Link env E p A g false P) (o : g.opens A p.data.length c = true) (r : g.returns A p.data.length c = true) (v : ValidR env p c P R) : ValidROn E env.sym p c P R := fun β x s L a b =>
  t β x s c o L a b _ _ (fun _ ⟨_, k, _⟩ => post_rip r k) fun u => let ⟨n, s', es, y, r, k, z, l⟩ := v β x s u (layout_bare L) (pre_bare a) b; ⟨n, s', es, r, ⟨y, post_bare k, z⟩, safe_keeps l⟩
theorem Link.settled (t : Link env E p A g false fun _ => True) (v : Settled env p A g f) : SettledOn E env.sym p A g f := let ⟨c, v, o, r, k⟩ := v; ⟨c, t.valid o r v, o, r, k⟩
theorem Link.cleans (t : Link env E p A g false fun _ => True) (v : Cleans env p A g w) : CleansOn E env.sym p A g w := let ⟨x, y, c, z, o, r, w⟩ := v; ⟨x, y, c, t.valid o r z, o, r, w⟩
theorem layout_less (L : Layout env p c β) : Layout env p { c with regions := apartFrom l c.regions } β :=
  have k r (h : r ∈ Contract.all { c with regions := apartFrom l c.regions } p) : r ∈ c.all p := List.mem_append.2 ((all_without.1 h).imp id (·.1))
  ⟨L.1, fun r h => L.2 r (k r h), L.3, fun r h r' h' => L.4 r (k r h) r' (k r' h')⟩
theorem over_valid (v : ValidOver env p c out ins f) : Isa.Valid env p c f fun _ => True := v.imp fun _ v β x s u L a _ => v β x s u (layout_less L) (layout_less L) a
theorem Link.less (t : Link env E p A g true P) : Link env E p A g false P := fun β x s c o L => t β x s c o ⟨layout_less L, layout_less L⟩
theorem Link.runs (t : Link env E p A g (g.secret && i < 100) fun _ => True) (v : Performs env p A g i f) : RunsOn E env.sym p A g i f := by
  obtain ⟨c, v, o, r, w⟩ := v
  refine ⟨c, ?_, o, r, w⟩
  by_cases z : g.secret = true ∧ i < 100
  · rw [show (g.secret && decide (i < 100)) = true by simpa using z] at t; exact .inl (t.lap o r (v.resolve_right (·.2 z)))
  · rw [show (g.secret && decide (i < 100)) = false by simpa using z] at t; exact .inr ⟨t.valid o r (v.elim over_valid (·.1)), z⟩
theorem stepped [Routines] {Q Q'} (v : Prep.Stepped Q C R X D st m i) (h : ∀ x ∈ D.pieces i, ∀ f, Q x.1 f → Q' x.1 f) : Prep.Stepped Q' C R X D st m i := by
  obtain ⟨a, v, z⟩ := v
  refine ⟨a, ?_, z⟩
  clear z; generalize D.pieces i = l at v h
  induction v with
  | nil => exact .nil
  | cons x _ ih => exact .cons ⟨x.1, x.2.imp fun f q => ⟨h _ (.head _) f q.1, q.2⟩⟩ (ih fun x m => h x (.tail _ m))
theorem piece {α β} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') : ∀ x ∈ l, ∃ y, R x y := by
  induction h with
  | nil => nofun
  | cons x _ ih => exact List.forall_mem_cons.2 ⟨⟨_, x⟩, ih⟩

/-- The call returns, with Φ. -/
def Back (env : Env) (p : Program) (A : NistP.Small.Abi) (g : Call) (ov : Bool) (P : List W → Prop) (Φ : State → State → Prop) : Prop :=
  ∃ c, g.opens A p.data.length c ∧ ∀ β x s, Lay ov env p c β → c.Pre env p β x s → P x → Gets env s fun t _ => t.rip = x.getD g.nArg 0 ∧ Φ s t
theorem Back.valid {Φ : State → State → Prop} (o : g.opens A p.data.length c = true) (r : g.returns A p.data.length c = true) (v : Isa.Valid env p c f P) (k : ∀ β x y s t, c.Pre env p β x s → c.Post env p β x y s t → Φ s t) : Back env p A g false P Φ :=
  let ⟨_, v⟩ := v; ⟨c, o, fun β x s L a b u => let ⟨n, t, e, q, _⟩ := v β x s u L a b; ⟨n, t, _, e, post_rip r q, k _ _ _ _ _ a q⟩⟩
theorem Back.lap {Φ : State → State → Prop} (o : g.opens A p.data.length c = true) (r : g.returns A p.data.length c = true) (v : ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f)
    (k : ∀ β x y s t, c.Pre env p β x s → c.Post env p β x y s t → Φ s t) : Back env p A g true (fun _ => True) Φ :=
  let ⟨_, v⟩ := v; ⟨c, o, fun β x s L a _ u => let ⟨n, t, e, q, _⟩ := v β x s u L.1 L.2 a; ⟨n, t, _, e, post_rip r q, k _ _ _ _ _ a q⟩⟩
theorem Back.validR (o : g.opens A p.data.length c = true) (r : g.returns A p.data.length c = true) (v : ValidR env p c P R) : Back env p A g false P fun _ _ => True :=
  ⟨c, o, fun β x s L a b u => let ⟨n, t, es, _, e, q, _⟩ := v β x s u L a b; ⟨n, t, es, e, post_rip r q, trivial⟩⟩
theorem carried (L : Loaded env p) (t : ∀ ov P, (∀ env, Loaded env p → Back env p A g ov P fun _ _ => True) → Link env E p A g ov P) : Carried E env.sym p A g := fun _ =>
  ⟨fun _ h => let ⟨c, f, v, o, r, k⟩ := h _ L; ⟨c, f, (t _ _ fun _ l => let ⟨_, _, v, o, r, _⟩ := h _ l; .valid o r v fun _ _ _ _ _ _ _ => trivial).valid o r v, o, r, k⟩,
    fun h => let ⟨c, f, v, o, r, k⟩ := h _ L; ⟨c, f, (t _ _ fun _ l => let ⟨_, _, v, o, r, _⟩ := h _ l; .lap o r v fun _ _ _ _ _ _ _ => trivial).lap o r v, o, r, k⟩⟩
theorem performs_back {Φ : State → State → Prop} (v : Performs env p A g i f) (k : ∀ (c : Contract) β x y s t, c.Pre env p β x s → c.Post env p β x y s t → Φ s t) : Back env p A g (g.secret && i < 100) (fun _ => True) Φ := by
  obtain ⟨c, v, o, r, -⟩ := v
  by_cases z : g.secret = true ∧ i < 100
  · rw [show (g.secret && decide (i < 100)) = true by simpa using z]; exact .lap o r (v.resolve_right (·.2 z)) (k c)
  · rw [show (g.secret && decide (i < 100)) = false by simpa using z]; exact .valid o r (v.elim over_valid (·.1)) (k c)
theorem layout_move (t : ∀ j, env.sym (.data j) = env'.sym (.data j)) (r : c.regions = c'.regions) (a : c.aligns = c'.aligns) (h : Layout env p c β) : Layout env' p c' β := by
  have : c.all p = c'.all p := by simp only [Contract.all, r]
  exact ⟨fun j d e => t j ▸ h.1 j d e, this ▸ h.2, a ▸ h.3, this ▸ h.4⟩
theorem Back.get {Φ : State → State → Prop} (h : Back env' p A g ov P Φ) (t : ∀ j, env.sym (.data j) = env'.sym (.data j)) (o : g.opens A p.data.length c = true) (L : Lay ov env p c β) (a : c.Pre env p β x s) (b : P x) :
    Gets env' { s with rip := env'.sym (.code g.entry) } fun t _ => t.rip = x.getD g.nArg 0 ∧ Φ { s with rip := env'.sym (.code g.entry) } t := by
  obtain ⟨c', o', h⟩ := h
  obtain ⟨-, e2, e3, e4⟩ := opened o; obtain ⟨e1', e2', e3', e4'⟩ := opened o'
  refine h β x _ ?_ ⟨by rw [e1'], a.2, fun e m => ?_⟩ b
  · cases ov
    · exact layout_move t (e2.trans e2'.symm) (e3.trans e3'.symm) L
    · have m {l} (L : Layout env p { c with regions := apartFrom l c.regions } β) : Layout env' p { c' with regions := apartFrom l c'.regions } β :=
        layout_move (c := { c with regions := apartFrom l c.regions }) t (congrArg (apartFrom l) (e2.trans e2'.symm)) (e3.trans e3'.symm) L
      exact ⟨m L.1, m L.2⟩
  · have k := a.3 e (e4 ▸ e4' ▸ m); have q := pre_plain e (e4' ▸ m)
    rw [show c'.all p = c.all p by simp only [Contract.all, e2, e2']]
    obtain ⟨_ | _, v⟩ := e <;> cases v <;> first | exact k | cases q

/-- The code lies low, and a lies outside it. -/
structure Placed (p : Program) (sym : Sym → W) (Away : W → Prop) : Prop where
  inj : Inj p sym
  low : ∀ i < p.code.length, (sym (.code i)).toNat < 2 ^ 61
  len : p.code.length < 2 ^ 32
  away : ∀ a, Away a → a.toNat < 2 ^ 61 ∧ ∀ i < p.code.length, a ≠ sym (.code i)
/-- From staying to carrying -/
theorem link {Away : W → Prop} {E : Cpu} (L : Inj p sym) (l : q.code.length ≤ p.code.length) (S : Sub q p G) (h : Takes p sym (fun i => G i ∧ H i) fun s may Q => (∀ t, Q t → Away t.rip) → E s may Q)
    (k : ∀ β x s c, g.opens A q.data.length c → Lay ov (bare sym) q c β → c.Pre (bare sym) q β x s → P x → Away (x.getD g.nArg 0) → Stays q sym H s) :
    Link (envOf q sym) (fun s may Q => (∀ t, Q t → Away t.rip) → E s may Q) q A g ov P := fun β x s c o a b d _ _ r G w =>
  let ⟨_, t, _, _, z, _⟩ := G fun _ _ => 0; h.stays L l S (k β x s c o a b d (r t z ▸ w t z)) G w
theorem stays_reached {k : ℕ} (Z : Placed p sym Away) (C : closed k.testBit p = true) (e : k.testBit g.entry = true) (h : ∀ env, Loaded env p → Back env p A g ov P Φ)
    (o : g.opens A p.data.length c = true) (L : Lay ov (bare sym) p c β) (a : c.Pre (bare sym) p β x s) (b : P x) (w : Away (x.getD g.nArg 0)) : Stays p sym (k.testBit · = true) s := stays fun u => by
  have get far (hf : far = 2 ^ 62 ∨ far = 2 ^ 63) : Gets (envOf p (moved k far sym)) s fun t _ => t.rip = x.getD g.nArg 0 := fun u => by
    have := (h _ (envOf_loaded (moved_inj (k := k) Z.inj Z.low Z.len hf))).get (env := bare sym) (fun _ => rfl) o L a b u
    rw [show (envOf p (moved k far sym)).sym (.code g.entry) = s.rip from (if_pos e).trans ((opened o).1 ▸ a.1.symm)] at this
    exact this.imp fun _ h => h.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨n, t, es, r, z⟩ := get _ (.inl rfl) u; obtain ⟨_, t', _, r', z'⟩ := get _ (.inr rfl) u
  have := keeps_moved Z.inj Z.low Z.len C r r' (z' ▸ (Z.away _ w).1) (z' ▸ (Z.away _ w).2)
  exact ⟨n, t, es, this.1, z ▸ (Z.away _ w).2, this.2⟩

def callOk (p : Program) (A : NistP.Small.Abi) (dat : List ℕ) (top : ℕ) (l : List (Loc × ℕ)) (g : Call) : Bool :=
  let c : Contract := ⟨0, g.regions A p.data.length, g.aligns A p.data.length, g.pre A p.data.length, [], .any, []⟩
  small p c dat top && bounded g.atControl l c
theorem call_met {Ready : State → May → Prop} (R : Admits Ready top code l) (h : callOk p A dat top l g = true) (S : ∀ j, sym (.data j) = .ofNat 64 (dat.getD j 0)) : CallMet Ready Away sym p A g :=
  fun _ o r => met R h S (opened o).2 (exits r)

end Compose
