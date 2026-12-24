import TCB.Serves
import NistP.Edge.Memory
/-! # An evaluator for `Ev` that tells a stuck execution from a lack of fuel -/
namespace PQ.Controls
open NistP.Edge

inductive Out where
  | more | stuck
  | ends (e : End) (v : Array Val) (m : Mem) (l : List Event)

def Out.bind (o : Out) (k : End → Array Val → Mem → List Event → Out) : Out :=
  match o with
  | .ends e v m l => k e v m l
  | o => o

/-- Continues with `k` unless the task ended with a jump. -/
def Out.next (o : Out) (k : List Val → Array Val → Mem → List Event → Out) : Out :=
  o.bind fun e v m l => match e with
    | .ok x => k x v m l
    | .error j => .ends (.error j) v m l

def Out.after (o : Out) (l : List Event) : Out := o.bind fun e v m l' => .ends e v m (l' ++ l)

def Out.of {α : Type} (o : Option α) (k : α → Out) : Out := o.elim .stuck k

deriving instance DecidableEq for Except

variable (P : Program) (X : Outside) (Λ : Leak)

def big : Nat → Task → Array Val → Mem → Out
  | 0, _, _, _ => .more
  | _ + 1, .list [], v, m => .ends (.ok []) v m []
  | n + 1, .list (a :: r), v, m => (big n (.code a) v m).next fun
    | [x], v, m, l => (big n (.list r) v m).bind fun e v m l' => .ends (e.map (x :: ·)) v m (l' ++ l)
    | _, _, _, _ => .stuck
  | n + 1, .call f args, v, m =>
    match P.funcs.lookup f with
    | none => .of (X f args m) fun r => .ends (.ok [r.1]) v r.2 (Λ f args m ++ [.call f args])
    | some F => if args.length = F.params ∧ F.params ≤ F.vars then
        (big n (.code F.body) (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m).bind fun e _ m' l =>
          .of e.value fun r => .ends (.ok [r.outlive m.size]) v (m'.shrink m.size) (l ++ [.call f []])
      else .stuck
  | n + 1, .code (.seq a b), v, m => (big n (.code a) v m).next fun _ v m l => (big n (.code b) v m).after l
  | n + 1, .code (.ite c a b), v, m => (big n (.code c) v m).next fun
    | [x], v, m, l => .of x.truth fun t => (big n (.code (if t then a else b)) v m).after (.turn t :: l)
    | _, _, _, _ => .stuck
  | n + 1, .code (.scope x s al body), v, m => (big n (.code s) v m).next fun
    | [.int k], v, m, l => if x < v.size then
        (big n (.code body) (v.setIfInBounds x (.ptr ⟨m.size, 0, k, 0⟩)) (m.push ⟨.replicate k .unset, true, al, none, 0⟩)).bind fun e v' m' l' =>
          .ends (e.outlive m.size) (v'.map (·.outlive m.size)) (m'.shrink m.size) (l' ++ .word k :: l)
      else .stuck
    | _, _, _, _ => .stuck
  | n + 1, .code (.loop body next), v, m => (big n (.code body) v m).bind fun e v m l =>
    if e.isOk ∨ e = .error .cont then (big n (.code next) v m).bind fun e v m l' =>
      if e.isOk then (big n (.code (.loop body next)) v m).after (l' ++ l) else .of e.leaves fun e => .ends e v m (l' ++ l)
    else .of e.leaves fun e => .ends e v m l
  | n + 1, .code (.call f args), v, m => (big n (.code f) v m).next fun
    | [.fn g], v, m, l => (big n (.list (arguments args)) v m).bind fun
      | .ok xs, v, m, l' => if closed args = true ∧ .unset ∉ xs then (big n (.call g xs) v m).after (l' ++ l) else .stuck
      | e, v, m, l' => .ends e v m (l' ++ l)
    | _, _, _, _ => .stuck
  | n + 1, .code c, v, m => .of (operands c) fun a => (big n (.list a) v m).next fun xs v m l =>
      .of (action c xs ⟨v, m, []⟩) fun r => .ends (r.1.map ([·])) r.2.vars r.2.mem (r.2.seen ++ l)

variable {P X Λ}

theorem big_op {n c a v m} (h : operands c = some a) : big P X Λ (n + 1) (.code c) v m = (big P X Λ n (.list a) v m).next fun xs v m l =>
    .of (action c xs ⟨v, m, []⟩) fun r => .ends (r.1.map ([·])) r.2.vars r.2.mem (r.2.seen ++ l) := by
  cases c <;> cases h <;> rfl

theorem big_of {t v m e v' m' l} (h : Ev P X Λ t v m e v' m' l) : ∀ n, big P X Λ n t v m = .more ∨ big P X Λ n t v m = .ends e v' m' l := by
  induction h with
  | op ho _ ha i => exact fun | 0 => .inl rfl | n + 1 => by rw [big_op ho]; rcases i n with i | i <;> simp [i, ha, Out.next, Out.bind, Out.of]
  | opJump ho _ i => exact fun | 0 => .inl rfl | n + 1 => by rw [big_op ho]; rcases i n with i | i <;> simp [i, Out.next, Out.bind]
  | jump c _ i =>
    refine fun | 0 => .inl rfl | n + 1 => ?_
    rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases i n with i | i <;> simp [big, i, Out.next, Out.bind]
  | nil => exact fun | 0 => .inl rfl | _ + 1 => .inr rfl
  | outside a b => exact fun | 0 => .inl rfl | _ + 1 => by simp [big, a, b, Out.of]
  | consJump _ i | leave _ _ _ i | inside _ _ _ _ _ i =>
    refine fun | 0 => .inl rfl | n + 1 => ?_
    rcases i n with i | i <;> simp_all [big, Out.next, Out.bind, Out.of, Except.isOk, Except.toBool]
  | @leaveNext _ _ _ _ _ _ _ _ e _ _ _ _ _ _ _ k i j =>
    refine fun | 0 => .inl rfl | n + 1 => ?_
    have : e.isOk = false := by cases e <;> first | rfl | cases k
    rcases i n with i | i <;> rcases j n with j | j <;> simp [*, big, Out.bind, Out.of]
  | cons _ _ i j | seq _ _ i j | ite _ _ _ i j | scope _ _ _ i j | callJump _ _ i j =>
    refine fun | 0 => .inl rfl | n + 1 => ?_
    rcases i n with i | i <;> rcases j n with j | j <;> simp [*, big, Out.next, Out.bind, Out.after, Out.of]
  | again _ _ _ _ i j k | call _ _ _ _ _ i j k =>
    refine fun | 0 => .inl rfl | n + 1 => ?_
    rcases i n with i | i <;> rcases j n with j | j <;> rcases k n with k | k <;> simp [*, big, Out.next, Out.bind, Out.after, show ∀ x, Except.isOk (.ok x : End) = true from fun _ => rfl]

theorem bind_ends {o : Out} {k e v m l} (h : o.bind k = .ends e v m l) : ∃ e1 v1 m1 l1, o = .ends e1 v1 m1 l1 ∧ k e1 v1 m1 l1 = .ends e v m l := by
  cases o <;> first | cases h | exact ⟨_, _, _, _, rfl, h⟩

theorem next_ends {o : Out} {k e v m l} (h : o.next k = .ends e v m l) :
    (∃ j, e = .error j ∧ o = .ends e v m l) ∨ ∃ x v1 m1 l1, o = .ends (.ok x) v1 m1 l1 ∧ k x v1 m1 l1 = .ends e v m l := by
  obtain ⟨_ | _, _, _, _, a, b⟩ := bind_ends h
  · cases b; exact .inl ⟨_, rfl, a⟩
  · exact .inr ⟨_, _, _, _, a, b⟩

theorem after_ends {o : Out} {l0 e v m l} (h : o.after l0 = .ends e v m l) : ∃ l1, o = .ends e v m l1 ∧ l = l1 ++ l0 := by
  obtain ⟨_, _, _, _, a, b⟩ := bind_ends h
  cases b; exact ⟨_, a, rfl⟩

theorem of_ends {α} {o : Option α} {f : α → Out} {e v m l} (h : Out.of o f = .ends e v m l) : ∃ a, o = some a ∧ f a = .ends e v m l := by
  cases o <;> first | cases h | exact ⟨_, rfl, h⟩

theorem of_big : ∀ {n t v m e v' m' l}, big P X Λ n t v m = .ends e v' m' l → Ev P X Λ t v m e v' m' l
  | 0, _, _, _, _, _, _, _, h => by cases h
  | _ + 1, .list [], _, _, _, _, _, _, h => by cases h; exact .nil
  | n + 1, .list (a :: r), _, _, _, _, _, _, h => by
    rcases next_ends h with ⟨_, rfl, a⟩ | ⟨x, _, _, _, a, b⟩
    · exact .consJump (of_big a)
    · split at b
      · obtain ⟨_, _, _, _, c, d⟩ := bind_ends b; cases d; exact .cons (of_big a) (of_big c)
      · cases b
  | n + 1, .call f args, _, _, _, _, _, _, h => by
    rw [big] at h; split at h
    · obtain ⟨_, a, b⟩ := of_ends h; cases b; exact .outside ‹_› a
    · split at h
      · obtain ⟨_, _, _, _, a, b⟩ := bind_ends h
        obtain ⟨_, c, d⟩ := of_ends b; cases d
        exact .inside ‹_› (And.left ‹_›) (And.right ‹_›) (of_big a) c
      · cases h
  | n + 1, .code c, _, _, _, _, _, _, h => by
    cases ho : operands c with
    | some a =>
      rw [big_op ho] at h
      rcases next_ends h with ⟨_, rfl, a⟩ | ⟨x, _, _, _, a, b⟩
      · exact .opJump ho (of_big a)
      · obtain ⟨_, c, d⟩ := of_ends b; cases d; exact .op ho (of_big a) c
    | none =>
      cases c <;> try (cases ho; done)
      case seq =>
        rcases next_ends h with ⟨_, rfl, a⟩ | ⟨x, _, _, _, a, b⟩
        · exact .jump (.inl ⟨_, rfl⟩) (of_big a)
        · obtain ⟨_, c, rfl⟩ := after_ends b; exact .seq (of_big a) (of_big c)
      case ite =>
        rcases next_ends h with ⟨_, rfl, a⟩ | ⟨x, _, _, _, a, b⟩
        · exact .jump (.inr (.inl ⟨_, _, rfl⟩)) (of_big a)
        · split at b
          · obtain ⟨_, t, b⟩ := of_ends b
            obtain ⟨_, c, rfl⟩ := after_ends b; exact .ite (of_big a) t (of_big c)
          · cases b
      case scope =>
        rcases next_ends h with ⟨_, rfl, a⟩ | ⟨x, _, _, _, a, b⟩
        · exact .jump (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) (of_big a)
        · split at b
          · split at b
            · obtain ⟨_, _, _, _, c, d⟩ := bind_ends b; cases d; exact .scope (of_big a) ‹_› (of_big c)
            · cases b
          · cases b
      case loop =>
        obtain ⟨e1, _, _, _, a, b⟩ := bind_ends h
        split at b
        · obtain ⟨e2, _, _, _, c, d⟩ := bind_ends b
          rcases e2 with j | x
          · obtain ⟨_, k, d⟩ := of_ends d; cases d; exact .leaveNext (of_big a) ‹_› (of_big c) k
          · obtain ⟨_, g, rfl⟩ := after_ends d; exact .again (of_big a) ‹_› (of_big c) (of_big g)
        · rename_i no
          obtain ⟨_, k, d⟩ := of_ends b; cases d
          rcases e1 with j | _
          · exact .leave (of_big a) (fun q => no (.inr (q ▸ rfl))) k
          · cases k
      case call =>
        rcases next_ends h with ⟨_, rfl, a⟩ | ⟨x, _, _, _, a, b⟩
        · exact .jump (.inr (.inr (.inr ⟨_, rfl⟩))) (of_big a)
        · split at b
          · obtain ⟨e2, _, _, _, c, d⟩ := bind_ends b
            rcases e2 with j | xs
            · cases d; exact .callJump (of_big a) (of_big c)
            · dsimp only at d; split at d
              · obtain ⟨_, g, rfl⟩ := after_ends d
                exact .call (of_big a) (And.left ‹_›) (of_big c) (And.right ‹_›) (of_big g)
              · cases d
          · cases b
      all_goals cases h

/-! ## Decidable forms of the conditions on a call -/

def plain : Cell → Bool
  | .part .. => false
  | _ => true

theorem plain_iff {c} : plain c = true ↔ plainCell c := by cases c <;> simp [plain, plainCell]

/-- The arguments and inputs of a call. -/
structure Case where
  mem : Mem
  args : List Val
  ins : List Bytes

def Valid (P : Program) (μ : Meaning) (c : Case) : Prop :=
  P.Loaded c.mem ∧ μ.sig.Fits c.mem c.args ∧ μ.sig.Plain c.mem c.args ∧ μ.sig.inCells c.mem c.args = c.ins.map cells ∧ μ.pre c.ins

def valid (P : Program) (g : Sig) (c : Case) : Bool :=
  P.data.zipIdx.all (fun d => c.mem[d.2]? = some ⟨(d.1.2.flatMap Init.cells).toArray, false, d.1.1, none, 0⟩) &&
  c.args.length = g.params.length &&
  ((g.params.zip c.args).mapM fun x : Param × Val => x.1.areas c.mem x.2).any (fun l =>
    l.flatten.all (fun a => c.mem.ok a.at' a.size a.align && (!a.written || c.mem.room a.at' a.size a.align)) &&
    l.flatten.Pairwise fun a b => (a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true) &&
  (g.params.zip c.args).all (fun
    | (.buffer n .., .ptr p) => (List.range n).all fun k => plain (c.mem.cell p.blk (p.off + k))
    | _ => true) &&
  g.inCells c.mem c.args = c.ins.map cells

theorem valid_ok {μ : Meaning} {c} (h : valid P μ.sig c = true) (pre : μ.pre c.ins) : Valid P μ c := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, l, e, f, k⟩, g⟩, i⟩ := h
  refine ⟨fun j d e => a (d, j) (List.mem_zipIdx_iff_getElem?.2 e), ⟨b, l, e, fun x hx => ⟨(f x hx).1, fun w => ?_⟩, k⟩,
    fun _ _ _ _ _ _ _ m k hk => plain_iff.1 (List.all_eq_true.1 (g _ m) k (List.mem_range.2 hk)), i, pre⟩
  simpa [w, widen] using (f x hx).2

/-- What `Steady` asks of the value and the memory after a call. -/
def Done (μ : Meaning) (c : Case) (v : Val) (m' : Mem) : Prop :=
  ((∃ outs, μ.post c.ins outs ∧ μ.sig.outCells m' c.args v = outs.map cells ∧
    if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨ v = .int 0 ∧ μ.fails c.ins ∧ μ.sig.Spared c.args c.mem m') ∧
  m'.size = c.mem.size ∧ (∀ b, form m' b = form c.mem b) ∧
  ∀ b o, m'.cell b o = c.mem.cell b o ∨ μ.sig.Writes c.args b o ∧ plainCell (m'.cell b o)

def contents (l : List Cell) : Bytes := l.filterMap fun | .byte b => some b.toBitVec | _ => none

theorem contents_cells (b : Bytes) : contents (cells b) = b := by simp [contents, cells, List.filterMap_map, Function.comp_def]

def done (μ : Meaning) [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case) (v : Val) (m' : Mem) : Bool :=
  let z := μ.sig.params.zip c.args
  let outs := (μ.sig.outCells m' c.args v).map contents
  (μ.post c.ins outs && μ.sig.outCells m' c.args v = outs.map cells || v = .int 0 && μ.fails c.ins && z.all fun
    | (.buffer n _ _ (_ :: _) [] false, .ptr p) => (List.range n).all fun k =>
      m'.cell p.blk (p.off + k) = c.mem.cell p.blk (p.off + k) || m'.cell p.blk (p.off + k) = .byte 0
    | _ => true) &&
  (List.range m'.size).all fun b => (List.range (m'.extent b)).all fun o => m'.cell b o = c.mem.cell b o || plain (m'.cell b o) && z.any fun
    | (.buffer _ _ _ l j _, .ptr p) => b = p.blk && (l ++ j).any fun s => p.off + s.1 ≤ o && o < p.off + s.2
    | _ => false

theorem done_of {μ : Meaning} [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] {c v m'} (h : Done μ c v m') :
    done μ c v m' = true := by
  obtain ⟨r, -, -, w⟩ := h
  simp only [done, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  refine ⟨r.imp (fun ⟨outs, p, e, _⟩ => ?_) fun ⟨a, b, s⟩ => ⟨⟨a, b⟩, fun x hx => ?_⟩, fun b _ o _ => (w b o).imp_right fun ⟨w, p⟩ => ⟨plain_iff.2 p, ?_⟩⟩
  · simpa [e, Function.comp_def, contents_cells] using p
  · split
    · simpa using fun k => s _ _ _ _ _ hx (List.cons_ne_nil _ _) k
    · rfl
  · obtain ⟨n, a, i, l, j, pub, q, s, m, ms, e, lo, hi⟩ := w
    exact ⟨_, m, by simpa [e, -List.mem_append, -List.any_append] using ⟨s.1, s.2, ms, lo, hi⟩⟩

/-! ## Refutation and proof -/

variable (P X Λ) in
def call (f : String) (c : Case) (n := 60) : Out := big P X Λ n (.call f c.args) #[] c.mem

variable {f : String} {μ : Meaning}

/-- The call is stuck, or ends in a state that the contract does not allow. -/
def misses (μ : Meaning) [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case) : Out → Bool
  | .more => false
  | .ends (.ok [v]) _ m' _ => !done μ c v m'
  | _ => true

theorem missed [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case) (pre : μ.pre c.ins)
    (h : (valid P μ.sig c && misses μ c (call P X Λ f c)) = true) : ¬Steady P X Λ f μ := fun ⟨_, t⟩ => by
  rw [Bool.and_eq_true] at h
  obtain ⟨a, b, d, e, g⟩ := valid_ok h.1 pre
  obtain ⟨v, m', _, r, -, d⟩ := t _ _ _ a b d e g
  rcases big_of r 60 with r | r <;> simp [call, r, misses, done_of (c := c) d] at h

def differ : Out → Out → Bool
  | .ends _ _ _ l, .ends _ _ _ l' => l != l'
  | _, _ => false

/-- Two calls that agree on all that may be seen. -/
def alike (P : Program) (μ : Meaning) (c c' : Case) : Bool :=
  valid P μ.sig c && valid P μ.sig c' && c.mem.size = c'.mem.size && c.args = c'.args && μ.seen c.ins = μ.seen c'.ins

theorem not_steady (c c' : Case) (pre : μ.pre c.ins) (pre' : μ.pre c'.ins) (h : alike P μ c c' = true)
    (d : differ (call P X Λ f c) (call P X Λ f c') = true) : ¬Steady P X Λ f μ := fun ⟨_, t⟩ => by
  simp only [alike, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, a'⟩, e1⟩, e2⟩, e3⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := valid_ok a pre
  obtain ⟨b1, b2, b3, b4, b5⟩ := valid_ok a' pre'
  obtain ⟨_, _, _, r, rfl, -⟩ := t _ _ _ a1 a2 a3 a4 a5
  obtain ⟨_, _, _, r', rfl, -⟩ := t _ _ _ b1 b2 b3 b4 b5
  rcases big_of r 60 with r | r <;> rcases big_of r' 60 with r' | r' <;> simp [call, r, r', differ] at d
  simp [e1, e2, e3] at d

theorem steady (T : List Val → List Bytes → List Event)
    (h : ∀ c, Valid P μ c → ∃ v m', call P X Λ f c = .ends (.ok [v]) #[] m' (T c.args (μ.seen c.ins)) ∧ Done μ c v m') :
    Steady P X Λ f μ :=
  ⟨fun _ => T, fun m args ins a b d e g => let ⟨v, m', r, k⟩ := h ⟨m, args, ins⟩ ⟨a, b, d, e, g⟩; ⟨v, m', _, of_big r, rfl, k⟩⟩

end PQ.Controls
