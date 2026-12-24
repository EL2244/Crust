import Proof.Port.Flat
/-!
# The run of a function, in parts

The kernel evaluates a long run in parts. A `Point` is a point of the symbolic execution as data, and `resume` executes some steps from one; every
number of steps gives the same tree (`resume_tree`). The statements on the way are compared with a given list, and `Leads` joins the parts.
-/
namespace PQ.Port.Parts
open NistP.Edge PQ.Top
open Isa (Stmt Atom)
open Isa.Sym (Trie)

/-! ## Points of an execution -/

abbrev Funcs := List (String × Func)

/-- What remains to be done after the code at hand. -/
inductive Later where
  | seq (fs : Funcs) (b : Code)
  | body (fs : Funcs) (body next : Code) (n : Nat)
  | next (fs : Funcs) (body next : Code) (n : Nat)
  | scope (top : Nat)
  | leave (vars : List V) (top : Nat)
  | ret
  | set (x : Nat)
  | cast (f t : Ty)

inductive Point where
  | run (fs : Funcs) (c : Code) (s : S) (κ : List Later)
  | back (o : Top.Out) (s : S) (κ : List Later)

def again (go : Point → Tree) (fs : Funcs) (b x : Code) (n : Nat) (s : S) (κ : List Later) : Tree :=
  match n with
  | 0 => .stuck 0
  | n + 1 => go (.run fs b s (.body fs b x n :: κ))

def find : Funcs → String → Option (Func × Funcs)
  | [], _ => none
  | (g, F) :: r, f => if f = g then some (F, r) else find r f

/-- One step back into a frame. -/
def pop (E : Env) (go : Point → Tree) (κ : List Later) : Later → K
  | .seq fs b => on (fun o s => go (.back o s κ)) fun _ s => go (.run fs b s κ)
  | .body fs b x n => fun o s => match o with
    | .ok _ | .cont => go (.run fs x s (.next fs b x n :: κ))
    | .brk => go (.back (.ok .void) s κ)
    | o => go (.back o s κ)
  | .next fs b x n => fun o s => match o with
    | .ok _ => again go fs b x n s κ
    | .brk => go (.back (.ok .void) s κ)
    | o => go (.back o s κ)
  | .scope top => fun o t => go (.back (o.outlive E top) { t with vars := t.vars.map (·.outlive E top), top } κ)
  | .leave vars top => fun o u => match o with
    | .ok _ => go (.back (.ok .void) { u with vars, top } κ)
    | .ret v => go (.back (.ok (v.outlive E top)) { u with vars, top } κ)
    | _ => .stuck 29
  | .ret => on (fun o s => go (.back o s κ)) fun v s => go (.back (.ret v) s κ)
  | .set x => on (fun o s => go (.back o s κ)) fun v s => orStuck 17 (setVar s x v) fun s => go (.back (.ok v) s κ)
  | .cast f t => on (fun o s => go (.back o s κ)) fun a s => Top.cast f t a s fun v s => go (.back (.ok v) s κ)

/-- One step into code. Statements are taken apart, and what stands inside an operation is left to `exec`. -/
def into (E : Env) (go : Point → Tree) (fs : Funcs) (c : Code) (s : S) (κ : List Later) : Tree :=
  let k : K := fun o s => go (.back o s κ)
  match c with
  | .seq a b => go (.run fs a s (.seq fs b :: κ))
  | .loop b x => again go fs b x E.trips (tick s 4) κ
  | .ret e => go (.run fs e s (.ret :: κ))
  | .set x e => go (.run fs e s (.set x :: κ))
  | .cast f t e => go (.run fs e s (.cast f t :: κ))
  | .scope x m al b => exec E (calls E fs) m s <| on k fun m s => match m with
    | .k m => bif Nat.beq al 0 then .stuck 25 else orStuck 24 (setVar s x (.ptr ⟨.loc (s.top - E.nArg), 0, m, 0, false, none⟩)) fun s' =>
      go (.run fs b { s' with objs := s.objs.set s.top ⟨al, true, m, [.junk m]⟩, top := s.top + 1 } (.scope s.top :: κ))
    | _ => .stuck 25
  | .ite c a b => exec E (calls E fs) c s <| on k fun c s => match c with
    | .sym _ => truth c (tick s 1) (exec E (calls E fs) a · k) (exec E (calls E fs) b · k)
    | _ => truth c s (fun s => go (.run fs a s κ)) fun s => go (.run fs b s κ)
  | .call f a => exec E (calls E fs) f s <| on k fun f s => execs E (calls E fs) a s fun args s => match f with
    | .fn f => match E.pick f (consts args) with
      | some tag => bySig E tag args s fun v s => k (.ok v) s
      | none => orStuck 28 (find fs f) fun (F, r) => bif Nat.beq args.length F.params && Nat.ble F.params F.vars then
          go (.run r F.body { tick s 1 with vars := args ++ List.replicate (F.vars - F.params) .void } (.leave s.vars s.top :: κ)) else .stuck 30
    | _ => .stuck 31
  | c => exec E (calls E fs) c s k

def advance (E : Env) (halt go : Point → Tree) : Point → Tree
  | .run fs c s κ => into E go fs c s κ
  | .back o s (f :: κ) => pop E go κ f o s
  | p => halt p

def resume (E : Env) (halt : Point → Tree) : Nat → Point → Tree
  | 0 => halt
  | n + 1 => advance E halt (resume E halt n)

/-! ## What a point stands for -/

def afterNext (E : Env) (fs : Funcs) (b x : Code) (n : Nat) (k : K) : K := fun o s => match o with
  | .ok _ => turns (exec E (calls E fs) b) (exec E (calls E fs) x) n s k
  | .brk => k (.ok .void) s
  | o => k o s

def Later.then (E : Env) (k : K) : Later → K
  | .seq fs b => on k fun _ s => exec E (calls E fs) b s k
  | .body fs b x n => fun o s => match o with
    | .ok _ | .cont => exec E (calls E fs) x s (afterNext E fs b x n k)
    | .brk => k (.ok .void) s
    | o => k o s
  | .next fs b x n => afterNext E fs b x n k
  | .scope top => fun o t => k (o.outlive E top) { t with vars := t.vars.map (·.outlive E top), top }
  | .leave vars top => fun o u => match o with
    | .ok _ => k (.ok .void) { u with vars, top }
    | .ret v => k (.ok (v.outlive E top)) { u with vars, top }
    | _ => .stuck 29
  | .ret => on k fun v s => k (.ret v) s
  | .set x => on k fun v s => orStuck 17 (setVar s x v) (k (.ok v))
  | .cast f t => on k fun a s => Top.cast f t a s fun v s => k (.ok v) s

def rest (E : Env) (k : K) : List Later → K
  | [] => k
  | f :: κ => f.then E (rest E k κ)

def Point.tree (E : Env) (k : K) : Point → Tree
  | .run fs c s κ => exec E (calls E fs) c s (rest E k κ)
  | .back o s κ => rest E k κ o s

variable {E : Env} {k : K}

theorem again_tree (fs b x n s κ) :
    again (Point.tree E k) fs b x n s κ = turns (exec E (calls E fs) b) (exec E (calls E fs) x) n s (rest E k κ) := by
  cases n <;> rfl

theorem calls_find : ∀ (fs : Funcs) (f args s k), calls E fs f args s k =
    orStuck 28 (find fs f) fun (F, r) => enter E (calls E r) f F args s k
  | [], _, _, _, _ => rfl
  | (g, F) :: r, f, args, s, k => by
    rw [calls, find]; split
    · rfl
    · exact calls_find r ..

theorem pop_tree (κ f o s) : pop E (Point.tree E k) κ f o s = rest E k (f :: κ) o s := by
  cases f <;> cases o <;> first | rfl | exact again_tree ..

theorem into_tree (h : E.hint = fun _ _ _ => none) (fs c s κ) : into E (Point.tree E k) fs c s κ = exec E (calls E fs) c s (rest E k κ) := by
  cases c
  case loop => rw [into, again_tree, exec, loop, h]
  case ite => simp only [into, exec, joined, h]; rfl
  case call => simp only [into, exec, calls_find, enter, joined, h]; rfl
  all_goals rfl

theorem resume_tree (h : E.hint = fun _ _ _ => none) : ∀ n, resume E (Point.tree E k) n = Point.tree E k
  | 0 => rfl
  | n + 1 => by
    rw [resume, resume_tree h n]
    exact funext fun | .run .. => into_tree h .. | .back _ _ (_ :: _) => pop_tree .. | .back _ _ [] => rfl

/-! ## Statements compared with a list -/

abbrev Against (γ : Type) := List Stmt → Option γ

def Against.put {γ} (s : Stmt) (x : Against γ) : Against γ
  | [] => none
  | t :: r => bif decide (s = t) then x r else none

instance {γ} : Sink (Against γ) := ⟨Against.put, fun _ => none⟩

/-- The results of `x`, if its statements are the given ones. -/
def against (x : Out) : Against (List Atom) := fun l => x.bind fun y => bif decide (y.1 = l) then some y.2 else none

theorem against_fail : against Sink.fail = Sink.fail := rfl

theorem against_put (s x) : against (Sink.put s x) = Sink.put s (against x) := by
  funext l
  rcases x with _ | ⟨a, o⟩ <;> cases l <;> simp [against, Sink.put, Against.put]
  rename_i t r; by_cases s = t <;> simp [*]

theorem against_cond (c : Bool) (x y) : against (bif c then x else y) = bif c then against x else against y := by cases c <;> rfl

theorem against_emit (s S k) : against (emit s S k) = emit s S fun a S => against (k a S) := against_put ..

theorem against_atom (l w g S k) : against (atom l w g S k) = atom l w g S fun a S => against (k a S) := by
  unfold atom; split <;> simp only [against_cond, against_emit]

theorem against_arith (o w g a b S k) : against (arith o w g a b S k) = arith o w g a b S fun a S => against (k a S) := by
  simp only [arith, against_cond, against_atom, against_emit, against_fail]

theorem against_extend (a w S k) : against (extend a w S k) = extend a w S fun a S => against (k a S) := by
  simp only [extend, against_cond, against_atom, against_emit]

theorem against_binary (o t a b S k) : against (binary o t a b S k) = binary o t a b S fun a S => against (k a S) := by
  simp only [binary, against_cond, against_fail]
  congr 1
  repeat' split
  all_goals simp only [against_cond, against_arith, against_atom, against_extend, against_emit, against_fail]

theorem against_convert (s t a S k) : against (convert s t a S k) = convert s t a S fun a S => against (k a S) := by
  simp only [convert, against_cond, against_extend, against_fail]

theorem against_words : ∀ (n l S k), against (words l n S k) = words l n S fun a S => against (k a S)
  | 0, _, _, _ => rfl
  | n + 1, l, S, k => by
    simp only [words]; split
    · simp only [against_atom, against_words n]
    · rfl

theorem against_follow (stop) (T : Tree) : ∀ S, against (follow stop T S) = follow (fun T S => against (stop T S)) T S := by
  induction T with
  | bin o t a b r ih => intro S; simp only [follow, onBin]; split <;> simp only [against_binary, ih, against_fail]
  | cast s t a r ih => intro S; simp only [follow, onCast]; split <;> simp only [against_convert, ih, against_fail]
  | call g i r ih => intro S; simp only [follow, onCall]; split <;> simp only [against_cond, against_words, against_put, ih, against_fail]
  | _ => intro S; rfl

/-! ## Parts -/

/-- A point of the execution, the state of the translation, and the statements to come. -/
structure At where
  point : Point
  st : St
  todo : List Stmt

/-- `n` steps from `a`. With `stop` and `halt` as variables, the kernel comes to rest at the next point, in the form of `paused`. -/
def part {γ} (stop : Tree → St → Against γ) (halt : Point → Tree) (E : Env) (n : Nat) (a : At) : Option γ :=
  follow stop (resume E halt n a.point) a.st a.todo

def paused {γ} (stop : Tree → St → Against γ) (halt : Point → Tree) (a : At) : Option γ := follow stop (halt a.point) a.st a.todo

def ending (g : Sig) : K := fun o t => match o with
  | .ok _ => finish g .void t
  | .ret v => finish g v t
  | _ => .stuck 39

/-- From this point on, the run has the given statements and results. -/
def Leads (E : Env) (g : Sig) (z : List Nat) (outs : List Atom) (a : At) : Prop := against (flat z (a.point.tree E (ending g)) a.st) a.todo = some outs

theorem Leads.part {g z outs n a b} (h : E.hint = fun _ _ _ => none) (e : ∀ stop halt, part (γ := List Atom) stop halt E n a = paused stop halt b)
    (l : Leads E g z outs b) : Leads E g z outs a := by
  have := e (fun T S => against (close z T S)) (Point.tree E (ending g))
  rw [Parts.part, paused, resume_tree h, ← against_follow, ← against_follow] at this
  exact this.trans l

def last (g : Sig) (z : List Nat) : At → Option (List Atom)
  | ⟨.back o s [], S, l⟩ => against (flat z (ending g o s) S) l
  | _ => none

theorem Leads.last {g z outs a} (e : last g z a = some outs) : Leads E g z outs a := by
  unfold Parts.last at e; split at e
  · exact e
  · cases e

def first (g : Sig) (fs : Funcs) (F : Func) (body : List Stmt) : Option At :=
  (start g.tight.params 0 ⟨[], .nil, g.tight.params.length, 0, 1, []⟩).bind fun s =>
    bif Nat.beq F.params g.tight.params.length && Nat.ble F.params F.vars && g.tight.params.all filled then
      some ⟨.run fs F.body { s with vars := s.vars ++ List.replicate (F.vars - F.params) .void } [],
        ⟨kept g.dropped g.inSizes 0 0, .nil, g.inSizes.length, g.size, g.size⟩, body⟩
    else none

theorem Leads.run {c globs g fs F body outs a} (e : first g fs F body = some a)
    (l : Leads (plainEnv globs g.tight c) g.tight g.outSizes outs a) : runTight c globs g fs F = some (body, outs) := by
  obtain ⟨s, es, e⟩ := Option.bind_eq_some_iff.1 e
  rw [Bool.cond_eq_ite] at e; split at e <;> cases e
  rename_i ok
  obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.1 l
  rw [Bool.cond_eq_ite] at e; split at e <;> cases e
  rename_i eb
  rw [runTight, whole, es, orStuck, show (plainEnv globs g.tight c).nArg = g.tight.params.length from rfl, Nat.beq_refl, Bool.true_and, ok, ← show y.1 = body from of_decide_eq_true eb]
  exact ey

end PQ.Port.Parts
