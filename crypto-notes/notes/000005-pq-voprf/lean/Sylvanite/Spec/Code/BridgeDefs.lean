import Sylvanite.Gen.Bridge.Ops
/-! What code/bridge does: numbers, the table of objects, and the operations. -/
open Aeneas Aeneas.Std sylvanite_bridge

namespace Sylvanite.Impl.Bridge

abbrev Str := Slice U8
abbrev Buf := alloc.vec.Vec U8

/-- The `k` low bytes of `n`, least significant first. -/
def le (k n : ℕ) : List U8 := (List.range k).map fun i => ⟨BitVec.ofNat 8 (n / 256 ^ i)⟩

structure Codec : Prop where
  number : ∀ b, codec.number b ⦃ r => ∀ x : U64, r = some x ↔ b.val = le 8 x.val ⦄
  bytes : ∀ x, codec.bytes x ⦃ b => b.val = le 8 x.val ⦄

abbrev Args := Slice Buf

/-- The arguments are the strings `l`. -/
def Are (a : Args) (l : List (List U8)) : Prop := a.val.map (·.val) = l

variable {T : Type}

/-- The object with number `h`. -/
def look (t : handles.Table T) (h : U64) : Option T :=
  if t.numbers.val[h.val % 2 ^ 16]? = some h then (t.items.val[h.val % 2 ^ 16]?).join else none

/-- `h` is below every number that the table can still hand out. -/
def Old (t : handles.Table T) (h : U64) : Prop := h.val < t.serial.val * 2 ^ 16

structure WF (t : handles.Table T) : Prop where
  len : t.numbers.length = t.items.length
  slots : t.items.length ≤ 2 ^ 16
  old : ∀ h ∈ t.numbers.val, Old t h

/-- `t'` is `t` with `x` under the new number `h`. -/
structure Added (t : handles.Table T) (h : U64) (x : T) (t' : handles.Table T) : Prop where
  wf : WF t'
  new : ¬ Old t h ∧ Old t' h ∧ h.val < 2 ^ 52
  grows : ∀ g, Old t g → Old t' g
  look : ∀ g, look t' g = if g = h then some x else look t g

/-- `t'` is `t` without number `h`. -/
structure Took (t : handles.Table T) (h : U64) (t' : handles.Table T) : Prop where
  wf : WF t'
  serial : t'.serial = t.serial
  look : ∀ g, look t' g = if g = h then none else look t g

/-- 2^16 objects are stored, or 2^36 have been. -/
def Full (t : handles.Table T) : Prop :=
  (t.items.length = 2 ^ 16 ∧ ∀ x ∈ t.items.val, x.isSome) ∨ 2 ^ 36 ≤ t.serial.val

/-- One change of the table. -/
def Step (t t' : handles.Table T) : Prop := t' = t ∨ (∃ h x, Added t h x t') ∨ ∃ h, Took t h t'

structure Handles (T : Type) : Prop where
  new : handles.Table.new T ⦃ t => WF t ∧ ∀ h, look t h = none ⦄
  add : ∀ (t : handles.Table T) x, WF t → t.add x ⦃ r t' => match r with
    | some h => Added t h x t'
    | none => t' = t ∧ Full t ⦄
  get : ∀ (t : handles.Table T) h, WF t → t.get h ⦃ r => r = look t h ⦄
  take : ∀ (t : handles.Table T) h, WF t → t.take h ⦃ r t' => r = look t h ∧ Took t h t' ⦄
  /-- A number that was handed out and whose object is gone never names an object again. -/
  dead : ∀ (t t' : handles.Table T) h, Relation.ReflTransGen Step t t' → Old t h → look t h = none →
    look t' h = none
  /-- A number keeps its object until that is removed. -/
  stable : ∀ (t t' : handles.Table T) h x y, Relation.ReflTransGen Step t t' → WF t →
    look t h = some x → look t' h = some y → x = y

abbrev Reply := core.result.Result (alloc.vec.Vec Buf) ops.Fail

/-- The reply is the list `l`. -/
def Emits (l : List (List U8)) (o : Reply) : Prop := ∃ out, o = .Ok out ∧ out.val.map (·.val) = l

/-- `x` is stored under a new number `h` and the reply is `f h`, or the table is full. -/
def Stored (t : handles.Table T) (x : T) (f : U64 → List (List U8)) (o : Reply) (t' : handles.Table T) : Prop :=
  (∃ h, Added t h x t' ∧ Emits (f h) o) ∨ (t' = t ∧ o = .Err .Full ∧ Full t)

/-- The scheme's error, or `f` of its result. -/
def After {α : Type} (r : core.result.Result α sylvanite_core.error.ApiError) (o : Reply)
    (same : Prop) (f : α → Prop) : Prop :=
  match r with
  | .Ok a => f a
  | .Err e => o = .Err (.Oprf e) ∧ same

variable {S K St Sk E X R : Type} (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R)

/-- One draw of `n` bytes, which go to `f`. -/
def drawn {α : Type} (rng : R) (n : Usize) (f : Str → Result (core.result.Result α sylvanite_core.error.ApiError)) :
    Result (core.result.Result α sylvanite_core.error.ApiError × R) :=
  Std.bind (J.draw rng n) fun
    | (some c, rng') => Std.bind (f c.deref) fun r => .ok (r, rng')
    | (none, rng') => .ok (.Err .Rng, rng')

/-- The calls with fresh coins (scheme.rs) draw once, as many bytes as the scheme asks for. -/
structure Fresh : Prop where
  blind : ∀ k xs info rng, sylvanite_core.scheme.blind_with I J k xs info rng =
    Std.bind (I.blind_coins k) fun n => drawn J rng n (I.blind k xs info)
  generate : ∀ c rng, sylvanite_core.scheme.generate_with I J c rng =
    Std.bind (I.generate_coins c) fun n => drawn J rng n (I.generate c)

/-- The string names scheme `c`. -/
def Names (label : Str) (c : U8) : Prop := sylvanite_core.scheme.code_of label = .ok (some c)

def Unknown (label : Str) : Prop := sylvanite_core.scheme.code_of label = .ok none

abbrev Tab (K St Sk E X : Type) := handles.Table (ops.Object K St Sk E X)

/-- The client's operations, for any set of schemes and any source of random bytes. Each one makes the
stated calls on its arguments, or refuses without calling the scheme. -/
structure ClientOps (X : Type) : Prop where
  free : ∀ (t : Tab K St Sk E X) (input : Args) (h : U64), WF t → Are input [le 8 h.val] →
    ops.free t input ⦃ o t' => Took t h t' ∧
      if (look t h).isSome then Emits [] o else o = .Err .Malformed ⦄
  freeBad : ∀ (t : Tab K St Sk E X) (input : Args), (∀ h : U64, ¬ Are input [le 8 h.val]) →
    ops.free t input = .ok (.Err .Malformed, t)
  shape : ∀ (input : Args) (label : Str) c s, Are input [label.val] → Names label c →
    sylvanite_core.scheme.shape c = .ok (some s) → ops.shape input ⦃ o => Emits
      [le 8 s.outputs.val, le 8 (if s.tagged then 1 else 0), le 8 s.max_public_key.val, le 8 s.response.val] o ⦄
  validate : ∀ (t : Tab K St Sk E X) (input : Args) (label pk ref : Str) c r, WF t →
    Are input [label.val, pk.val, ref.val] → Names label c → I.validate c pk ref = .ok r →
    ops.validate I t input ⦃ o t' => After r o (t' = t) fun k => Stored t (.Key k) (fun h => [le 8 h.val]) o t' ⦄
  blind : ∀ (t : Tab K St Sk E X) rng (input : Args) (info : Str) (k : U64) (xs : alloc.vec.Vec Buf) key rng' r, WF t →
    Are input (le 8 k.val :: info.val :: xs.val.map (·.val)) → look t k = some (.Key key) →
    sylvanite_core.scheme.blind_with I J key xs info rng = .ok (r, rng') →
    ops.blind I J t rng input ⦃ o t' rng'' => rng'' = rng' ∧
      After r o (t' = t) fun p => Stored t (.State k p.2) (fun h => [p.1.val, le 8 h.val]) o t' ⦄
  blindBad : ∀ (t : Tab K St Sk E X) rng (input : Args), WF t →
    (∀ (k : U64) info xs key, Are input (le 8 k.val :: info :: xs) → look t k ≠ some (.Key key)) →
    ops.blind I J t rng input = .ok (.Err .Malformed, t, rng)
  finalize : ∀ (t : Tab K St Sk E X) (input : Args) (resp : Str) (h k : U64) st key r st', WF t →
    Are input [le 8 h.val, resp.val] → look t h = some (.State k st) → look t k = some (.Key key) →
    I.finalize key st resp = .ok (r, st') →
    ops.finalize I t input ⦃ o t' => Took t h t' ∧ After r o True fun ys => Emits (ys.val.map (·.val)) o ⦄
  /-- The object is removed even if it is not a state or its key is gone. -/
  finalizeGone : ∀ (t : Tab K St Sk E X) (input : Args) (h : U64) resp, WF t →
    Are input [le 8 h.val, resp] →
    (∀ k st key, look t h = some (.State k st) → look t k ≠ some (.Key key)) →
    ops.finalize I t input ⦃ o t' => Took t h t' ∧ o = .Err .Malformed ⦄
  finalizeBad : ∀ (t : Tab K St Sk E X) (input : Args),
    (∀ (h : U64) resp, ¬ Are input [le 8 h.val, resp]) →
    ops.finalize I t input = .ok (.Err .Malformed, t)
  malformed : ∀ (t : Tab K St Sk E X) (input : Args),
    ((∀ a, ¬ Are input [a]) → ops.shape input = .ok (.Err .Malformed)) ∧
    ((∀ a b c, ¬ Are input [a, b, c]) → ops.validate I t input = .ok (.Err .Malformed, t))
  unknown : ∀ (t : Tab K St Sk E X) (input : Args) (label : Str), Unknown label →
    (Are input [label.val] → ops.shape input = .ok (.Err .Unsupported)) ∧
    ∀ a b, Are input [label.val, a, b] → ops.validate I t input = .ok (.Err .Unsupported, t)

/-- The server's operations (demo and tests). -/
structure ServerOps (X : Type) : Prop where
  generate : ∀ rng (input : Args) (label : Str) c rng' r, Are input [label.val] → Names label c →
    sylvanite_core.scheme.generate_with I J c rng = .ok (r, rng') →
    (∀ p, r = .Ok p → ∃ sk, I.secret_bytes p.1 = .ok sk) →
    ops.generate I J rng input ⦃ o rng'' => rng'' = rng' ∧
      After r o True fun p => ∃ sk, I.secret_bytes p.1 = .ok sk ∧ Emits [sk.val, p.2.val] o ⦄
  server : ∀ (t : Tab K St Sk E X) (input : Args) (label sk : Str) c r, WF t → Are input [label.val, sk.val] →
    Names label c → I.load c sk = .ok r →
    (∀ k, r = .Ok k → ∃ a b, I.secret_ref k = .ok a ∧ I.evaluation_key k = .ok b) →
    ops.server I t input ⦃ o t' => After r o (t' = t) fun k => ∃ a b, I.secret_ref k = .ok a ∧
      I.evaluation_key k = .ok b ∧ Stored t (.Secret k) (fun h => [le 8 h.val, a.val, b.val]) o t' ⦄
  blindEvaluate : ∀ (t : Tab K St Sk E X) (input : Args) (info req : Str) (k : U64) key r, WF t →
    Are input [le 8 k.val, info.val, req.val] → look t k = some (.Secret key) →
    I.blind_evaluate key req info = .ok r →
    ops.blind_evaluate I t input ⦃ o => After r o True fun y => Emits [y.val] o ⦄
  evaluator : ∀ (t : Tab K St Sk E X) (input : Args) (label ek : Str) c r, WF t → Are input [label.val, ek.val] →
    Names label c → I.evaluator c ek = .ok r →
    ops.evaluator I t input ⦃ o t' => After r o (t' = t) fun k => Stored t (.Eval k) (fun h => [le 8 h.val]) o t' ⦄
  evaluate : ∀ (t : Tab K St Sk E X) (input : Args) (info x : Str) (k : U64) key r, WF t →
    Are input [le 8 k.val, info.val, x.val] → look t k = some (.Eval key) →
    I.evaluate key x info = .ok r → ops.evaluate I t input ⦃ o => After r o True fun y => Emits [y.val] o ⦄
  malformed : ∀ (t : Tab K St Sk E X) rng (input : Args), WF t →
    ((∀ a, ¬ Are input [a]) → ops.generate I J rng input = .ok (.Err .Malformed, rng)) ∧
    ((∀ a b, ¬ Are input [a, b]) → ops.server I t input = .ok (.Err .Malformed, t) ∧
      ops.evaluator I t input = .ok (.Err .Malformed, t)) ∧
    ((∀ (k : U64) a b key, Are input [le 8 k.val, a, b] → look t k ≠ some (.Secret key)) →
      ops.blind_evaluate I t input = .ok (.Err .Malformed)) ∧
    ((∀ (k : U64) a b key, Are input [le 8 k.val, a, b] → look t k ≠ some (.Eval key)) →
      ops.evaluate I t input = .ok (.Err .Malformed))
  unknown : ∀ (t : Tab K St Sk E X) rng (input : Args) (label : Str), Unknown label →
    (Are input [label.val] → ops.generate I J rng input = .ok (.Err .Unsupported, rng)) ∧
    ∀ a, Are input [label.val, a] → ops.server I t input = .ok (.Err .Unsupported, t) ∧
      ops.evaluator I t input = .ok (.Err .Unsupported, t)

/-- A call that returns, on any arguments, and can change the table or the generator. The token layer only
adds `Other` objects and draws bytes. -/
inductive Call : Tab K St Sk E X × R → Tab K St Sk E X × R → Prop
  | free t t' r input o : ops.free t input = .ok (o, t') → Call (t, r) (t', r)
  | validate t t' r input o : ops.validate I t input = .ok (o, t') → Call (t, r) (t', r)
  | blind t t' r r' input o : ops.blind I J t r input = .ok (o, t', r') → Call (t, r) (t', r')
  | finalize t t' r input o : ops.finalize I t input = .ok (o, t') → Call (t, r) (t', r)
  | generate t r r' input o : ops.generate I J r input = .ok (o, r') → Call (t, r) (t, r')
  | server t t' r input o : ops.server I t input = .ok (o, t') → Call (t, r) (t', r)
  | evaluator t t' r input o : ops.evaluator I t input = .ok (o, t') → Call (t, r) (t', r)
  | other t t' r x o : t.add (.Other x) = .ok (o, t') → Call (t, r) (t', r)
  | draw t r r' n o : J.draw r n = .ok (o, r') → Call (t, r) (t, r')

abbrev Calls := Relation.ReflTransGen (Call (X := X) I J)

/-- The tables that the module can reach. -/
def Reached (t : Tab K St Sk E X) : Prop :=
  ∃ t₀ r₀ r, handles.Table.new _ = .ok t₀ ∧ Calls I J (t₀, r₀) (t, r)

/-- `st` comes from a blind under `key` on the bytes of a draw that takes the generator from `r` to `r'`. -/
def Blinded (key : K) (st : St) (r r' : R) : Prop := ∃ xs info n c req, I.blind_coins key = .ok n ∧
  J.draw r n = .ok (some c, r') ∧ I.blind key xs info c.deref = .ok (.Ok (req, st))

/-- Where a stored object comes from. A state comes from a blind under the key that its number names. -/
def Made (t : Tab K St Sk E X) : ops.Object K St Sk E X → Prop
  | .Key k => ∃ c pk ref, I.validate c pk ref = .ok (.Ok k)
  | .State k st => Old t k ∧ ∀ key, look t k = some (.Key key) → ∃ r r', Blinded I J key st r r'
  | .Secret k => ∃ c sk, I.load c sk = .ok (.Ok k)
  | .Eval k => ∃ c ek, I.evaluator c ek = .ok (.Ok k)
  | .Other _ => True

/-- Over all sequences of calls. -/
structure System (X : Type) : Prop where
  wf : ∀ t : Tab K St Sk E X, Reached I J t → WF t
  made : ∀ (t : Tab K St Sk E X) h x, Reached I J t → look t h = some x → Made I J t x
  /-- Calls change the table by `Step`s only, so `Handles.dead` and `Handles.stable` apply: a
  number keeps its object until that is removed, and names nothing afterwards. -/
  steps : ∀ (t t' : Tab K St Sk E X) r r', Reached I J t → Calls I J (t, r) (t', r') →
    Relation.ReflTransGen Step t t'
  /-- A call draws at most once. -/
  draws : ∀ (t t' : Tab K St Sk E X) r r', Reached I J t → Call I J (t, r) (t', r') →
    r' = r ∨ ∃ n o, J.draw r n = .ok (o, r')
  /-- A call makes at most one state, under a new number, from the bytes of its own draw. -/
  born : ∀ (t t' : Tab K St Sk E X) r r' h k st, Reached I J t → Call I J (t, r) (t', r') →
    look t' h = some (.State k st) → look t h = some (.State k st) ∨
      (Added t h (.State k st) t' ∧ ∃ key, look t k = some (.Key key) ∧ Blinded I J key st r r')
  /-- After a finalize on number `h`, whatever its result, `h` names nothing for ever. With `born`, the
  state of a blind meets one response at most. -/
  once : ∀ (t t' t'' : Tab K St Sk E X) r r' (input : Args) (h : U64) resp o x, Reached I J t → look t h = some x →
    Are input [le 8 h.val, resp] → ops.finalize I t input = .ok (o, t') →
    Calls I J (t', r) (t'', r') → look t'' h = none

def Ends {α : Type} (x : Result α) : Prop := ∃ a, x = .ok a

/-- A number of coins, at most 2032. -/
def Few (x : Result Usize) : Prop := ∃ n, x = .ok n ∧ n.val ≤ 2032

/-- The schemes' functions return on all strings, for values that they made themselves. -/
structure SchemeEnds : Prop where
  make : ∀ c a b, Ends (I.validate c a b) ∧ Ends (I.load c a) ∧ Ends (I.evaluator c a) ∧
    Few (I.generate_coins c) ∧ Ends (I.generate c a)
  key : ∀ c pk ref k, I.validate c pk ref = .ok (.Ok k) → Few (I.blind_coins k) ∧ ∀ xs info coins,
    Ends (I.blind k xs info coins) ∧ ∀ req st resp, I.blind k xs info coins = .ok (.Ok (req, st)) →
      Ends (I.finalize k st resp)
  generated : ∀ c coins k pk, I.generate c coins = .ok (.Ok (k, pk)) → Ends (I.secret_bytes k)
  secret : ∀ c sk k, I.load c sk = .ok (.Ok k) → Ends (I.secret_ref k) ∧ Ends (I.evaluation_key k) ∧
    ∀ req info, Ends (I.blind_evaluate k req info)
  eval : ∀ c ek k x info, I.evaluator c ek = .ok (.Ok k) → Ends (I.evaluate k x info)

/-- No operation panics, whatever its arguments and whatever came before, if the generator returns. -/
def ModuleEnds (X : Type) : Prop := (∀ r (n : Usize), n.val ≤ 2032 → Ends (J.draw r n)) →
  ∀ (t : Tab K St Sk E X) r input, Reached I J t →
    Ends (ops.free t input) ∧ Ends (ops.shape input) ∧ Ends (ops.validate I t input) ∧
    Ends (ops.blind I J t r input) ∧ Ends (ops.finalize I t input) ∧ Ends (ops.generate I J r input) ∧
    Ends (ops.server I t input) ∧ Ends (ops.blind_evaluate I t input) ∧ Ends (ops.evaluator I t input) ∧
    Ends (ops.evaluate I t input)

end Sylvanite.Impl.Bridge
