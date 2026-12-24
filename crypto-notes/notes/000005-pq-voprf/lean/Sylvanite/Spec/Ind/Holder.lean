import Sylvanite.Spec.Ind.Core
/-!
The bare client: the calls of the library with the list of references (SPEC 9.2) and a count of errors (10.4, here one
for each client and server). This is a model of an application; it selects and fetches no key, does not retry and has
no clock. References and tags are the adversary's inputs. Its protected
store is not rolled back or erased, it evicts no key, and it keeps outputs until the user takes them.
-/
namespace Sylvanite.Ind.Holder
open Final Final.Model Final.Scheme

/-- Jobs are named by numbers. `fault` is a failed write of the store, or of the generator; where
it is `some true`, the write took effect. -/
inductive In
  | validate (pk ref : Bytes) (fault : Bool)
  /-- The short form comes from storage that the adversary writes. -/
  | load (short ref : Bytes)
  /-- The reference comes with the application (9.2); the game loads it only if a client validated it. -/
  | pin (ref : Bytes)
  | blind (c : ℕ) (ref tag : Bytes) (fault : Option Bool)
  | finalize (c : ℕ) (resp : Bytes) (fault : Bool)
  | drop (c : ℕ) (fault : Bool)
  | restart
  /-- A new period of the limit begins. -/
  | renew
  /-- The user takes the outputs. The adversary sees them if `shows`. -/
  | collect (c : ℕ)

/-- A step shows the leakage of the library's calls, and a refusal or strings. A user gives the
inputs of a job. -/
abbrev face (Leak : Type) : Face := ⟨In, List Leak × Option (List Bytes), ℕ × List Bytes, Unit, Unit⟩

/-- `j` is the number of the request among those of all clients; `α` is what is kept of outputs. -/
inductive Phase (α : Type)
  | fresh | sent (j : ℕ) (ref tag : Bytes) | got (ref tag : Bytes) (out : α) | over

def Phase.forget {α} : Phase α → Phase Unit
  | .fresh => .fresh | .sent j r t => .sent j r t | .got r t _ => .got r t () | .over => .over
def Phase.lost {α} : Phase α → Phase α | .sent .. => .over | p => p
def Phase.isSent {α} : Phase α → Bool | .sent .. => true | _ => false

/-- The jobs; those that count against the limit; the references that the client has validated or
came with; and the keys in memory, with `κ`. A restart loses these keys and the open sessions. -/
structure Held (α κ : Type) where
  phase : ℕ → Phase α := fun _ => .fresh
  counted : Finset ℕ := ∅
  pinned : Bytes → Bool := fun _ => false
  keys : Bytes → Option κ := fun _ => none

namespace Held
variable {α κ : Type} (s : Held α κ)
def job (c : ℕ) (p : Phase α) (counts : Bool) : Held α κ :=
  { s with phase := Function.update s.phase c p
           counted := if counts then insert c s.counted else s.counted.erase c }
def key (r : Bytes) (pin : Bool) (k : Option κ) : Held α κ :=
  { s with pinned := Function.update s.pinned r pin, keys := Function.update s.keys r k }
def restart : Held α κ := { s with phase := fun c => (s.phase c).lost, keys := fun _ => none }
def renew : Held α κ := { s with counted := s.counted.filter fun c => (s.phase c).isSent }
/-- The other jobs leave room below the limit. -/
def room (lim c : ℕ) : Bool := (s.counted.erase c).card < lim
def forget : Held α κ → Held Unit Unit := fun s =>
  ⟨fun c => (s.phase c).forget, s.counted, s.pinned, fun r => (s.keys r).map fun _ => ()⟩
end Held

/-- The inputs of a job are set before it starts. -/
def tell {α κ} (u : ℕ × List Bytes) (s : (ℕ → List Bytes) × Held α κ) : (ℕ → List Bytes) × Held α κ :=
  match s.2.phase u.1 with
  | .fresh => (Function.update s.1 u.1 u.2, s.2)
  | _ => s

variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} (lim : ℕ) (shows : Bool)

/-- A job counts from before its request until it succeeds or is dropped and that is stored. A new period frees
the jobs that count, except those that still wait for a response. The shared numbers count the library's calls
`load` and `start`. Outputs are shown only if `shows`. -/
def step : In → (ℕ → List Bytes) × Held (List Bytes) ℕ → ℕ × ℕ → Env M Leak
    ((List Leak × Option (List Bytes)) × ((ℕ → List Bytes) × Held (List Bytes) ℕ) × ℕ × ℕ)
  | .validate pk r fault, (x, s), (k, j) => (fun o => ((o.1, o.2.map ([·])),
      (x, if o.2 = some r then s.key r (s.pinned r || !fault) (some k) else s), k + 1, j)) <$>
      call (RG := Cli.Ans Leak) (.load (.full pk (some r)))
  | .load sh r, (x, s), (k, j) => if !s.pinned r then pure (([], none), (x, s), k, j) else
      (fun o => ((o.1, o.2.map ([·])), (x, if o.2 = some r then s.key r true (some k) else s), k + 1, j)) <$>
      call (RG := Cli.Ans Leak) (.load (.short sh r))
  | .pin r, (x, s), h => pure (([], some []), (x, s.key r true (s.keys r)), h)
  | .blind c r t fault, (x, s), (k, j) => match s.phase c, s.keys r with
    | .fresh, some i => if !s.room lim c then pure (([], none), (x, s), k, j) else
      match fault with
      | some took => pure (([], none), (x, s.job c .over took), k, j)
      | none => (fun o => ((o.1, o.2.map ([·])),
          (x, s.job c (if o.2.isSome then .sent j r t else .over) true), k, j + 1)) <$>
          call (RG := Cli.Ans Leak) (.start i t (x c))
    | _, _ => pure (([], none), (x, s), k, j)
  | .finalize c resp fault, (x, s), h => match s.phase c with
    | .sent j r t => (fun o => ((o.1, o.2.map fun _ => []),
        (x, o.2.elim (s.job c .over true) fun y => s.job c (.got r t y) fault), h)) <$>
        call (RG := Cli.Ans Leak) (.finish j resp)
    | _ => pure (([], none), (x, s), h)
  | .drop c fault, (x, s), h => pure <| match s.phase c with
    | .sent .. => (([], some []), (x, s.job c .over fault), h)
    | _ => (([], none), (x, s), h)
  | .restart, (x, s), h => pure (([], some []), (x, s.restart), h)
  | .renew, (x, s), h => pure (([], some []), (x, s.renew), h)
  | .collect c, (x, s), h => pure <| match s.phase c with
    | .got _ _ y => (([], some (if shows then y else [])), (x, s.job c .over (c ∈ s.counted)), h)
    | _ => (([], none), (x, s), h)

def machine : Machine M (Cli (List Bytes)) (Cli.Ans Leak) (face Leak) where
  St := (ℕ → List Bytes) × Held (List Bytes) ℕ
  Sh := ℕ × ℕ
  blank := (fun _ => [], {})
  init := (0, 0)
  step := step lim shows
  tell := tell
  ask _ h := pure ((), h)

/-! ### Leakage -/

inductive Mode
  /-- Loading the key `ref`; job `c` under `ref`; all but the outputs; the outputs of job `c`. -/
  | key (ref : Bytes) | job (c : ℕ) (ref : Bytes) | wire | own (c : ℕ)

def Mode.admits : Mode → In → Prop
  | .key r, .validate _ r' _ | .key r, .load _ r' | .key r, .pin r' => r = r'
  | .job c r, .blind c' r' .. => c = c' ∧ r = r'
  | .job c _, .finalize c' .. | .job c _, .drop c' _ | .own c, .collect c' => c = c'
  | .wire, .collect _ => False
  | .wire, _ => True
  | _, _ => False

/-- What a job shows: the lengths of its inputs, whether the key is in memory and the limit leaves
room, how far the job is, and whether it counts. -/
structure Job where
  lens : List ℕ
  ready : Bool
  phase : Phase Unit
  counts : Bool

abbrev Mode.L : Mode → Type
  | .key _ => Bool × Bool
  | .job .. => Job
  | .wire => (ℕ → List ℕ) × Held Unit Unit
  | .own _ => List Bytes × Phase Unit

def Mode.apart : Mode → Mode → Prop
  | .key r, .key r' | .key r, .job _ r' | .job _ r, .key r' => r ≠ r'
  | .job c _, .own c' | .own c, .job c' _ | .own c, .own c' => c ≠ c'
  | .key _, .own _ | .own _, .key _ => True
  | _, _ => False

/-- The application's transport is outside the model: no action names the client. -/
def leakage (Leak : Type) : Leakage (face Leak) where
  Mode := Mode
  admits m i _ := m.admits i
  named _ := False
  anon _ := True
  total
    | .collect c => ⟨.own c, fun _ => rfl⟩
    | .validate .. | .load .. | .pin _ | .blind .. | .finalize .. | .drop .. | .restart | .renew => ⟨.wire, fun _ => trivial⟩
  L := Mode.L
  apart := Mode.apart

/-- The abstract state: the inputs, and the rest without outputs and keys. -/
abbrev A := (ℕ → List Bytes) × Held Unit Unit

def get : ∀ m : Mode, A → m.L
  | .key r, (_, s) => (s.pinned r, (s.keys r).isSome)
  | .job c r, (x, s) => ⟨(x c).map List.length, (s.keys r).isSome && s.room lim c, s.phase c, c ∈ s.counted⟩
  | .wire, (x, s) => (fun c => (x c).map List.length, s)
  | .own c, (x, s) => (if shows then x c else [], s.phase c)

def leak (m : Mode) (_ : ℕ × ℕ) (s : (ℕ → List Bytes) × Held (List Bytes) ℕ) : m.L :=
  get lim shows m (s.1, s.2.forget)

/-- The lengths of the inputs that the user gave last for job `c`. -/
def told (c : ℕ) : Given (face Leak) → List ℕ
  | [] => []
  | .inl u :: g => if u.1 = c then u.2.map List.length else told c g
  | .inr _ :: g => told c g

/-- The arguments of `split`. Before a job starts, clients with equal input lengths fall into two classes. The four
classes for `key` are all values of its leakage, so that bound restricts nothing. Nothing is claimed for `wire`, which
shows the counts and the keys, or for `own`. -/
def kin : Mode → Given (face Leak) → Given (face Leak) → Prop
  | .job c _, g, g' => told c g = told c g'
  | _, _, _ => True
def ready : ∀ m : Mode, m.L → Prop
  | .job .., l => l.phase = .fresh
  | _, _ => True
def classes : Mode → ℕ∞ | .job .. => 2 | .key _ => 4 | _ => ⊤

/-! ### The simulator -/

abbrev Mode.Upd : Mode → Type
  | .key _ => Bool × Bool
  | .job .. => Phase Unit × Bool
  | .wire => Held Unit Unit
  | .own _ => Phase Unit

def put : ∀ m : Mode, m.Upd → A → A
  | .key r, u, (x, s) => (x, s.key r u.1 (if u.2 then some () else none))
  | .job c _, u, (x, s) => (x, s.job c u.1 u.2)
  | .wire, u, (x, _) => (x, u)
  | .own c, u, (x, s) => (x, { s with phase := Function.update s.phase c u })

/-- The state with the part that the class writes blanked. -/
def rest : Mode → A → A
  | .key r, a => put (.key r) (false, false) a
  | .job c r, a => put (.job c r) (.over, false) a
  | .wire, a => put .wire {} a
  | .own c, a => put (.own c) .over a

variable {D : Type}
abbrev Res (Leak U : Type) := (List Leak × Option (List Bytes)) × U × ℕ

def simKey : In → Bool × Bool → ℕ → M.Adv (Core D) (Core.Ans Leak) (Res Leak (Bool × Bool))
  | .validate pk r fault, l, j => (fun o => ((o.1, o.2.map ([·])),
      if o.2 = some r then (l.1 || !fault, true) else l, j)) <$>
      call (RG := Core.Ans Leak) (.load (.full pk (some r)))
  | .load sh r, l, j => if !l.1 then pure (([], none), l, j) else
      (fun o => ((o.1, o.2.map ([·])), if o.2 = some r then (true, true) else l, j)) <$>
      call (RG := Core.Ans Leak) (.load (.short sh r))
  | .pin _, l, j => pure (([], some []), (true, l.2), j)
  | _, l, j => pure (([], none), l, j)

def simJob : In → Job → ℕ → M.Adv (Core D) (Core.Ans Leak) (Res Leak (Phase Unit × Bool))
  | .blind _ r t fault, ⟨lens, true, .fresh, _⟩, j => match fault with
    | some took => pure (([], none), (.over, took), j)
    | none => (fun o => ((o.1, o.2.map ([·])), (if o.2.isSome then .sent j r t else .over, true), j + 1)) <$>
        call (RG := Core.Ans Leak) (.start (some r) t lens)
  | .finalize _ resp fault, ⟨_, _, .sent i r t, _⟩, j => (fun o => ((o.1, o.2.map fun _ => []),
      if o.2.isSome then (.got r t (), fault) else (.over, true), j)) <$>
      call (RG := Core.Ans Leak) (.finish i resp)
  | .drop _ fault, ⟨_, _, .sent .., _⟩, j => pure (([], some []), (.over, fault), j)
  | _, l, j => pure (([], none), (l.phase, l.counts), j)

/-- A step of class `wire` is that of the narrowest class. `one` is no deviation. -/
def sim (one : D) : ∀ m : Mode, In → m.L → ℕ → M.Adv (Core D) (Core.Ans Leak) (Res Leak m.Upd)
  | .key _, i, l, j => simKey i l j
  | .job .., i, l, j => simJob i l j
  | .own _, _, (x, .got r t _), j => (fun y => (([], some y), Phase.over, j)) <$>
      if shows then x.mapM fun x => call (RG := Core.Ans Leak) (.value r t one x) else pure []
  | .own _, _, (_, p), j => pure (([], none), p, j)
  | .wire, i, (lens, s), j =>
    let job c r : M.Adv (Core D) (Core.Ans Leak) (Res Leak (Held Unit Unit)) :=
      (fun o : Res Leak (_ × _) => (o.1, s.job c o.2.1.1 o.2.1.2, o.2.2)) <$> simJob i ⟨lens c, (s.keys r).isSome && s.room lim c, s.phase c, c ∈ s.counted⟩ j
    match i with
    | .validate _ r _ | .load _ r | .pin r => (fun o : Res Leak (Bool × Bool) =>
        (o.1, (put (.key r) o.2.1 (fun _ => [], s)).2, o.2.2)) <$>
        simKey i (s.pinned r, (s.keys r).isSome) j
    | .blind c r .. => job c r
    | .finalize c .. | .drop c _ => job c []
    | .restart => pure (([], some []), s.restart, j)
    | .renew => pure (([], some []), s.renew, j)
    | .collect _ => pure (([], none), s, j)

/-! ### Counts -/

/-- Weights that count the steps of clients from number `N` on, and the renewals. -/
def beyond (N : ℕ) : Obs (leakage Leak) → ℕ | .step n .. => if n < N then 0 else 1 | _ => 0
def renewals : Obs (leakage Leak) → ℕ | .step _ _ .renew => 1 | _ => 0

end Sylvanite.Ind.Holder
