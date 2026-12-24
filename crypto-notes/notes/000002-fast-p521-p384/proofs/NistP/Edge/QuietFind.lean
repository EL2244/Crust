import NistP.Edge.Quiet
import Std.Data.HashMap
/-!
# The search for signatures (untrusted)

From the functions that are entered, types flow forwards through variables and calls; each function is analysed once for
each list of types of arguments, which is then made as general as the type of its value allows.
-/
namespace NistP.Edge.Q

structure Found where
  sig : Sig
  uses : List (String × List T)     -- the calls, by the general types

structure Search where
  exact : Std.HashMap String (Except String Found) := {}
  general : Std.HashMap String (Except String (List T × T)) := {}

structure Task where
  P : Program
  funcs : Std.HashMap String Func
  names : Std.HashMap Nat String
  far : List Nat
  fixed : List Nat
  tabs : List Nat
  /-- the type of the pointer to a local object, by function and size -/
  local? : String → Nat → Option T

structure Pass where
  E : Array T
  ret : T := .flat
  changed : Bool := false
  fault : Option String := none
  uses : List (String × List T) := []

abbrev SM := ReaderT Task (StateM Search)
abbrev PM := StateT Pass SM

def fault (s : String) : PM Unit := modify fun p => if p.fault.isSome then p else { p with fault := some s }
def want (c : Bool) (s : String) : PM Unit := unless c do fault s
def mix (a b : T) : T := if a.isPub && b.isPub then .flat else .sec
def tag (f : String) (ts : List T) : String := s!"{f} {repr ts}"

def pack (E : Array T) : Nat × List T := Id.run do
  let mut ats : Array T := #[]
  let mut n := 0
  for t in E.reverse do
    let mut c := 0
    match t with
    | .sec => c := 0 | .flat => c := 1 | .pub => c := 2 | .ptr .none => c := 3 | .ptr .all => c := 4
    | t =>
      unless ats.contains t do ats := ats.push t
      c := 5 + ats.idxOf t
    n := 16 * n + c
  return (n, ats.toList)

partial def nameOf (k : Nat) : String := if k == 0 then "" else String.singleton (Char.ofNat (k % 512 - 1)) ++ nameOf (k / 512)

mutual
partial def walk (f : String) : Code → PM T
  | .unset | .num _ | .stop | .brk | .cont => pure .flat
  | .fn g => pure (.fns [key g])
  | .glob g => do pure (.ptr (if (← readThe Task).tabs.contains g then .tab g 0 0 else .all))
  | .get x => do pure (← get).E[x]!
  | .set x e => do
    let t ← walk f e
    modify fun p => if t.le p.E[x]! then p else { p with E := p.E.set! x (p.E[x]!.join t), changed := true }
    pure t
  | .bin o _ a b => do
    let (s, t) := (← walk f a, ← walk f b)
    want (obs o s t) s!"{repr o} of a secret"
    pure (mix s t)
  | .cast _ _ a => do pure (mix (← walk f a) .flat)
  | .step size t p i => do
    let (a, b) := (← walk f p, ← walk f i)
    want (a.isPub && b.isPub) "an index from a secret"
    pure (stepT size t i a)
  | .narrow p n => do
    let (a, b) := (← walk f p, ← walk f n)
    want (a.isPub && b.isPub) "a length from a secret"
    pure (narrowT n a)
  | .span p => do want (← walk f p).isPub "a secret pointer"; pure .flat
  | .toInt _ | .toPtr _ => do fault "a pointer as a number"; pure .sec
  | .load n p => do let a ← walk f p; want a.isPub "a secret pointer"; pure (loadT (← readThe Task).P n a)
  | .store n p v => do
    let (a, b) := (← walk f p, ← walk f v)
    want (a.isPub && (b.isPub || hides (.num n) a)) s!"a secret stored through {repr a}"
    pure b
  | .probe _ p => do want (← walk f p).isPub "a secret pointer"; pure .flat
  | .copy _ d s n => do
    let (a, b, c) := (← walk f d, ← walk f s, ← walk f n)
    want (a.isPub && b.isPub && c.isPub && copies n a b) s!"a copy to {repr a}"
    pure a
  | .fill d v n => do
    let (a, b, c) := (← walk f d, ← walk f v, ← walk f n)
    want (a.isPub && c.isPub && b.isPub) "a fill"
    pure a
  | .apart p n q k => do
    for c in [p, n, q, k] do discard (walk f c)
    pure .flat
  | .alloca n => do want (← walk f n).isPub "a secret size"; pure (.ptr .none)
  | .scope x n _ b => do
    want (← walk f n).isPub "a secret size"
    let J ← readThe Task
    let t := (match n with | .num k => J.local? f k | _ => none).getD (.ptr .none)
    modify fun p => if t.le p.E[x]! then p else { p with E := p.E.set! x (p.E[x]!.join t), changed := true }
    walk f b
  | .seq a b => do discard (walk f a); walk f b
  | .ite c a b => do
    want (← walk f c).isPub "a branch on a secret"
    pure ((← walk f a).join (← walk f b))
  | .loop a b => do discard (walk f a); discard (walk f b); pure .flat
  | .ret e => do
    let t ← walk f e
    modify fun p => { p with ret := p.ret.join t }
    pure .flat
  | .call h args => do
    let th ← walk f h
    let ts ← walks f args
    let J ← readThe Task
    let ks ← match th with
      | .fns ks => pure ks
      | .flat => pure []
      | _ => fault "a call through a pointer"; pure []
    ks.foldrM (init := .flat) fun k rest => do
      if let some g := J.names[k]? then
        match ← general g ts with
        | .ok (ps, r) => modify fun p => { p with uses := (g, ps) :: p.uses }; pure (r.join rest)
        | .error e => fault s!"{g}: {e}"; pure .sec
      else
        want (J.far.contains k) s!"a call of {nameOf k}"
        want (ts.all fun t => t == .flat || t == .ptr .none) s!"the arguments of {nameOf k}: {repr ts}"
        pure (T.join (if J.fixed.contains k then .pub else .sec) rest)
  | _ => do fault "an argument out of place"; pure .sec

partial def walks (f : String) : Code → PM (List T)
  | .arg a r => do let t ← walk f a; pure (t :: (← walks f r))
  | _ => pure []

partial def exact (f : String) (ts : List T) : SM (Except String Found) := do
  if let some r := (← get).exact[tag f ts]? then return r
  modify fun s => { s with exact := s.exact.insert (tag f ts) (.error "recursion") }
  let F := (← read).funcs[f]!
  let mut E := ts.toArray ++ Array.replicate (F.vars - ts.length) T.flat
  let mut r := .error "no fixed point"
  if ts.length != F.params then r := .error "number of arguments"
  else
    for _ in [0:50] do
      let (_, p) ← (walk f F.body).run { E }
      E := p.E
      if !p.changed then
        let (vars, ats) := pack E
        r := match p.fault with
          | some e => .error e
          | none => .ok ⟨{ params := ts, ret := p.ret, vars, ats }, p.uses.eraseDups⟩
        break
  modify fun s => { s with exact := s.exact.insert (tag f ts) r }
  pure r

partial def general (f : String) (ts : List T) : SM (Except String (List T × T)) := do
  if let some r := (← get).general[tag f ts]? then return r
  let r ← match ← exact f ts with
    | .error e => pure (.error e)
    | .ok x => do
      let mut us := ts
      for i in [0:ts.length] do
        for t in [T.sec, .pub, .ptr .all] do
          if us[i]! != t && us[i]!.le t then
            if let .ok y ← exact f (us.set i t) then
              if y.sig.ret == x.sig.ret then us := us.set i t
      pure (.ok (us, x.sig.ret))
  modify fun s => { s with general := s.general.insert (tag f ts) r }
  pure r
end

/-- Constant objects that hold pointers or functions are followed. -/
def task (P : Program) (far fixed : List String) (local? : String → Nat → Option T) : Task :=
  ⟨P, .ofList P.funcs.reverse, .ofList (P.funcs.map fun f => (key f.1, f.1)), far.map key, fixed.map key,
    P.data.zipIdx.filterMap (fun d => if d.1.2.any (fun | .val _ (.int _) | .pad _ => false | _ => true) then some d.2 else none), local?⟩

def T.rank : T → Nat
  | .flat => 0 | .ptr _ | .fns _ => 1 | .pub => 2 | .sec => 3

/-- The most places of arguments that may be secret, for each function that passes at all. -/
def widest (P : Program) (far fixed : List String) (local? : String → Nat → Option T) (names : List String) : List (String × List Nat) :=
  let act : SM (List (String × List Nat)) := names.filterMapM fun f => do
    let some F := (← read).funcs[f]? | pure none
    let mut secret := []
    let .ok _ ← exact f (entry F.params []) | pure none
    for i in [0:F.params] do
      if let .ok _ ← exact f (entry F.params (secret ++ [i])) then secret := secret ++ [i]
    pure (some (f, secret))
  ((act.run (task P far fixed local?)).run {}).1

/-- A plan for those of the entries that pass, and the reasons for the others. -/
partial def find (P : Program) (far fixed : List String) (local? : String → Nat → Option T) (entries : List (String × List Nat))
    (but : List (String × Nat × Nat × Nat) := []) : Plan × List (String × String) :=
  let act : SM (Plan × List (String × String)) := do
    let J ← read
    let mut todo : List (String × List T) := []
    let mut refused := #[]
    for (f, secret) in entries do
      match J.funcs[f]? with
      | none => refused := refused.push (f, "no such function")
      | some F =>
        let ts := entry F.params secret
        match ← general f ((but.lookup f).elim ts fun (i, off, n) => ts.set i (.ptr (.range off n))) with
        | .ok (ps, _) => todo := (f, ps) :: todo
        | .error e => refused := refused.push (f, e)
    let mut sigs : Std.HashMap String (List Sig) := {}
    while !todo.isEmpty do
      let (f, ps) := todo.head!
      todo := todo.tail
      if (sigs.getD f []).any (·.params == ps) then continue
      if let .ok x ← exact f ps then
        sigs := sigs.insert f (x.sig :: sigs.getD f [])
        todo := x.uses ++ todo
    let order := P.funcs.filterMap fun (f, _) => sigs[f]?.map fun l => (key f, l.mergeSort fun a b => a.ret.rank ≤ b.ret.rank)
    pure (⟨order, far.map key, fixed.map key, (List.range 300).any fun n => (local? "" n).isSome, J.tabs⟩, refused.toList)
  ((act.run (task P far fixed local?)).run {}).1

/-- An object of 208 or 384 bytes is a state of SHAKE256, whose last word, the position, is public.  In the Rust example the copies of
the engine and the lists of slices are public. -/
def sponge (f : String) (n : Nat) : Option T :=
  if n == 208 then some (.ptr (.range 200 8)) else if n == 384 && (f.startsWith "schnorr" || f.startsWith "shake256") then some (.ptr (.range 376 8))
  else if f.startsWith "fastp_schnorr::" && (n == 1 || n == 24 || n == 48 && f.endsWith "::hash") then some (.ptr .all) else none

end NistP.Edge.Q
