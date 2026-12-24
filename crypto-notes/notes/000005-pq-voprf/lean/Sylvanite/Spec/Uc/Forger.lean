import Sylvanite.Spec.Uc.Simulator
/-!
The forger built from an environment that makes the functionality refuse for want of a ticket.
It has no secret key. It keeps the functionality's books, answers last queries under honest keys
from a table of its own, recognises correct symbols with `check`, and runs the sessions under
honest keys on fresh random inputs.
-/
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F) (bytes : O → Bytes)

/-- Public functions: the answer to a request that repeats one with a known response, the
deviations of a response from the honest one, and how input lengths enter the leakage. -/
structure Tools (Q A F Leak : Type) where
  again : (pk tag req resp : Bytes) → Comp Q (fun _ => A) (Leak × Option Bytes)
  ratio : (resp honest : Bytes) → List F
  okLens : List ℕ → Bool
  relen : List ℕ → Leak → Leak
  relenFin : List ℕ → Leak → Leak

/-- Entries of the forger's table: a last query, or a deviation at a key, tag and input. -/
abbrev Name (Q F : Type) := Q ⊕ Triple × F

/-- What the bookkeeper asks for. -/
inductive Op (Q F : Type)
  | srv (q : Srv)
  | cli (q : Cli (List Bytes))
  /-- A session under honest key `i`, held as key `k`, and the deviations of its response. -/
  | start (i : ℕ) (pk : Bytes) (k : ℕ) (tag : Bytes) (lens : List ℕ)
  | finish (j : ℕ) (resp : Bytes)
  /-- Is `v` the correct symbol? -/
  | test (p : Triple) (ref : Bytes) (v : F)
  /-- The output for deviation `δ`, and the answer to a last query, both filed under `n`. -/
  | out (p : Triple) (δ : F) (n : Name Q F)
  | last (q : Q) (n : Name Q F)

abbrev Op.Ans (A O Leak : Type) : Op Q F → Type
  | .srv q => q.Ans Leak
  | .cli q => q.Ans Leak
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Option (List F)
  | .test .. => Bool
  | .out .. => O
  | .last .. => A

/-! ### The bookkeeper -/

structure Books (F : Type) where
  f : Fn := {}
  /-- The public key of each honest key and its number among the loaded keys. -/
  own : List (Option (Bytes × ℕ)) := []
  /-- The number of each key that the environment loaded, and the references it validated. -/
  held : List (Option ℕ) := []
  valid : List Bytes := []
  loads : ℕ := 0
  /-- The number of each session among those started. -/
  number : List (Option ℕ) := []
  starts : ℕ := 0
  /-- The environment's last queries under honest keys: those with a wrong symbol, and those with the correct one. -/
  asked : List (Triple × F) := []
  known : List (Triple × F) := []
  /-- The outputs filed under their deviation: none, and some. -/
  ones : List Triple := []
  devs : List (Triple × F) := []
  mauled : ℕ := 0
  /-- A ticket was missing under this key and tag. -/
  short : Option (ℕ × Bytes) := none
  /-- The forger gave up. -/
  dead : Bool := false

abbrev BProg (Q A O F Leak : Type) [DecidableEq Q] [Fintype A] [Nonempty A] :=
  (rom Q fun _ => A).Adv (Op Q F) (Op.Ans A O Leak)

noncomputable def op (q : Op Q F) : BProg Q A O F Leak (q.Ans A O Leak) := call (RG := Op.Ans A O Leak) q
noncomputable def pub {G RG α} (c : Comp Q (fun _ => A) α) : (rom Q fun _ => A).Adv G RG α := alone (hon c)

/-- The first `a` in the list for which `g a` is the correct symbol. -/
noncomputable def search (p : Triple) (ref : Bytes) (g : F → F) : List F → BProg Q A O F Leak (Option F)
  | [] => pure none
  | a :: l => do if ← op (.test p ref (g a)) then pure (some a) else search p ref g l

/-- The values listed for `p`. -/
def at' (l : List (Triple × F)) (p : Triple) : List F := (l.filter (·.1 = p)).map Prod.snd

noncomputable def bookHash (q : Q) (s : Books F) : BProg Q A O F Leak (A × Books F) := do
  let some (ref, t, x, v) := P.read q | (·, s) <$> pub (Comp.ask q)
  let some i := s.f.owner ref | (·, s) <$> pub (Comp.ask q)
  let p := (i, t, x)
  if ← op (.test p ref v) then
    let s : Books F := if (s.known.lookup p).isSome then s else
      match s.f.spend i t 1 with
      | some f => { s with f := f, known := (p, v) :: s.known }
      | none => { s with known := (p, v) :: s.known, short := some (i, t) }
    (·, s) <$> op (.last q (if p ∈ s.ones then .inr (p, 1) else .inl q))
  else
    let δ ← search p ref (v / ·) (at' s.devs p)
    (·, { s with asked := (p, v) :: s.asked }) <$> op (.last q (δ.elim (.inl q) fun δ => .inr (p, δ)))

/-- The output at `p` for deviation `δ`. At most `n` earlier queries are tested. -/
noncomputable def bookOut (n : ℕ) (p : Triple) (ref : Bytes) (δ : F) (s : Books F) :
    BProg Q A O F Leak (Bytes × Books F) := do
  let file (v : Option F) (s' : Books F) : BProg Q A O F Leak (Bytes × Books F) :=
    match v with
    | some v => (fun y => (bytes y, s)) <$> op (.out p δ (.inl (P.last (ref, p.2.1, p.2.2, v))))
    | none => (fun y => (bytes y, s')) <$> op (.out p δ (.inr (p, δ)))
  if δ = 1 then
    if p ∈ s.ones then file none s else file (s.known.lookup p) { s with ones := p :: s.ones }
  else if (p, δ) ∈ s.devs then file none s else
    file (← search p ref (· / δ) ((at' s.asked p).take n)) { s with devs := (p, δ) :: s.devs }

noncomputable def bookOuts (n i : ℕ) (ref t : Bytes) : List (Bytes × F) → Books F →
    BProg Q A O F Leak (List Bytes × Books F)
  | [], s => pure ([], s)
  | a :: l, s => do
    let (y, s) ← bookOut P bytes n (i, t, a.1) ref a.2 s
    Prod.map (y :: ·) id <$> bookOuts n i ref t l s

noncomputable def bookValue (i : ℕ) (ref t x : Bytes) (s : Books F) :
    BProg Q A O F Leak ((Leak × Option Bytes) × Books F) := do
  let (l, ok) ← pub (P.permit ref t x.length)
  if ok then (fun o => ((l, some o.1), o.2)) <$> bookOut P bytes 0 (i, t, x) ref 1 s
  else pure ((l, none), s)

/-- At most `n` hash queries are expected, and at most `m` altered responses under honest keys. -/
noncomputable def bookCall {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) : ∀ q : Call free, Books F →
    BProg Q A O F Leak (q.Ans (fun _ => A) Leak × Books F)
  | .hash q _, s => (·, s) <$> pub (Comp.ask q)
  | .key src, s => do
    let r ← op (.srv (.key src))
    let some k := r.2 | pure (r, { s with f.keys := s.f.keys ++ [none], own := s.own ++ [none] })
    let _ ← op (.cli (.load (.full k.1 (some k.2))))
    pure (r, { s with
      f.keys := s.f.keys ++ [some k.2], own := s.own ++ [some (k.1, s.loads)], loads := s.loads + 1
      dead := some k.2 ∈ s.f.keys ∨ some k.2 ∈ s.f.held })
  | .corrupt i, s => if s.f.keys[i]?.join = none then pure (none, s) else
      (·, { s with f.corrupt := i :: s.f.corrupt }) <$> op (.srv (.corrupt i))
  | .upkeep i, s => (·, s) <$> op (.srv (.upkeep i))
  | .eval i t req, s => (fun r => (r, r.2.elim s fun resp =>
      let f := s.f.grant S.reqId S.nOut i t req
      { s with f := { f with answers := ((i, t, req), resp) :: f.answers } })) <$>
      op (.srv (.eval i t req))
  | .value i t x, s => match s.f.keys[i]?.join with
    | none => pure (([], none), s)
    | some ref => Prod.map (Prod.map ([·]) id) id <$> bookValue P bytes i ref t x s
  | .check i t x y, s => match s.f.keys[i]?.join with
    | none => pure (([], false), s)
    | some ref => do
      let ((_, y'), s) ← bookValue P bytes i ref t x s
      let b := decide (y' = some y)
      (fun l => (([l], b), s)) <$> pub (P.verdict ref t x.length y.length b)
  | .cli (.load ld), s =>
    if (match ld with | .short _ r => decide (r ∉ s.valid) | _ => false) then
      pure (([], none), { s with f.held := s.f.held ++ [none], held := s.held ++ [none] })
    else (fun r => (r, { s with
      f.held := s.f.held ++ [r.2], held := s.held ++ [some s.loads], loads := s.loads + 1
      valid := r.2.toList ++ s.valid })) <$> op (.cli (.load ld))
  | .cli (.start k t xs), s =>
    match s.f.held[k]?.join, s.held[k]?.join with
    | some ref, some k => do
      let r ← match (s.f.owner ref).bind fun i => s.own[i]?.join.map (i, ·) with
        | some (i, pk, k) => op (.start i pk k t (xs.map List.length))
        | none => op (.cli (.start k t xs))
      pure (r, { s with
        f.sessions := s.f.sessions ++ [r.2.map (⟨ref, t, ·, xs, true⟩)]
        number := s.number ++ [some s.starts], starts := s.starts + 1
        dead := r.2.any fun req => !s.f.fresh S.reqId ref t req })
    | _, _ => pure (([], none), { s with f.sessions := s.f.sessions ++ [none], number := s.number ++ [none] })
  | .cli (.finish j resp), s =>
    match s.f.sessions[j]?.join, s.number[j]?.join with
    | some e, some j' => if lim ≤ s.f.rejected then pure (([], none), s) else
      let s : Books F := { s with f.sessions := s.f.sessions.set j (some { e with isOpen := false }) }
      match s.f.owner e.ref with
      | none => (fun r => (r, if r.2.isSome then s else { s with f.rejected := s.f.rejected + 1 })) <$>
          op (.cli (.finish j' resp))
      | some i => do
        let (l, d) ← op (.finish j' resp)
        let some d := d | pure ((l, none), { s with f.rejected := s.f.rejected + 1 })
        if ∀ δ ∈ d, δ = 1 then
          match if s.f.served S.reqId i e.tag (S.reqId e.req) then some s.f else s.f.spend i e.tag S.nOut with
          | none => pure ((l, none), { s with short := some (i, e.tag) })
          | some f => Prod.map (l, some ·) id <$>
              bookOuts P bytes 0 i e.ref e.tag ((e.inputs.zip d).take S.nOut) { s with f := f }
        else if m ≤ s.mauled then pure ((l, none), { s with dead := true }) else
          Prod.map (l, some ·) id <$> bookOuts P bytes n i e.ref e.tag ((e.inputs.zip d).take 1)
            { s with mauled := s.mauled + 1 }
    | _, _ => pure (([], none), s)

/-- An answer for the time after the end. -/
noncomputable def Call.idle {free : Q → Prop} : ∀ q : Call free, q.Ans (fun _ => A) Leak
  | .hash .. => Classical.arbitrary A
  | .key _ => ([], none)
  | .corrupt _ => none
  | .upkeep _ => ([], none)
  | .eval .. => ([], none)
  | .value .. => ([], none)
  | .check .. => ([], false)
  | .cli (.load _) => ([], none)
  | .cli (.start ..) => ([], none)
  | .cli (.finish ..) => ([], none)

def Books.over (s : Books F) : Bool := s.dead || s.short.isSome

/-- Nothing is asked once a ticket was missing or the forger gave up. -/
noncomputable def bookStep {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) :
    ∀ q : ((rom Q fun _ => A).E ⊕ Q) ⊕ Call free, Books F → BProg Q A O F Leak
      (SumR (SumR (rom Q fun _ => A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q × Books F)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => if s.over then pure (Classical.arbitrary A, s) else bookHash P q s
  | .inr q, s => if s.over then pure (q.idle, s) else bookCall P bytes lim n m q s

noncomputable def books {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) {α}
    (Z : Env (rom Q fun _ => A) free Leak α) : BProg Q A O F Leak (Books F) :=
  Prod.snd <$> Z.sim (bookStep P bytes lim n m) {}

/-! ### The operations, from servers and clients -/

/-- A session under an honest key: the fresh inputs on which it runs, the honest response once it
is known, and whether the environment found that response without the server. -/
structure Decoy where
  i : ℕ
  (pk tag req : Bytes)
  lens : List ℕ
  inputs : List Bytes
  honest : Option Bytes := none
  forged : Bool := false
  done : Bool := false

structure Desk (Q O F : Type) where
  /-- One entry for each session started. -/
  sessions : List (Option Decoy) := []
  table : Log (Name Q F) fun _ => O := []
  /-- The valid pairs from forged responses. -/
  won : List (Triple × Bytes) := []

abbrev DProg (Q A Leak : Type) [DecidableEq Q] [Fintype A] [Nonempty A] :=
  (rom Q fun _ => A).Adv (Srv ⊕ Cli (List Bytes)) (SumR (Srv.Ans Leak) (Cli.Ans Leak))

noncomputable def srv (q : Srv) : DProg Q A Leak (q.Ans Leak) :=
  call (RG := SumR (Srv.Ans Leak) (Cli.Ans Leak)) (.inl q)
noncomputable def cli (q : Cli (List Bytes)) : DProg Q A Leak (q.Ans Leak) :=
  call (RG := SumR (Srv.Ans Leak) (Cli.Ans Leak)) (.inr q)

/-- `n` uniform values. -/
noncomputable def draw (O : Type) [Fintype O] [Nonempty O] : ℕ → PMF (List O)
  | 0 => PMF.pure []
  | n + 1 => (PMF.uniformOfFintype O).bind fun y => (draw O n).map (y :: ·)

variable (S) in
/-- The session has this key, tag and prefix. -/
def Decoy.is (e : Decoy) (i : ℕ) (t req : Bytes) : Bool :=
  (e.i, e.tag, S.reqId e.req) = (i, t, S.reqId req)

noncomputable def lookup (n : Name Q F) (s : Desk Q O F) : DProg Q A Leak (O × Desk Q O F) :=
  (fun o => (o.1, { s with table := o.2 })) <$> Comp.coin (ro (unif _) n s.table)

variable (T : Tools Q A F Leak)

noncomputable def desk : ∀ q : Op Q F, Desk Q O F → DProg Q A Leak (q.Ans A O Leak × Desk Q O F)
  | .srv (.eval i t req), s =>
    match s.sessions.reduceOption.find? fun e => e.is S i t req && e.forged with
    | some e => (fun r => (([r.1], r.2), s)) <$> pub (T.again e.pk t req (e.honest.getD []))
    | none => (fun r => (r, r.2.elim s fun a => { s with sessions := s.sessions.map (·.map fun e =>
        if e.is S i t req then { e with honest := some a } else e) })) <$> srv (.eval i t req)
  | .srv q, s => (·, s) <$> srv q
  | .cli (.start k t xs), s => (·, { s with sessions := s.sessions ++ [none] }) <$> cli (.start k t xs)
  | .cli q, s => (·, s) <$> cli q
  | .start i pk k t lens, s =>
    if T.okLens lens then do
      let xs ← (fun l => (l.take S.nOut).map bytes) <$> Comp.coin (draw O S.nOut)
      (fun r => ((r.1.map (T.relen lens), r.2), { s with sessions := s.sessions ++
        [r.2.map fun req => { i, pk, tag := t, req, lens, inputs := xs }] })) <$> cli (.start k t xs)
    else (fun r => ((r.1, none), { s with sessions := s.sessions ++ [none] })) <$>
      cli (.start k t (Scheme.blanks lens))
  | .finish j resp, s => do
    let some e := s.sessions[j]?.join | pure (([], none), s)
    let (l, ys) ← cli (.finish j resp)
    let l := l.map (T.relenFin e.lens)
    let put (e : Decoy) : Desk Q O F := { s with sessions := s.sessions.set j (some { e with done := true }) }
    let some ys := ys.filter fun _ => !e.done | pure ((l, none), put e)
    if let some a := e.honest then pure ((l, some (T.ratio resp a)), put e) else
    let ok ← every ((e.inputs.zip ys).map fun xy => Prod.snd <$> srv (.check e.i e.tag xy.1 xy.2))
    if ok ∧ ys.length = e.inputs.length then
      pure ((l, some (e.inputs.map fun _ => 1)), { put { e with honest := resp, forged := true } with
        won := (e.inputs.zip ys).map (fun xy => ((e.i, e.tag, xy.1), xy.2)) ++ s.won })
    else (fun r => ((l, some (((r.2.map (T.ratio resp)).filter fun d => ∃ δ ∈ d, δ ≠ 1).getD [0])),
      put { e with honest := r.2 })) <$> srv (.eval e.i e.tag e.req)
  | .test p ref v, s => do
    let a ← pub (Comp.ask (P.last (ref, p.2.1, p.2.2, v)))
    (fun r => (r.2, s)) <$> srv (.check p.1 p.2.1 p.2.2 (bytes (P.split a).1))
  | .out _ _ n, s => lookup n s
  | .last q n, s => do
    let a ← pub (Comp.ask q)
    Prod.map (fun y => P.split.symm (y, (P.split a).2)) id <$> lookup n s

/-- The environment, run against servers and clients. -/
noncomputable def red {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) {α}
    (Z : Env (rom Q fun _ => A) free Leak α) : DProg Q A Leak (Books F × Desk Q O F) :=
  wrap (desk P bytes T) (books P bytes lim n m Z) {}

/-! ### The forger -/

variable (S) in
/-- The clients, with a copy of each session as it started. -/
noncomputable def keeping : ∀ q : Srv ⊕ Cli (List Bytes), S.Clients × List (Option S.St) →
    (rom Q fun _ => A).Adv Srv (Srv.Ans Leak)
      (SumR (Srv.Ans Leak) (Cli.Ans Leak) q × (S.Clients × List (Option S.St)))
  | .inl q, s => (·, s) <$> call (RG := Srv.Ans Leak) q
  | .inr q, s => (fun o => (o.1, o.2, s.2 ++ (o.2.sessions.drop s.2.length).map (·.map Prod.snd))) <$>
      pub (S.clients ⊤ q s.1)

/-- The pairs under key `i` and tag `t`: from the environment's queries, from forged responses, and
from the sessions that the server answered. -/
noncomputable def pairs (b : Books F) (d : Desk Q O F) (sts : List (Option S.St)) (i : ℕ) (t : Bytes) :
    Comp Q (fun _ => A) (List (Bytes × Bytes)) := do
  let ref := b.f.keys[i]?.join.getD []
  let asked ← (b.known.filter fun k => (k.1.1, k.1.2.1) = (i, t)).mapM fun k =>
    (fun a => (k.1.2.2, bytes (P.split a).1)) <$> Comp.ask (P.last (ref, t, k.1.2.2, k.2))
  let rest ← (d.sessions.zip sts).mapM fun
    | (some e, some st) => if (e.i, e.tag) ≠ (i, t) then pure [] else
        if e.forged then pure (e.inputs.map fun x => (x, (d.won.lookup (i, t, x)).getD [])) else
        e.honest.elim (pure []) fun a => (fun o => e.inputs.zip (o.1.2.getD [])) <$> S.finalize st a
    | _ => pure []
  pure (asked ++ rest.flatten)

noncomputable def forger {free : Q → Prop} (lim : ℕ∞) (n m : ℕ) {α}
    (Z : Env (rom Q fun _ => A) free Leak α) : (rom Q fun _ => A).Adv Srv (Srv.Ans Leak) Scheme.Forgery := do
  let (((b, d), _, sts), book) ← wrap S.noted (wrap (keeping S) (red P bytes T lim n m Z) ({}, [])) {}
  let some (i, t) := b.short | pure (0, [], [])
  (fun l => (i, t, l.take (book.cnt i t * S.nOut + 1))) <$> pub (pairs P bytes b d sts i t)

end Sylvanite.Final.Uc
