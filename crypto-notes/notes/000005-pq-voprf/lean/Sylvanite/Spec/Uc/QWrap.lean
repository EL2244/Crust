import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Spec.Final.Simulator
/-!
From pseudorandomness to simulation when clients hold honest keys. Sessions run on fresh inputs
of their own. `wrapper` is the POPRF adversary built from an environment, and `lifted` the simulator
built from a POPRF simulator; both run the same input-free program `core`.
-/
namespace Sylvanite.Final.Uc.Wrap
open Model
variable {Q O Leak : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}

/-- The public functions that the programs use. -/
structure Kit (S : Scheme Q R Leak) (O : Type) where
  bytes : O → Bytes
  /-- The answer to a request whose prefix has a known response. -/
  again : (pk tag req resp : Bytes) → Comp Q R (Leak × Option Bytes)
  /-- The input lengths that a client accepts, and how they enter the leakage. -/
  okLens : List ℕ → Bool
  relen : List ℕ → Leak → Leak
  relenFin : List ℕ → Leak → Leak

/-- What the core asks of the servers. `hide` announces the point of a session's own input. -/
inductive Low
  | key (src : Option (ℕ × Bytes))
  | corrupt (i : ℕ)
  | upkeep (i : ℕ)
  | accept (i : ℕ) (tag req : Bytes)
  | respond (i : ℕ) (tag req : Bytes)
  | test (p : Triple) (out : Bytes)
  | hide (p : Triple)

abbrev Low.Ans (Leak : Type) : Low → Type
  | .key src => (SimQ.key src).Ans Leak
  | .corrupt i => (SimQ.corrupt i).Ans Leak
  | .upkeep i => (SimQ.upkeep i).Ans Leak
  | .accept .. => List Leak × Bool
  | .respond .. => Bytes
  | .test .. => Bool
  | .hide _ => Unit

/-- A session: key, tag, true lengths, request, own inputs, first and current state, and its
response: the server's answer or a response that Finalize accepted, whichever came first. -/
structure Own (St : Type) where
  i : ℕ
  tag : Bytes
  lens : List ℕ
  req : Bytes
  xs : List Bytes
  (st₀ st : St)
  reply : Option Bytes

structure Core (S : Scheme Q R Leak) where
  /-- Public key and reference of each honest key. -/
  keys : List (Option (Bytes × Bytes)) := []
  clients : S.Clients := {}
  sessions : List (ℕ × Own S.St) := []
  /-- The answer to the request just accepted, if it was replayed. -/
  replayed : Option Bytes := none
  /-- A test failed, or a client accepted other lengths or another response than it should. -/
  failed : Bool := false

variable {S} [Fintype O] [Nonempty O] (K : Kit S O)

def low (q : Low) : M.Adv Low (Low.Ans Leak) (q.Ans Leak) := call q

/-- Tests outputs at a session's own inputs. -/
def tests (e : Own S.St) (ys : List Bytes) : M.Adv Low (Low.Ans Leak) Bool :=
  (fun bs => ys.length = e.xs.length ∧ bs.all id) <$>
    ((e.xs.zip ys).take S.nOut).mapM fun xy => low (.test (e.i, e.tag, xy.1) xy.2)

def Core.find (s : Core S) (i : ℕ) (t req : Bytes) : Option (ℕ × Own S.St) :=
  s.sessions.find? fun e => (e.2.i, e.2.tag, S.reqId e.2.req) = (i, t, S.reqId req)

def Core.put (s : Core S) (j : ℕ) (e : Own S.St) : Core S :=
  { s with sessions := (j, e) :: s.sessions.filter (·.1 ≠ j) }

/-- `n` fresh inputs. -/
noncomputable def nonces : ℕ → PMF (List Bytes)
  | 0 => PMF.pure []
  | n + 1 => (PMF.uniformOfFintype O).bind fun y => (nonces n).map (K.bytes y :: ·)

/-- The input-free program. `permit` and `verdict` are answered elsewhere. -/
noncomputable def core : ∀ q : SimQ, Core S → M.Adv Low (Low.Ans Leak) (q.Ans Leak × Core S)
  | .key src, s => (fun r => (r, { s with keys := s.keys ++ [r.2] })) <$> low (.key src)
  | .corrupt i, s => (·, s) <$> low (.corrupt i)
  | .upkeep i, s => (·, s) <$> low (.upkeep i)
  | .accept i t req, s =>
    match (s.find i t req).bind (·.2.reply), s.keys[i]?.join with
    | some a, some k => (fun r => (([r.1], r.2.isSome), { s with replayed := r.2 })) <$>
        alone (hon (K.again k.1 t req a))
    | _, _ => (·, { s with replayed := none }) <$> low (.accept i t req)
  | .respond i t req, s =>
    match s.replayed with
    | some a => pure (a, s)
    | none => do
      let a ← low (.respond i t req)
      let some (j, e) := s.find i t req | pure (a, s)
      let ((_, ys), _) ← alone (hon (S.finalize e.st₀ a))
      let ok ← ys.elim (pure false) (tests e)
      pure (a, { s.put j { e with reply := some a } with failed := s.failed || !ok })
  | .permit .., s => pure (([], false), s)
  | .verdict .., s => pure ([], s)
  | .load l, s => (fun o => (o.1, { s with clients := o.2 })) <$> alone (hon (S.clients ⊤ (.load l) s.clients))
  | .start j k t lens, s =>
    match s.clients.keys[k]?.join with
    | none => pure (([], none), s)
    | some ck =>
      match (s.keys.map (·.map Prod.snd)).idxOf? (some (S.cref ck)) with
      | none => pure (([], none), s)
      | some i =>
        if !K.okLens lens then (fun o => (([o.1], none), { s with failed := s.failed || o.2.isSome })) <$>
          alone (hon (S.blind ck t (Scheme.blanks lens))) else do
        let xs ← Comp.coin (nonces K S.nOut)
        let _ ← xs.mapM fun x => low (.hide (i, t, x))
        let (l, o) ← alone (hon (S.blind ck t xs))
        pure (([K.relen lens l], o.map Prod.fst),
          o.elim s fun o => s.put j ⟨i, t, lens, o.1, xs, o.2, o.2, none⟩)
  | .finish j resp, s =>
    match s.sessions.lookup j with
    | none => pure (([], none), s)
    | some e => do
      let ((l, ys), st) ← alone (hon (S.finalize e.st resp))
      let l := [K.relenFin e.lens l]
      let some ys := ys | pure ((l, none), s.put j { e with st := st })
      let ok ← match e.reply with
        | some a => pure (decide (resp = a))
        | none => tests e ys
      pure ((l, some (e.lens.map fun _ => none)),
        { s.put j { e with st := st, reply := some (e.reply.getD resp) } with failed := s.failed || !ok })

/-! ### The POPRF adversary -/

def srv (q : Srv) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak) := call q

/-- The response just computed, and the points announced. -/
def lowReal : ∀ q : Low, Bytes × List Triple →
    M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × (Bytes × List Triple))
  | .key src, s => (·, s) <$> srv (.key src)
  | .corrupt i, s => (·, s) <$> srv (.corrupt i)
  | .upkeep i, s => (·, s) <$> srv (.upkeep i)
  | .accept i t req, s => (fun r => ((r.1, r.2.isSome), r.2.getD [], s.2)) <$> srv (.eval i t req)
  | .respond .., s => pure (s.1, s)
  | .test p y, s => (·.2, s) <$> srv (.check p.1 p.2.1 p.2.2 y)
  | .hide p, s => pure ((), s.1, p :: s.2)

/-- The functionality's books, without tickets, and whether the functionality would act otherwise. -/
structure Outer (S : Scheme Q R Leak) where
  f : Fn := {}
  core : Core S := {}
  low : Bytes × List Triple := ([], [])
  off : Bool := false

def Outer.Bad (s : Outer S) : Bool := s.off || s.core.failed

noncomputable def Outer.run (q : SimQ) (s : Outer S) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × Outer S) :=
  (fun o => (o.1.1, { s with core := o.1.2, low := o.2 })) <$> wrap lowReal (Wrap.core K q s.core) s.low

/-- The point is a session's own. -/
def Outer.touch (s : Outer S) (p : Triple) : Outer S := { s with off := s.off || p ∈ s.low.2 }

noncomputable def outer (lim : ℕ∞) : ∀ q : Call (fun _ : Q => False), Outer S →
    M.Adv Srv (Srv.Ans Leak) (q.Ans R Leak × Outer S)
  | .hash _ h, _ => h.elim
  | .key src, s => (fun (r, s) => (r, { s with
      f.keys := s.f.keys ++ [r.2.map Prod.snd], f.named := r.2.toList ++ s.f.named
      off := s.off || r.2.any fun k =>
        some k.2 ∈ s.f.keys ∨ some k.2 ∈ s.f.held ∨ s.f.named.lookup k.1 ≠ none })) <$>
      s.run K (.key src)
  | .corrupt i, s => if s.f.keys[i]?.join = none then pure (none, s) else
      Outer.run K (.corrupt i) { s with f.corrupt := i :: s.f.corrupt }
  | .upkeep i, s => if s.f.keys[i]?.join = none then pure (([], none), s) else s.run K (.upkeep i)
  | .eval i t req, s => if s.f.keys[i]?.join = none then pure (([], none), s) else do
    let ((l, ok), s) ← s.run K (.accept i t req)
    if !ok then pure ((l, none), s) else
    (fun (a, s) => ((l, some a), { s with f.answers := ((i, t, req), a) :: s.f.answers })) <$>
      s.run K (.respond i t req)
  | .value i t x, s => if s.f.keys[i]?.join = none then pure (([], none), s) else
      (·, s.touch (i, t, x)) <$> srv (.value i t x)
  | .check i t x y, s => if s.f.keys[i]?.join = none then pure (([], false), s) else
      (·, s.touch (i, t, x)) <$> srv (.check i t x y)
  | .cli (.load ld), s => (fun (r, s) => (r, { s with
      f.held := s.f.held ++ [r.2], f.named := naming ld r.2 ++ s.f.named
      off := s.off || r.2.any fun k => some k ∉ s.f.keys ∨ ¬ (s.f.wanted ld).all (· = k) })) <$>
      s.run K (.load ld)
  | .cli (.start k t xs), s =>
    match s.f.held[k]?.join with
    | none => pure (([], none), { s with f.sessions := s.f.sessions ++ [none] })
    | some ref => (fun (r, s) => (r, { s with
        f.sessions := s.f.sessions ++ [r.2.map (⟨ref, t, ·, xs, true⟩)]
        off := s.off || r.2.any fun req => ¬ (s.f.fresh S.reqId ref t req ∧ xs.length = S.nOut) })) <$>
        s.run K (.start s.f.sessions.length k t (xs.map List.length))
  | .cli (.finish j resp), s =>
    match s.f.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => if lim ≤ s.f.rejected then pure (([], none), s) else do
      let ((l, v), s) ← s.run K (.finish j resp)
      let s : Outer S := { s with f.sessions := s.f.sessions.set j (some { e with isOpen := false }) }
      match v, s.f.owner e.ref with
      | some _, some i => do
        let ys ← (e.inputs.take S.nOut).mapM fun x => Prod.snd <$> srv (.value i e.tag x)
        let s := e.inputs.foldl (fun s x => s.touch (i, e.tag, x)) s
        pure ((l, some (ys.map (·.getD []))), { s with off := s.off || !e.isOpen || none ∈ ys })
      | _, o => pure ((l, none), { s with
          f.rejected := s.f.rejected + 1
          off := s.off || (e.isOpen && o.any fun i => ((i, e.tag, e.req), resp) ∈ s.f.answers) })

/-- The environment's result, and whether a flag is up. -/
noncomputable def wrapper (lim : ℕ∞) (Z : Env M (fun _ => False) Leak α) :
    M.Adv Srv (Srv.Ans Leak) (α × Bool) :=
  Prod.map id Outer.Bad <$> wrap (outer K lim) Z {}

/-! ### The simulator -/

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  (X : Final.Simulator M (rom Q' R') Leak) {W : World Q R O}

/-- A public point that stands for a session's own point. The empty label names no deviation. -/
def spare (p : Triple) : Point := (.other (List.replicate p.1 0) (some []), p.2)

/-- The book of the POPRF game, the points paid for, those of sessions that started under a key
that was not corrupt, and the values bought. -/
structure Purse (O : Type) where
  book : Book := {}
  used : List Triple := []
  hidden : List Triple := []
  bought : List (Triple × O) := []

/-- Programs of a simulator in the ideal world. -/
abbrev SimProg (W : World Q R O) := W.M.Adv Triple fun _ => Option O

/-- The value at `p`, where no ticket is needed. -/
def peek (b : Purse O) (p : Triple) : SimProg W O :=
  alone (read (if p ∈ b.hidden then spare p else (.own p.1, p.2)))

/-- A purchase of `X`, under the rule of the POPRF game. -/
def purchase (p : Triple) (b : Purse O) : SimProg W (Option Bytes × Purse O) :=
  if p.1 ∈ b.book.corrupt then (fun y => (some (W.bytes y), b)) <$> peek b p else
  if p ∉ b.used ∧ b.book.cnt p.1 p.2.1 * S.nOut ≤ b.used.countP fun u => (u.1, u.2.1) = (p.1, p.2.1) then
    pure (none, b) else
  let b := { b with used := b.used.insert p }
  if p ∈ b.hidden then (fun y => (some (W.bytes y), b)) <$> peek b p else
  match b.bought.lookup p with
  | some y => pure (some (W.bytes y), b)
  | none => (fun y => (y.map W.bytes, { b with bought := y.toList.map (p, ·) ++ b.bought })) <$>
      call (RG := fun _ => Option O) p

abbrev Inner := (X.σ × Log Q' R') × Purse O

/-- One step of `X`; its oracle is a table of the simulator's own. -/
noncomputable def inner (q : (M.E ⊕ Q) ⊕ Final.SimQ) (s : Inner (O := O) X) :
    SimProg W (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × Inner (O := O) X) :=
  (fun o => (o.1.1, (o.1.2, o.2.1), o.2.2)) <$> (X.step q s.1.1).sim (σ := Log Q' R' × Purse O) (fun
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), t => (fun o => (o.1, o.2, t.2)) <$> Comp.coin (ro (unif R') q t.1)
    | .inr p, t => (fun o => (o.1, t.1, o.2)) <$> purchase (S := S) p t.2) (s.1.2, s.2)

def Inner.book (s : Inner (O := O) X) (b : Book) : Inner (O := O) X := (s.1, { s.2 with book := b })

noncomputable def lowIdeal : ∀ q : Low, Inner (O := O) X → SimProg W (q.Ans Leak × Inner (O := O) X)
  | .key src, s => (fun o => (o.1, o.2.book X (S.note o.2.2.book (.key src) o.1))) <$>
      inner (S := S) X (.inr (.key src)) s
  | .corrupt i, s => inner (S := S) X (.inr (.corrupt i)) (s.book X (S.note s.2.book (.corrupt i) none))
  | .upkeep i, s => inner (S := S) X (.inr (.upkeep i)) s
  | .accept i t req, s => inner (S := S) X (.inr (.accept i t req)) s
  | .respond i t req, s =>
      inner (S := S) X (.inr (.respond i t req)) (s.book X (s.2.book.answer (i, t, S.reqId req)))
  | .test p y, s => do
    let ((_, ok), s) ← inner (S := S) X (.inr (.permit p.1 p.2.1 p.2.2.length)) s
    let b := ok && decide (W.bytes (← peek s.2 p) = y)
    (fun o => (b, o.2)) <$> inner (S := S) X (.inr (.verdict p.1 p.2.1 p.2.2.length y.length b)) s
  | .hide p, s => pure ((), s.1,
      if p.1 ∈ s.2.book.corrupt then s.2 else { s.2 with hidden := p :: s.2.hidden })

/-- The core on top of `X`. -/
noncomputable def onInner (q : SimQ) (s : Core S × Inner (O := O) X) :
    SimProg W (q.Ans Leak × (Core S × Inner (O := O) X)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (core (M := M) K q s.1).sim (fun
    | .inl q, t => inner (S := S) X (.inl q) t
    | .inr q, t => lowIdeal (S := S) X q t) s.2

/-- `X` is asked to permit each output of an accepted session, as in the POPRF game. -/
noncomputable def permits (i : ℕ) (t : Bytes) : List ℕ → Inner (O := O) X → SimProg W (Inner (O := O) X)
  | [], s => pure s
  | n :: ns, s => inner (S := S) X (.inr (.permit i t n)) s >>= fun o => permits i t ns o.2

@[reducible] noncomputable def lifted : Simulator M W Leak where
  σ := Core S × Inner (O := O) X
  init := ({}, (X.init, []), {})
  step
    | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> inner (S := S) X (.inl q) s.2
    | .inr (.permit i t n), s => (fun o => (o.1, s.1, o.2)) <$> inner (S := S) X (.inr (.permit i t n)) s.2
    | .inr (.verdict i t n m b), s =>
        (fun o => (o.1, s.1, o.2)) <$> inner (S := S) X (.inr (.verdict i t n m b)) s.2
    | .inr (.finish j resp), s => do
      let (r, s) ← onInner K X (.finish j resp) s
      match r.2, s.1.sessions.lookup j with
      | some _, some e => (fun t => (r, s.1, t)) <$> permits (S := S) X e.i e.tag (e.lens.take S.nOut) s.2
      | _, _ => pure (r, s)
    | .inr q, s => onInner K X q s

/-! ### Clients that accept other keys -/

/-- The probability that a client accepts a key whose reference no honest key has at that time. -/
noncomputable def alienAdv {free : Q → Prop} (S : Scheme Q R Leak) (lim : ℕ∞) (Z : Env M free Leak α) :
    ENNReal :=
  real S lim ((·.2.2) <$> wrap (fun q (s : List (Option Bytes) × Bool) =>
    (fun r => (r, match q, r with
      | .key _, r => (s.1 ++ [r.2.map Prod.snd], s.2)
      | .cli (.load _), r => (s.1, s.2 || r.2.any fun k => some k ∉ s.1)
      | _, _ => s)) <$> call (RG := Call.Ans R Leak) q) Z ([], false)) true

end Sylvanite.Final.Uc.Wrap
