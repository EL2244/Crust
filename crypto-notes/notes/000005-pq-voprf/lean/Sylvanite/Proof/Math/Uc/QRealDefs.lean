import Sylvanite.Proof.Math.Uc.QDefs
/-! The world between the protocol and the wrapper: servers and clients are both oracles. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} {M : Model Q R} {α : Type}

structure Marks where
  (alien stale other reused touched zero odd : Bool)

/-- All but the last are bounded where clients are simulated. -/
def Marks.rare (m : Marks) : Bool := m.alien || m.stale || m.other || m.reused || m.touched || m.zero
def Marks.any (m : Marks) : Bool := m.rare || m.odd

structure Mid where
  f : Fn := {}
  keys : List (Option (Bytes × Bytes)) := []
  sessions : List (ℕ × Own Unit) := []
  hidden : List Triple := []
  /-- The points at which a value was asked for: sessions' own, and the environment's. -/
  own : List Triple := []
  reads : List Triple := []
  m : Marks := ⟨false, false, false, false, false, false, false⟩

abbrev Both := Srv ⊕ Cli (List Bytes)
abbrev BothR (Leak : Type) : Both → Type := SumR (Srv.Ans Leak) (Cli.Ans Leak)

def toS (q : Srv) : M.Adv Both (BothR Leak) (q.Ans Leak) := call (RG := BothR Leak) (.inl q)
def toC (q : Cli (List Bytes)) : M.Adv Both (BothR Leak) (q.Ans Leak) := call (RG := BothR Leak) (.inr q)

def values (i : ℕ) (t : Bytes) (xs : List Bytes) : M.Adv Both (BothR Leak) (List (Option Bytes)) :=
  xs.mapM fun x => Prod.snd <$> toS (.value i t x)

def checks (n : ℕ) (e : Own Unit) (ys : List Bytes) : M.Adv Both (BothR Leak) Bool :=
  (fun bs => ys.length = e.xs.length ∧ bs.all id) <$>
    ((e.xs.zip ys).take n).mapM fun xy => Prod.snd <$> toS (.check e.i e.tag xy.1 xy.2)

variable (S) in
def Mid.find (s : Mid) (i : ℕ) (t req : Bytes) : Option (ℕ × Own Unit) :=
  s.sessions.find? fun e => (e.2.i, e.2.tag, S.reqId e.2.req) = (i, t, S.reqId req)

def Mid.put (s : Mid) (j : ℕ) (e : Own Unit) : Mid :=
  { s with sessions := (j, e) :: s.sessions.filter (·.1 ≠ j) }

def Mid.touch (s : Mid) (p : Triple) : Mid :=
  { s with reads := p :: s.reads, m.touched := s.m.touched || p ∈ s.hidden }

variable (S) in
/-- The loaded key is not the honest key with public key pk. -/
def differs (pk : Bytes) : Load → Comp Q R Bool
  | .full pk' _ => pure (decide (pk' ≠ pk))
  | .short sh _ => (fun o => decide (o ≠ some sh)) <$> S.shorten pk

variable [Fintype O] [Nonempty O] (K : Kit S O)

/-- If dec, sessions run on inputs of their own and outputs come from the servers. -/
noncomputable def mid (dec : Bool) (lim : ℕ∞) : ∀ q : Call (fun _ : Q => False), Mid →
    M.Adv Both (BothR Leak) (q.Ans R Leak × Mid)
  | .hash _ h, _ => h.elim
  | .key src, s => (fun r => (r, { s with
      keys := s.keys ++ [r.2], f.keys := s.f.keys ++ [r.2.map Prod.snd], f.named := r.2.toList ++ s.f.named
      m.stale := s.m.stale || r.2.any fun k =>
        some k.2 ∈ s.f.keys ∨ some k.2 ∈ s.f.held ∨ s.f.named.lookup k.1 ≠ none })) <$> toS (.key src)
  | .corrupt i, s => if s.f.keys[i]?.join = none then pure (none, s) else
      (·, { s with f.corrupt := i :: s.f.corrupt }) <$> toS (.corrupt i)
  | .upkeep i, s => if s.f.keys[i]?.join = none then pure (([], none), s) else (·, s) <$> toS (.upkeep i)
  | .eval i t req, s => if s.f.keys[i]?.join = none then pure (([], none), s) else do
    let r ← match if dec then (s.find S i t req).bind (·.2.reply) else none, s.keys[i]?.join with
      | some a, some k => Prod.map ([·]) id <$> alone (hon (K.again k.1 t req a))
      | _, _ => toS (.eval i t req)
    let some a := r.2 | pure (r, s)
    let s : Mid := match s.find S i t req with
      | some (j, e) => if e.reply.isSome then s else s.put j { e with reply := some a }
      | none => s
    pure (r, { s with f.answers := ((i, t, req), a) :: s.f.answers })
  | .value i t x, s => if s.f.keys[i]?.join = none then pure (([], none), s) else
      (·, s.touch (i, t, x)) <$> toS (.value i t x)
  | .check i t x y, s => if s.f.keys[i]?.join = none then pure (([], false), s) else
      (·, s.touch (i, t, x)) <$> toS (.check i t x y)
  | .cli (.load ld), s => do
    let r ← toC (.load ld)
    let d ← match (r.2.bind s.f.owner).bind (s.keys[·]?.join) with
      | some k => alone (hon (differs S k.1 ld))
      | none => pure false
    pure (r, { s with
      f.held := s.f.held ++ [r.2], f.named := naming ld r.2 ++ s.f.named
      m.alien := s.m.alien || r.2.any fun k => some k ∉ s.f.keys
      m.other := s.m.other || d
      m.odd := s.m.odd || r.2.any fun k => ¬ (s.f.wanted ld).all (· = k) })
  | .cli (.start k t xs), s => do
    let lens := xs.map List.length
    let ref := s.f.held[k]?.join
    let enter (r : List Leak × Option Bytes) (s : Mid) : Mid := { s with
      f.sessions := s.f.sessions ++ [ref.bind fun ref => r.2.map (⟨ref, t, ·, xs, true⟩)]
      m.reused := s.m.reused || ref.any fun ref => r.2.any fun req => !s.f.fresh S.reqId ref t req
      m.odd := s.m.odd || (r.2.isSome && xs.length ≠ S.nOut) }
    match ref.bind s.f.owner with
    | none => (fun r => (r, enter r s)) <$> toC (.start k t xs)
    | some i =>
      if !K.okLens lens then
        (fun r => let r' := if dec then (r.1, none) else r
          (r', enter r' { s with m.odd := s.m.odd || r.2.isSome })) <$>
          toC (.start k t (if dec then Scheme.blanks lens else xs)) else do
      let xs' ← List.take S.nOut <$> Comp.coin (nonces K S.nOut)
      let r ← toC (.start k t (if dec then xs' else xs))
      let r := if dec then (r.1.map (K.relen lens), r.2) else r
      let s : Mid := { s with hidden := (xs'.map (i, t, ·)).reverse ++ s.hidden }
      let some req := r.2 | pure (r, enter r s)
      let vs ← values i t xs'
      pure (r, enter r { s.put s.f.sessions.length ⟨i, t, lens, req, xs', (), (), none⟩ with
        own := xs'.map (i, t, ·) ++ s.own, m.zero := s.m.zero || none ∈ vs })
  | .cli (.finish j resp), s =>
    match s.f.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => if lim ≤ s.f.rejected then pure (([], none), s) else do
      let r ← toC (.finish j resp)
      let s : Mid := { s with f.sessions := s.f.sessions.set j (some { e with isOpen := false }) }
      match s.sessions.lookup j, r.2 with
      | none, _ => pure (r, if r.2.isSome then s else { s with f.rejected := s.f.rejected + 1 })
      | some o, none => pure ((if dec then r.1.map (K.relenFin o.lens) else r.1, none), { s.put j o with
          f.rejected := s.f.rejected + 1
          m.odd := s.m.odd || (e.isOpen && ((o.i, e.tag, e.req), resp) ∈ s.f.answers) })
      | some o, some ys => do
        let ok ← match o.reply with
          | some a => pure (decide (resp = a))
          | none => if dec then checks S.nOut o ys else pure true
        let xs := e.inputs.take S.nOut
        let vs ← values o.i e.tag xs
        let s := xs.foldl (fun s x => s.touch (o.i, e.tag, x))
          (s.put j { o with reply := some (o.reply.getD resp) })
        pure (if dec then (r.1.map (K.relenFin o.lens), some (vs.map (·.getD []))) else r, { s with
          own := xs.map (o.i, e.tag, ·) ++ s.own
          m.zero := s.m.zero || none ∈ vs, m.odd := s.m.odd || !ok || !e.isOpen })

noncomputable def midAdv (dec : Bool) (lim : ℕ∞) (Z : Env M (fun _ => False) Leak α) :
    M.Adv Both (BothR Leak) (α × Mid) := wrap (mid K dec lim) Z {}

/-- Runs `midAdv` against the servers of `S` and the clients `cl`. -/
noncomputable def midRun {St : Type} (cl : ∀ q : Cli (List Bytes), Final.Clients S.CK St →
      Comp Q R (q.Ans Leak × Final.Clients S.CK St))
    (dec : Bool) (lim : ℕ∞) (Z : Env M (fun _ => False) Leak α) :
    PMF ((α × Mid) × (S.Servers × Final.Clients S.CK St)) :=
  M.run (serve (both S.servers cl) (midAdv K dec lim Z) ({}, {}))

/-- The world in which the rare events are bounded. -/
noncomputable abbrev dummyRun (C : S.ClientSim) (lim : ℕ∞) (Z : Env M (fun _ => False) Leak α) :=
  midRun K ((S.simulated C.marked false).clients ⊤) false lim Z

/-- A simulated client accepted a deviation. -/
def Dev {C : S.ClientSim} (s : (S.simulated C.marked false).Clients) : Prop :=
  ∃ e, some e ∈ s.sessions ∧ e.2.2.2 = true

/-- The hash queries of midAdv and the servers. -/
def tMid (n cKey cLoad cEval cVal qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  qH + (u * (cKey + 1) + qU * cKey + qE * cEval + qV * cVal + qL * cLoad + qS * (n * cVal) +
    qF * (2 * n * cVal))

/-- With the simulated clients. -/
def tDummy (n cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  tMid n cKey cLoad cEval cVal qH u qU qE qV qL qS qF +
    (qL * cLoad + qS * cBlind + qF * (cFin + n * cVal))

end Sylvanite.Final.Uc.Wrap
