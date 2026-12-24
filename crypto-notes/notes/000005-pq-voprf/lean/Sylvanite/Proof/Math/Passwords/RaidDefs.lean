import Sylvanite.Spec.Math.Passwords.RaidDefs
import Sylvanite.Spec.Passwords.HardenRaid
import Sylvanite.Proof.Math.Passwords.HardenDefs
/-!
The raid in the ideal world: with a record of tested inputs, hashes and values (`top false`), and with symbolic
verdicts and envelopes that are made from cells when they are stolen (`top true`).
-/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ isOwn Cfg Net Waiting Opened Web Record enrol verify rekey)
variable [Channel]

structure Aux where
  /-- Points of honest keys that the simulator read, exposed keys and tags, and inputs tried at the web server. -/
  tested : List Triple := []
  used : List (ℕ × Bytes) := []
  tried : List Bytes := []
  /-- The budget is exceeded. -/
  spent : Bool := false
  /-- The input of the password. -/
  x : Bytes := []
  /-- In second steps the nonce is cell number `ctr`. -/
  second : Bool := false
  ctr : ℕ := 0
  /-- On cells: the function and the nonce's cell of each record made. -/
  idx : List (Bytes × ℕ) := []
  /-- The parties' hashes and the values of their sessions. -/
  hlog : List (Bytes × Block) := []
  plog : List (Point × Bytes) := []

namespace Aux
variable (π : Par) (a : Aux)
def cand : Finset Bytes :=
  ((a.tested.filter fun t => (t.1, t.2.1) ∈ a.used).map (·.2.2)).toFinset ∪ a.tried.toFinset
def recount (corrupt : List ℕ) : Aux :=
  { a with spent := a.spent || decide (π.g < a.cand.card) || (!π.offline && a.used.any (·.1 ∈ corrupt)) }
def test (t : Triple) : Aux := { a with tested := t :: a.tested }
def use (u : ℕ × Bytes) : Aux := { a with used := u :: a.used }
def Good : Prop := a.x ∉ a.cand
/-- Two logged strings or points with one value, or a string whose value is zero. -/
def Clash : Prop := (∃ u ∈ a.hlog, ∃ v ∈ a.hlog, u.1 ≠ v.1 ∧ first num(digestBytes) u.2 = first num(digestBytes) v.2) ∨
  (∃ u ∈ a.plog, ∃ v ∈ a.plog, u.1 ≠ v.1 ∧ u.2 = v.2) ∨ ∃ u ∈ a.hlog, first num(digestBytes) u.2 = List.replicate num(digestBytes) 0
end Aux

abbrev EnvQ := (U₂ × (ℕ × Nm) × Z) ⊕ ℕ
abbrev EnvR : EnvQ → Type := SumR (fun q : U₂ × (ℕ × Nm) × Z => (fun _ : Z => Block) q.2.2) fun _ => Block

variable {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) (ob : O → Bytes) (blank : O)
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (π : Par)

abbrev MA := (ef.model blank).Adv EnvQ EnvR
noncomputable def rdP (p : Point) : MA ef blank O := alone (hon (Comp.ask (R := RX O) (.inr p)))

/-- A read of a point of an honest key. With `stop`, nothing is read beyond the budget. -/
noncomputable def readOwn (stop : Bool) (t : Triple) (f : Uc.Fn) (a : Aux) : MA ef blank (O × Uc.Fn × Aux) :=
  let a' := (a.test t).recount π f.corrupt
  if stop && a'.spent then pure (blank, f, { a with spent := true }) else (·, f, a') <$> rdP ef blank (.own t.1, t.2)

noncomputable def acc (stop : Bool) :
    ∀ q : ((ef.world ob blank).M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple, Uc.Fn × Aux →
    MA ef blank (SumR (SumR (ef.world ob blank).M.RE (SumR H fun _ => O)) (fun _ => Option O) q × Uc.Fn × Aux)
  | .inl (.inl e), s => (·, s) <$> alone (Comp.ask (Q := (ef.model blank).E ⊕ Pw.X)
      (R := SumR (ef.model blank).RE (RX O))
      (.inl (e.1, fun p => (s.1.locked p ∨ (stop && s.2.spent) ∧ isOwn p) ∨ e.2 p)))
  | .inl (.inr (.inl q)), s => (·, s) <$> blk _ q
  | .inl (.inr (.inr p)), s => if s.1.locked p then pure (blank, s) else
      match p with
      | (.own i, t) => readOwn ef blank π stop (i, t) s.1 s.2
      | p => (·, s) <$> rdP ef blank p
  | .inr t, s => match s.1.spend t.1 t.2.1 1 with
    | some g => Prod.map some id <$> readOwn ef blank π stop t g s.2
    | none => pure (none, s)

/-- The leakage, the simulator, the functionality and the record. -/
abbrev TS := List Leak × X.σ × Uc.Fn × Aux

noncomputable def simA (stop : Bool) (q : (M.E ⊕ Bytes) ⊕ Uc.SimQ) (t : X.σ) (s : Uc.Fn × Aux) :
    MA ef blank (SumR (SumR M.RE H) (Uc.SimQ.Ans Leak) q × X.σ × Uc.Fn × Aux) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (X.step q t).sim (acc ef ob blank π stop) s

/-- Calls of the game on cells: a cell; a new record with its function; a check
against record `i` with an input, if it is a guess, and a function; the nonce of record `i`, if its function
is the honest key's. -/
inductive Sym
  | cell (nm : Nm) (z : Z)
  | made (y : Bytes)
  | same (i : ℕ) (x : Option Bytes) (y : Bytes)
  | nonce (i : ℕ) (kref : Bytes)

abbrev St' := ℕ ⊕ Sym

/-- A name for each function. -/
noncomputable def code (i : Index) : Bytes := List.replicate (Encodable.encode (match i with
  | .own i => (Sum.inl i : ℕ ⊕ List ℕ × Option (List ℕ))
  | .other r l => .inr (r.map BitVec.toNat, l.map (List.map BitVec.toNat)))) 0

def exposeAt (sym : Bool) (f : Uc.Fn) (kref tag : Bytes) (a : Aux) : Aux :=
  match f.owner kref with
  | some i => let a' := (a.use (i, tag)).recount π f.corrupt
    if sym && a'.spent then { a with spent := true } else a'
  | none => { a with spent := true }

def guessAt (sym : Bool) (f : Uc.Fn) (x : Bytes) (a : Aux) : Aux :=
  let a' := { a with tried := x :: a.tried }.recount π f.corrupt
  if sym && a'.spent then { a with spent := true } else a'

/-- `hcall` with the record. With `sym`, reads stop at the budget and a session's output names its function. -/
noncomputable def tcall (sym : Bool) : ∀ q : Pw.Call ℕ St' ℕ, TS ef ob blank X → MA ef blank (q.Ans × TS ef ob blank X)
  | .block b, (l, t, f, a) => (fun r => (r, l, t, f, { a with hlog := (domain ++ b, r) :: a.hlog })) <$>
      blk _ (domain ++ b)
  | .rand n, (l, t, f, a) => if a.second ∧ n ≤ 136 then
      (fun r => (first n r, l, t, f, { a with ctr := a.ctr + 1 })) <$> Model.call (RG := EnvR) (.inr a.ctr)
    else (·, l, t, f, a) <$> Comp.coin (bytes n)
  | .hard k salt y, s => pure (hard k salt y, s)
  | .oprf .gen, (l₀, t, f₀, a) => do
    let ((l, k), t, f, a) ← simA ef ob blank X π sym (.inr (.key none)) t (f₀, a)
    let k := k.filter fun k => some k.2 ∉ f.keys ∧ some k.2 ∉ f.held ∧ f.named.lookup k.1 = none
    pure (k.map (f₀.keys.length, ·), l ++ l₀, t,
      { f with keys := f.keys ++ [k.map Prod.snd], named := k.toList ++ f.named }, a)
  | .oprf (.corrupt i), (l₀, t, f, a) => if f.keys[i]?.join = none then pure ([], l₀, t, f, a) else
    (fun o => (o.1.getD [], l₀, o.2)) <$> simA ef ob blank X π sym (.inr (.corrupt i)) t
      ({ f with corrupt := i :: f.corrupt }, a.recount π (i :: f.corrupt))
  | .oprf (.evaluate i tag req), (l₀, t, f, a) => if f.keys[i]?.join = none then pure (none, l₀, t, f, a) else do
    let ((l, ok), t, f, a) ← simA ef ob blank X π sym (.inr (.accept i tag req)) t (f, a)
    if !ok then pure (none, l ++ l₀, t, f, a) else
    let (resp, t, f, a) ← simA ef ob blank X π sym (.inr (.respond i tag req)) t
      (f.grant S.reqId S.nOut i tag req, a)
    pure (some resp, l ++ l₀, t, { f with answers := ((i, tag, req), resp) :: f.answers }, a)
  | .oprf (.validate pk kref), (l₀, t, f₀, a) => do
    let ((l, r), t, f, a) ← simA ef ob blank X π sym (.inr (.load (.full pk (some kref)))) t (f₀, a)
    let r := r.filter fun r => (f.wanted (.full pk (some kref))).all (· = r)
    pure (r.map fun _ => f₀.held.length, l ++ l₀, t,
      { f with held := f.held ++ [r], named := naming (.full pk (some kref)) r ++ f.named }, a)
  | .oprf (.blind k tag x), (l₀, t, f, a) =>
    match f.held[k]?.join with
    | none => pure (none, l₀, t, { f with sessions := f.sessions ++ [none] }, a)
    | some ref => do
      let ((l, req), t, g, a) ← simA ef ob blank X π sym (.inr (.start f.sessions.length k tag [x.length])) t (f, a)
      let req := req.filter fun req => g.fresh S.reqId ref tag req ∧ 1 = S.nOut
      pure (req.map (·, .inl f.sessions.length), l ++ l₀, t,
        { g with sessions := g.sessions ++ [req.map (⟨ref, tag, ·, [x], true⟩)] }, a)
  | .oprf (.finalize (.inl j) resp), (l₀, t, f, a) =>
    match f.sessions[j]?.join with
    | none => pure (none, l₀, t, f, a)
    | some s => do
      let ((l, v), t, f, a) ← simA ef ob blank X π sym (.inr (.finish j resp)) t (f, a)
      let f := { f with sessions := f.sessions.set j (some { s with isOpen := false }) }
      match if s.isOpen then f.settle S.reqId ver s resp v else none with
      | none => pure (none, l ++ l₀, t, { f with rejected := f.rejected + 1 }, a)
      | some (is, f) => if sym then pure (is.head?.map code, l ++ l₀, t, f, a) else
        (fun ys => (ys.head?.map Prod.snd, l ++ l₀, t, f, { a with plog := ys ++ a.plog })) <$>
          (is.zip s.inputs).mapM fun p => (fun y => ((p.1, s.tag, p.2), ob y)) <$> rdP ef blank (p.1, s.tag, p.2)
  | .oprf (.finalize (.inr (.cell nm z)) _), (l₀, t, f, a) =>
    match f.owner nm.1 with
    | some i => if a.spent ∨ (i, nm.2.1) ∉ a.used then pure (none, l₀, t, f, a) else
      (fun b => (some (first 136 b), l₀, t, f, a)) <$>
        Model.call (RG := EnvR) (.inl (((i, nm.2.1, a.x), nm, a.x), (i, nm), z))
    | none => pure (none, l₀, t, f, a)
  | .oprf (.finalize (.inr (.made y)) _), (l₀, t, f, a) =>
    pure (none, l₀, t, f, { a with idx := a.idx ++ [(y, a.ctr)], ctr := a.ctr + 1 })
  | .oprf (.finalize (.inr (.same i x y)) _), (l₀, t, f, a) =>
    pure (if x.all (· = a.x) ∧ a.idx[i]?.map Prod.fst = some y then some [] else none, l₀, t, f, a)
  | .oprf (.finalize (.inr (.nonce i kref)) _), (l₀, t, f, a) =>
    match a.idx[i]?, f.owner kref with
    | some (y, k), some j => if y = code (.own j) then
        (fun r => (some (first 32 r), l₀, t, f, a)) <$> Model.call (RG := EnvR) (.inr k) else pure (none, l₀, t, f, a)
    | _, _ => pure (none, l₀, t, f, a)

/-! ### The steps on cells -/
section
variable {K SK : Type}
def sym (q : Sym) : Party K St' SK (Option Bytes) := call (.oprf (.finalize (.inr q) []))
def cell (nm : Nm) (z : Z) : Party K St' SK Bytes := do need .malformed (← sym (.cell nm z))
def nameOf (r : Record) (tag : Bytes) : Party K St' SK Nm := do
  let salt ← hash 32 "salt" [r.kref, tag]
  if h : r.stretch.ok then pure (r.kref, tag, ⟨_, h⟩, salt) else throw .malformed
def enrolledS (p : Waiting St') (resp : Bytes) : Party K St' SK Bytes := do
  let y ← agree p.states resp
  let r ← lift p.record.bytes
  discard (sym (.made y))
  pure r
def opens (p : Waiting St') (stale : Bool) (secret : Bytes) : Opened :=
  ⟨secret, p.account, p.record.handle, if stale then some p.x else none⟩
def namedS (given : Bool) (p : Waiting St') (stale : Bool) (resp : Bytes) : Party K St' SK Opened := do
  discard (agree p.states resp)
  check .denied given
  let nm ← nameOf p.record p.tag
  let e := p.record.envelope
  check .denied (e.length = num(64 + digestBytes))
  check .denied ((← cell nm (true, [e.take 64, str "harden", p.account])).take num(digestBytes) = e.drop 64)
  pure (opens p stale (xor ((e.drop 32).take 32) (← cell nm (false, [e.take 32, le64 0]))))
def ownS (i : ℕ) (hidden : Bool) (secret : Bytes) (p : Waiting St') (stale : Bool) (resp : Bytes) :
    Party K St' SK Opened := do
  let y ← agree p.states resp
  discard (need .denied (← sym (.same i (if hidden then none else some p.x) y)))
  pure (opens p stale secret)
def stolenS (i : ℕ) (m : Made) : Party K St' SK Bytes := do
  let r ← lift (Record.read.all m.record)
  let nm ← nameOf r m.tag
  let nonce ← need .malformed (← sym (.nonce i m.kref))
  let head := nonce ++ xor m.secret (← cell nm (false, [nonce, le64 0]))
  let t ← cell nm (true, [head, str "harden", m.account])
  lift { r with envelope := head ++ t.take num(digestBytes) }.bytes

def finishS (s : Site K St' SK) (j : Job St') (resp : Bytes) (rogue : Bool) :
    Hon K St' SK (Except Err Unit × Site K St' SK) :=
  match j.kind with
  | .set secret => (fun r => (r.map fun _ => (), { s with
      made := s.made ++ r.toOption.toList.map (⟨j.tenant, j.p.account, j.p.record.kref, j.p.tag, ·, secret, rogue⟩) })) <$>
      (enrolledS j.p resp).run
  | .named record stale => (fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      lost := s.lost || (rogue && record.isSome)
      forged := s.forged || (r.isOk && !record.any fun x => (j.tenant, j.p.account, x) ∈ s.stolen) })) <$>
      (namedS record.isSome j.p stale resp).run
  | .own i hidden stale => (fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList, tried := s.tried + Site.tries hidden r })) <$>
      (ownS i hidden ((s.made[i]?.map (·.secret)).getD []) j.p stale resp).run

noncomputable def stepS (b : Bool) : ∀ q : Op, Site K St' SK → Hon K St' SK (q.Ans × Site K St' SK)
  | .deliver j n, s => s.jobs[j]?.join.elim (pure (.error .malformed, s)) fun job => do
    let (r, s) ← s.send shape rates job.tenant job.msg n
    match r with
    | .error e => pure (.error e, s)
    | .ok resp =>
      Prod.map (fun r => Except.ok (resp, r)) id <$> finishS (s.close j) job resp false
  | .reply j resp, s => s.jobs[j]?.join.elim (pure (.error .malformed, s)) fun job =>
    if s.holds job.p.record.kref ∨ (shape job.p.record.kref).any Channel.lets then
      finishS (s.close j) job resp (s.bends shape job.p.record.kref)
    else pure (.error .malformed, s)
  | .steal i, s => s.made[i]?.elim (pure (none, s)) fun m => (fun r => (r.toOption, { s with
      stolen := r.toOption.toList.map (m.tenant, m.account, ·) ++ s.stolen
      exposed := (m.kref, m.tag) :: s.exposed
      lost := s.lost || m.rogue })) <$> (stolenS i m).run
  | q, s => Site.step shape rates b q s
end

theorem Site.of_bends {shape : Bytes → Option Shape} {K St SK} {s : Site K St SK} {k : Bytes}
    (c : s.holds k ∨ (shape k).any Channel.lets) (n : s.bends shape k = false) :
    (∃ sh, shape k = some sh ∧ Channel.lets sh) ∧ ∃ x ∈ s.secrets, x.1 = k := by
  by_cases h : s.holds k
  · simpa [Site.bends, h, Option.any_eq_true] using n
  · refine ⟨(Option.any_eq_true ..).1 (c.resolve_left h), ?_⟩
    simp only [Site.holds, decide_eq_true_eq, not_or, not_not] at h
    exact List.mem_map.1 h.2

abbrev GS := Site ℕ St' ℕ × TS ef ob blank X

/-- Before a call: the record notes what the call exposes. -/
def before (sy : Bool) (q : Op) (s : Site ℕ St' ℕ) (f : Uc.Fn) (a : Aux) : Aux :=
  let second (j : ℕ) (rogue : Bool) := match s.jobs[j]?.join with
    | some ⟨_, _, p, .named (some _) _⟩ => if rogue ∧ s.bends shape p.record.kref then { a with spent := true }
        else exposeAt π sy f p.record.kref p.tag a
    | _ => a
  match q with
  | .deliver j _ => { second j false with second := true }
  | .reply j _ => { second j true with second := true }
  | .steal i => { (s.made[i]?.elim a fun m =>
      if m.rogue then { a with spent := true } else exposeAt π sy f m.kref m.tag a) with second := false }
  | _ => { a with second := false }

/-- After a call that counts as a guess the record notes its input. -/
def after (sy : Bool) (q : Op) (old new : Site ℕ St' ℕ) (s : TS ef ob blank X) : TS ef ob blank X :=
  match q with
  | .deliver j _ | .reply j _ => match old.jobs[j]?.join with
    | some job => if old.tried < new.tried then (s.1, s.2.1, s.2.2.1, guessAt π sy s.2.2.1 job.p.x s.2.2.2) else s
    | none => s
  | _ => s

open Classical in
/-- After the draw the record holds the input, and a law outside the budget exceeds it. -/
noncomputable def drawn (old : Site ℕ St' ℕ) (s : GS ef ob blank X) : MA ef blank (GS ef ob blank X) :=
  match old.pw, s.1.pw with
  | none, some d => (fun b => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, { s.2.2.2.2 with
      x := first num(digestBytes) b, spent := s.2.2.2.2.spent || decide ¬ Dict π.g' π.p d.1 })) <$>
      blk _ (domain ++ frame "input" [d.2])
  | _, _ => pure s

noncomputable def tstep (sy b : Bool) : ∀ q : (M.E ⊕ Bytes) ⊕ (Op ⊕ Unit), GS ef ob blank X →
    MA ef blank (SumR (SumR M.RE H) (SumR Op.Ans fun _ => List Leak) q × GS ef ob blank X)
  | .inl q, (s, l, t, f) => (fun o => (o.1, { s with
      corrupt := s.corrupt.map (Prod.map id (· + Sum.elim M.cost (fun _ => 1) q)) }, l, o.2)) <$>
      simA ef ob blank X π sy (.inl q) t f
  | .inr (.inl q), (s, l, t, f, a) => do
    let o ← ((if sy then stepS shape rates b q s else Site.step shape rates b q s)).sim
      (tcall ef ob blank hard S X ver π sy) (l, t, f, before shape π sy q s f a)
    (o.1.1, ·) <$> drawn ef ob blank X π s (o.1.2, after ef ob blank X π sy q s o.1.2 o.2)
  | .inr (.inr _), s => pure (s.2.1, s)

noncomputable def top {α} (sy b : Bool) (A : Adv M Leak Op Op.Ans α) : MA ef blank (α × GS ef ob blank X) :=
  A.sim (tstep ef ob blank hard S X ver shape rates π sy b) ({}, [], X.init, {}, {})

/-- Cells as the parties compute them. -/
noncomputable def realEnv : ∀ q : EnvQ, (ef.model blank).Adv ℕ (fun _ => Block) (EnvR q)
  | .inl (u, _, z) => do
    let y ← alone (hon (Comp.ask (R := RX O) (.inr (.own u.1.1, u.1.2))))
    let rw ← blk _ (ins₁ ob hard u.2 y)
    blk _ (ins₂ z rw)
  | .inr k => Model.call (RG := fun _ => Block) k

noncomputable def runReal {β} (c : MA ef blank β) : PMF β := runP _ (via (realEnv ef ob blank hard) c)
noncomputable def runIdeal {β} (c : MA ef blank β) : PMF β :=
  runP _ (via (bySnd (RZ := fun _ : Z => Block) (RP := fun _ : ℕ => Block)) c)

def GS.aux (s : GS ef ob blank X) : Aux := s.2.2.2.2
def Site.Within {K St SK} (s : Site K St SK) : Prop := s.Fair π.offline π.g π.g' π.p

/-- A bound on the oracle queries of the game, with room for the finders. -/
def rtotal (a c qH q : ℕ) : ℕ := a * qH + (16 * c + 128) * (q + 1)

end Sylvanite.Pw.Raid
