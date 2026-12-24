import Sylvanite.Spec.Uc.QMix
/-!
The simulator for honest and adversarial keys together. It stands in front of an engine, which
simulates the honest keys and the hash function and is told which public keys clients accept.
-/
namespace Sylvanite.Final.Uc
open Quantum Model
variable {Q O : Type} {R : Q → Type} {Leak α : Type} [DecidableEq Q] {S : Scheme Q R Leak}

/-- An input-free client for keys of the adversary. It names one function for each output. -/
structure Dummy (S : Scheme Q R Leak) where
  St : Type
  start : S.CK → Bytes → List ℕ → Comp Q R ((Leak × Option (Bytes × St)) × Log Q R)
  finish : St → Bytes → Comp Q R ((Leak × Option (List (Option Bytes))) × St)
  /-- The function that a label names under a key. The simulator never computes it; `Dummy.inside`
  does, to give the client its outputs. -/
  fn : S.CK → Option Bytes → Bytes → Bytes → Comp Q R (Option Bytes)

def Dummy.inside (D : Dummy S) (foreign : List Bytes → Q → Bool) : Inside S where
  St := (S.CK × Bytes × List Bytes) × D.St
  foreign := foreign
  start ck t xs := Prod.map (Prod.map id (Option.map (Prod.map id ((ck, t, xs), ·)))) id <$>
    D.start ck t (xs.map List.length)
  finish a r := do
    let ((l, ls), st) ← D.finish a.2 r
    let some ls := ls | pure ((l, none), a.1, st)
    let ys ← (a.1.2.2.zip ls).mapM fun p => (·.getD []) <$> D.fn a.1.1 p.2 a.1.2.1 p.1
    pure ((l, some ys), a.1, st)

/-- What an engine is told: the honest references, and a public key that a client accepted. -/
inductive Note
  | names (refs : List Bytes)
  | accepted (pk : Bytes)

namespace Mix
variable (D : Dummy S)

/-- Programs that call an engine. -/
abbrev Front (R : Q → Type) (Leak : Type) :=
  Comp ((Q ⊕ SimQ) ⊕ Note) (SumR (SumR R (SimQ.Ans Leak)) fun _ => Unit)

def inner (q : SimQ) : Front R Leak (q.Ans Leak) :=
  Comp.ask (Q := (Q ⊕ SimQ) ⊕ Note) (R := SumR (SumR R (SimQ.Ans Leak)) fun _ => Unit) (.inl (.inr q))
def note (n : Note) : Front R Leak Unit :=
  Comp.ask (Q := (Q ⊕ SimQ) ⊕ Note) (R := SumR (SumR R (SimQ.Ans Leak)) fun _ => Unit) (.inr n)

/-- A program on the oracle with the entries `P` programmed. -/
def hashed {β} (P : Log Q R) (c : Comp Q R β) : Front R Leak β :=
  c.subst fun q => (P.get q).elim
    (Comp.ask (Q := (Q ⊕ SimQ) ⊕ Note) (R := SumR (SumR R (SimQ.Ans Leak)) fun _ => Unit) (.inl (.inl q)))
    pure

/-- `u` keys from fresh seeds. A key that repeats a reference or a public key is dropped. -/
def keys : ℕ → Front R Leak (List (Scheme.Given Leak))
  | 0 => pure []
  | u + 1 => do
    let ks ← keys u
    (fun r => ks ++ [(r.1, r.2.filter fun k => ks.all fun g => g.2.all fun k' => k'.1 ≠ k.1 ∧ k'.2 ≠ k.2)]) <$>
      inner (.key none)

structure State (D : Dummy S) where
  live : List (Option (Bytes × Bytes)) := []
  labels : List (ℕ × Bytes) := []
  /-- A held key is a number of the engine's or a key of the adversary; so is a session. -/
  held : List (Option (ℕ ⊕ S.CK)) := []
  sessions : List (ℕ × (ℕ ⊕ D.St)) := []
  loads : ℕ := 0
  starts : ℕ := 0
  valid : List Bytes := []
  /-- The public keys that the engine accepted, with their references. -/
  named : List (Bytes × Bytes) := []
  patch : Log Q R := []

variable (made : List (Scheme.Given Leak))

/-- Passes a load on, and keeps the answer if it names the reference that is due. -/
def pass (l : Load) (s : State D) : Front R Leak ((List Leak × Option Bytes) × State D) :=
  (fun r =>
    let k := r.2.filter fun k =>
      (Fn.wanted { named := s.named ++ (made.filterMap Prod.snd).reverse } l).all (· = k)
    ((r.1, k), { s with
      held := s.held ++ [k.map fun _ => .inl s.loads], loads := s.loads + 1
      named := naming l k ++ s.named })) <$> inner (.load l)

def front : ∀ q : Q ⊕ SimQ, State D → Front R Leak (SumR R (SimQ.Ans Leak) q × State D)
  | .inl q, s => (·, s) <$> hashed s.patch (Comp.ask q)
  | .inr (.key src), s =>
    let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
    pure (r, { s with live := s.live ++ [r.2], labels := src.toList ++ s.labels })
  | .inr (.load (.full pk ref)), s => do
    let (l, ck) ← hashed s.patch (S.validate pk ref)
    let some ck := ck | pure (([l], none), { s with held := s.held ++ [none] })
    if S.cref ck ∉ Inside.refs made then
      (fun _ => (([l], some (S.cref ck)),
        { s with held := s.held ++ [some (.inr ck)], valid := S.cref ck :: s.valid })) <$>
        note (.accepted pk)
    else if s.live.any (·.any (·.2 = S.cref ck)) then pass D made (.full pk (some (S.cref ck))) s
    else pure (([l], none), { s with held := s.held ++ [none] })
  | .inr (.load (.short sh ref)), s =>
    if ref ∈ Inside.refs made then pass D made (.short sh ref) s
    else if ref ∉ s.valid then pure (([], none), { s with held := s.held ++ [none] }) else
    (fun o => (([o.1], o.2.map S.cref), { s with held := s.held ++ [o.2.map .inr] })) <$>
      hashed s.patch (S.stored sh ref)
  | .inr (.start j k t lens), s =>
    match s.held[k]?.join with
    | none => pure (([], none), s)
    | some (.inl k') => (·, { s with
        sessions := (j, .inl s.starts) :: s.sessions, starts := s.starts + 1 }) <$>
        inner (.start s.starts k' t lens)
    | some (.inr ck) => (fun o => (([o.1.1], o.1.2.map Prod.fst), { s with
        sessions := o.1.2.toList.map (fun r => (j, .inr r.2)) ++ s.sessions
        patch := o.2 ++ s.patch })) <$> hashed s.patch (D.start ck t lens)
  | .inr (.finish j resp), s =>
    match s.sessions.lookup j with
    | none => pure (([], none), s)
    | some (.inl j') => (·, s) <$> inner (.finish j' resp)
    | some (.inr st) => (fun o => (([o.1.1], o.1.2),
        { s with sessions := (j, .inr o.2) :: s.sessions })) <$> hashed s.patch (D.finish st resp)
  | .inr q, s => (·, s) <$> inner q

/-- The keys, made before anything else. -/
def boot (u : ℕ) (made : Option (List (Scheme.Given Leak))) : Front R Leak (List (Scheme.Given Leak)) :=
  made.elim (keys u >>= fun ks => (fun _ => ks) <$> note (.names (Inside.refs ks))) pure

abbrev Booted := Option (List (Scheme.Given Leak)) × State D

def fronted (u : ℕ) (q : Q ⊕ SimQ) (s : Booted D) :
    Front R Leak (SumR R (SimQ.Ans Leak) q × Booted D) := do
  let made ← boot u s.1
  Prod.map id (some made, ·) <$> front D made q s.2

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O}

/-- An engine: a simulator that also takes notes. -/
structure Engine (M : Reg Q) (W : World Q R O) (Leak : Type) extends Simulator (qrom R M) W Leak where
  note : Note → σ → W.M.Adv Triple (fun _ => Option O) σ

variable (Y : Engine M W Leak)

def Engine.serve : ∀ q : (Q ⊕ SimQ) ⊕ Note, Y.σ → W.M.Adv Triple (fun _ => Option O)
    (SumR (SumR R (SimQ.Ans Leak)) (fun _ => Unit) q × Y.σ)
  | .inl (.inl q), s => Y.step (.inl (.inr q)) s
  | .inl (.inr q), s => Y.step (.inr q) s
  | .inr n, s => ((), ·) <$> Y.note n s

/-- The simulator for environments that ask for at most `u` keys. -/
@[reducible] noncomputable def simulator (u : ℕ) : Simulator (qrom R M) W Leak where
  σ := Booted D × Y.σ
  init := ((none, {}), Y.init)
  step
    | .inl (.inl (.act I)), s => (boot u s.1.1).sim Y.serve s.2 >>= fun b =>
      Prod.map id ((some b.1, s.1.2), ·) <$> Y.step (.inl (.inl (.act I))) b.2
    | .inl (.inl (.query q)), s => (boot u s.1.1).sim Y.serve s.2 >>= fun b =>
      Prod.map id ((some b.1, s.1.2), ·) <$> Y.step (.inl (.inl (.query (overQuery s.1.2.patch q)))) b.2
    | .inl (.inr q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (fronted D u (.inl q) s.1).sim Y.serve s.2
    | .inr q, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (fronted D u (.inr q) s.1).sim Y.serve s.2

end Mix
end Sylvanite.Final.Uc
