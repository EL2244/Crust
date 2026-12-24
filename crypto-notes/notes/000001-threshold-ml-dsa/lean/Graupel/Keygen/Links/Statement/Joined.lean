import Graupel.Keygen.Links.Statement.Many
import Graupel.Keygen.Links.Statement.Cut
import MoulinUnaided.Statement.Crossed
/-! # Rounds 0 to 32 on real messages, under one key for each pair and one running digest

Rounds 0 to 22 are the network of Cut, and rounds 23 to 32 with signing are the game of Many. One PRF and one hash serve all rounds
under labels. A layer keeps what each party knows of its runs. When a session has passed round 22, a party begins round 23 on the
name of that session, on its replies, and on the keys of that session. Each stream of an honest pair is left open with the side
that reads it, so that Made can put keys under it.

*Ideal here:* the rows of all honest parties go on when the least of them passes the last echo, and the others then begin with no
test of their own. So no other party tests the last echo, and none begins before this pass. The game of Own has these moves. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Moulin.Engine (Setup Piece Dealt Crs)
open MoulinUnaided.EngineWire (Suite Wider Pad PadInput Small Asking Limits keyOf bare nameOf)
open MoulinUnaided.EngineWire.Apart (pass)
open Program (rest rules)
open Cut (Session session)

/-! ## One PRF and one hash -/
/-- The inputs of the PRF in rounds 0 to 22 and in rounds 23 to 32, and a stream, of which each input reads one part. -/
abbrev Flat (G : Setup) := (MoulinUnaided.EngineWire.Input G Piece Piece ⊕ PadInput G) ⊕ Input Digest Digest
abbrev Broad := ((Key × Dealt) × Pad) × Lines
abbrev Hashed (G : Setup) := (MoulinUnaided.EngineWire.Name G ⊕ Piece × (Moulin.Engine.Common G ⊕ Part)) ⊕ Moulin.Engine.Common G
/-- Two encodings of 64 bytes, the hash, the PRF under keys of pairs, and the other functions of Tools. No step reads the last input of
this PRF or the last part of its values. -/
structure Joint (G : Setup) : Type 1 where
  (W : Type) [addW : AddCommGroup W] [finW : Fintype W] (enc : Piece ≃ W) (bytes : Piece ≃ Digest) (hash : Hashed G → Piece)
  (prf : Key → Flat G ⊕ Unit → Broad × Key) (group : Digest × Published → Digest) (record : RQ × (Party → Key) → Digest)
  (own : Digest → CoinInput → Coins)
attribute [instance] Joint.addW Joint.finW
namespace Joint
variable {G : Setup} (J : Joint G)
def early : (MoulinUnaided.EngineWire.Name G ⊕ Piece × Moulin.Engine.Common G) ⊕ Moulin.Engine.Common G → Hashed G :=
  Sum.map (Sum.map id (Prod.map id .inl)) id
@[reducible] def engine : Suite G := ⟨Key, Key, J.W, J.enc, J.hash ∘ early, fun k x => (J.prf k (.inl (.inl (.inl x)))).1.1.1⟩
def wider : Wider J.engine := ⟨fun k x => (J.prf k (.inl (.inl x))).1.1, fun _ _ => rfl⟩
def later (y : MoulinUnaided.EngineWire.Name G ⊕ Digest × (Moulin.Engine.Common G ⊕ Part)) : Hashed G := .inl (y.map id (Prod.map J.bytes.symm id))
/-- The name of a key is the party that reads under it, or none for the key that both parties hold. -/
@[reducible] def late : Tools :=
  { Name := MoulinUnaided.EngineWire.Name G, Past := Moulin.Engine.Common G, KeyName := Option Party, neN := ⟨⟨.make 0⟩, fun _ => .inr 0⟩
    hash y := J.bytes (J.hash (J.later y)), group := J.group, record := J.record, pair k x := (J.prf k (.inl (.inr x))).1.2, own := J.own }
/-- The inputs of streams before the hash. -/
abbrev Plain := MoulinUnaided.EngineWire.Plain G ⊕ Input J.late.Name J.late.Hist
def flat : J.Plain → Flat G := Sum.map J.engine.flat J.late.hashed
end Joint
def Use.name {S P : Type} : Use S (S × P) → S | .pad _ h | .tag _ h => h.1 | .point s _ | .encrypt s _ | .stored s => s
/-- The session of two parties of the committee. -/
def pairIn {G : Setup} (s : MoulinUnaided.EngineWire.Name G) (i j : Party) : Option (Session G) :=
  if h : i.val < G.n ∧ j.val < G.n then some (s, min ⟨i, h.1⟩ ⟨j, h.2⟩, max ⟨i, h.1⟩ ⟨j, h.2⟩) else none
/-- The number that a task cites. The coordinator names it when a run starts, so it can hold the hash of the committee. -/
def cited {G : Setup} (t : Moulin.Engine.Task G) : ℕ := match t.kind with | .make ρ => ρ | .batch _ _ no _ | .hand _ _ no _ => no
/-- Each input names its session, and the origin of a key is this number with the pair. -/
@[reducible] def Joint.plan {G : Setup} (J : Joint G) : MoulinUnaided.KeyChain.Plan where
  H := J.Plain
  S := Session G
  Org := ℕ × Moulin.Engine.Party G × Moulin.Engine.Party G
  Id := Moulin.Engine.Party G
  Lab := Unit
  root x := (·, false) <$> x.elim (some ∘ session) fun y => pairIn y.2.2.name y.1 y.2.1
  origin s := (cited s.1.1, s.2)
  ends := Prod.snd
  label _ := ()

/-! ## What a party carries into round 23 -/
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (Q : ℕ)
abbrev Joint.face := (rest (many J.late T N C loads F Q) T N C R).face
/-- The party and task of each run, its nonces and the replies that it took, the named keys, and the replies of each session that passed. -/
structure Record where
  (runs : List (Moulin.Engine.Party (Program.setup T N C R) × Moulin.Engine.Task (Program.setup T N C R))) (nonces : ℕ → Option (Fin N → ℕ ⊕ ℕ))
  (seen : ℕ → List J.late.Past) (named : MoulinUnaided.EngineWire.Named J.engine) (passed : J.late.Name → Option (List J.late.Past))
def Record.init : Record J := ⟨[], fun _ => none, fun _ => [], fun _ _ _ => default, fun _ => none⟩
/-- The reply to round 22, which has no common value. -/
def closingReply {G : Setup} : Moulin.Engine.Common G := ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
/-- An order to party i in the session s. -/
abbrev ordered (s : J.late.Name) (i : Party) (o : Order J.late) : MoulinUnaided.EngineWire.Move (J.face loads F Q) J.engine :=
  .base (.inl (.within s (.inr (.inr (.inr (i, o))))))
/-- **The layer.** It names each session that passes, and it fills in the order to begin. -/
def keeping : (x : MoulinUnaided.EngineWire.Move (J.face loads F Q) J.engine ⊕ Small J.engine) → Record J →
    MoulinUnaided.EngineWire.Apart.Moves (J.face loads F Q) J.engine (Asking (J.face loads F Q) J.engine x × Record J)
  | .inl (.start j t), b => (fun r => (r, if r then { b with runs := b.runs ++ [(j, t)] } else b)) <$> pass (.start j t)
  | .inl (.begin c ns), b => (fun r => (r, if r.isSome then { b with nonces := update b.nonces c ns } else b)) <$> pass (.begin c ns)
  | .inl (.key n i j k), b => (·, { b with named := b.named.set n i j k }) <$> pass (.key n i j k)
  | .inl (.reply c r held sum tags), b => (fun m => (m, match m, b.runs[c]?, b.nonces c with
      | some _, some (i, t), some ns => let r := { r with nonces := if b.seen c = [] then ns else r.nonces }
        { b with seen := update b.seen c ((if i ∈ t.old then J.engine.fill t (bare r) else r) :: b.seen c) }
      | _, _, _ => b)) <$> pass (.reply c r held sum tags)
  | .inl (.pass c v tags), b => match b.runs[c]?, b.nonces c with
    | some (_, t), some ns => do
      let _ ← MoulinUnaided.EngineWire.Apart.pass (F := J.face loads F Q) (.base (.inl (.name (t, ns))))
      (fun r => (r, if r.isSome ∧ b.passed (t, ns) = none then { b with passed := update b.passed (t, ns) (b.seen c) } else b)) <$>
        pass (.pass c v tags)
    | _, _ => pure (none, b)
  | .inl (.base (.inl (.name _))), b => pure (some (), b)
  | .inl (.base (.inl (.within s (.inr (.inr (.inr (i, .begin ..))))))), b => match b.passed s with
    | some l => (·, b) <$> pass (ordered J loads F Q s i (.begin s (closingReply :: l) (fun _ => some i) fun j =>
        if h : i.val < N ∧ j.val < N then b.named (keyOf s ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0))
    | none => pure (some none, b)
  | x, b => (·, b) <$> call x

/-! ## The game -/
variable {X : Type} (RX : X → Type)
/-- An adversary moves in all rounds and makes further calls X. -/
abbrev Player := MoulinUnaided.EngineWire.Named.Beside (J.face loads F Q) J.engine RX (Forgery types)
variable {J loads F Q RX}
def kept (A : Player J loads F Q RX) : Player J loads F Q RX := fun y => Prod.fst <$> (A y).serve (fun
  | .inl x, b => (keeping J loads F Q x b).via fun z => .ask (.inl z) .ret
  | .inr z, b => .ask (.inr z) fun r => .ret (r, b)) (.init J)
variable (J) in
/-- The public oracles and the coins of honest parties. -/
abbrev Outer := Public ⊕ J.late.Drawn J.late.Hist
abbrev Outer.Ans : Outer J → Type := Two Public.Ans fun _ => Coins
def Outer.dist : (z : Outer J) → PMF z.Ans | .inl z => z.dist | .inr _ => unif _
variable (L : Limits) (n : ℕ)
/-- **The game of all rounds**, for n runs of single parties, with the further calls and the streams of honest pairs left open. A stream
names its side: whether the greater party of the pair reads it. -/
def reading (A : Player J loads F Q RX) : Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two Outer.Ans RX) fun _ => Broad) Prop :=
  (Cut.opened J.wider (rules T N C R n) L ((rest (many J.late T N C loads F Q) T N C R).after Program.layout) (kept A)).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl z) => .ask (.inl (.inr z)) .ret
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
/-- The coins of rounds 23 to 32 come from keys, as in Keys. -/
def owned (Y : Prog (Outer J) Outer.Ans Prop) : Prog Public Public.Ans Prop := Prod.fst <$> (Y.via fun
  | .inl z => .ask (.inl z) .ret | .inr y => drawing y.hashed).serve (Channels.underKeys J.own) fun _ => none
/-- The same program, as Keys reads it. -/
def asReader (Y : Prog (Outer J) Outer.Ans Prop) : Reader J.late J.late.Name J.late.Hist Public.Ans Prop := Y.via fun
  | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (.inr y)) .ret

/-! ## Claims on the joint -/
/-- **The digest runs on.** For the task that deals nothing, the digest on which round 23 begins takes the reply to round 22 into the
digest under the tags of the last echo, and the name of the session is the engine's. -/
def RunsOn : Prop := ∀ (G : Setup) (J : Joint G) P home no K (l : List J.late.Past) (i j : Moulin.Engine.Party G), i ∈ P → j ∈ P →
  l.map bare = l → let d : Moulin.Engine.Digest G := (⟨.batch P home no K⟩, l)
  J.late.sid (nameOf d) = J.bytes (J.engine.hash (.inl (.inl (nameOf d)))) ∧ ∃ dg,
    J.engine.hashed (.inl (.final, i, j, MoulinUnaided.EngineWire.between i j d, [])) = .inl (.final, i, j, dg, []) ∧
    J.late.digest (nameOf d, (closingReply :: l).map .inl) = J.bytes (J.engine.hash (.inl (.inr (dg, closingReply))))
/-- The record agrees with the network on each run that waits or has passed its check, and on the named keys. It holds no reply for a
run that has not begun, and a run that waits has not passed its check. -/
def Record.Agrees (b : Record J) (w : MoulinUnaided.EngineWire.Whole J.engine) : Prop := b.named = w.2.2.2.1.1 ∧ b.nonces = w.2.1.nonces ∧
  b.runs = w.2.2.1.runs.map (fun a => (a.party, a.dg.1)) ∧ (∀ c, b.runs[c]? = none ∨ b.nonces c = none → b.seen c = []) ∧
  ∀ c, ∀ a ∈ w.2.2.1.runs[c]?, (a.wait.isSome → a.kept = none) ∧ (a.wait.isSome ∨ a.kept.isSome →
    a.dg.2 = b.seen c ∧ ∀ ns ∈ b.nonces c, a.dg.2 ≠ [] → nameOf a.dg = (a.dg.1, ns))
/-- **The layer keeps the true values.** The record agrees at the start, and after each move. -/
def Tracks : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q L n s,
  (Record.init J).Agrees (Program.Fixed.start L s) ∧ ∀ x b w, b.Agrees w → Leaves (fun r => r.1.2.Agrees r.2)
    ((keeping J loads F Q x b).serve (MoulinUnaided.EngineWire.Named.lines J.wider (rules T N C R n) L s) w)
end Graupel.Keygen.Links
