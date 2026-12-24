import Gyre.Async.Statement.Game.Calls
/-! # The fallback: box M in the game with chances

A member may fall back at any time (rule K9). It then deals dealing 2, and dealing 3 if rule X3 calls for it, and runs
box M. A name marked ₂ extends the same name of `Statement/Game/Calls`.

For each king, a proof of rule M2 holds the hash of the prover's vector with 32 fresh bytes. The game holds the vector
and the bytes instead. Between an honest prover and an honest king, the view shows an empty entry and zeros (`veil`,
`veilPay`), and the adversary forwards such a proof in its veiled form (`unveil`). The specification's call of that
hash maps to a salt call, which returns the hidden vector if the bytes are right. A call on a vector and 32 bytes meets the hash in the proof exactly if the
salt call on these bytes returns this vector, outside collisions, so one salt call answers it. No claim states this map, which is a part of the ideal digests.
Hop 2 of proofs/gyre-async.md treats the hash itself.

Further differences from the specification: a member may run box M on a step at any time; a proof has an entry for
each position, not for each member; a claim of rule M2 is indexed by its place in the step's list; a king takes
vectors of any one length; and the adversary may call an honest prover's chain early. -/
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

/-- A call of the chain of rule M2, together with the DEALs that the step reads (rule R10). -/
structure MulCall (A : Type) where
  /-- The session. -/
  (s : Sid ℕ A)
  /-- The DEALs that the step reads (rule R10). -/
  (ds : List (Stmts ℕ A))
  /-- The step. -/
  (st : Step)
  /-- The kind of call. The value 0 marks call 0, 1 marks call 1, 2 marks a round's call and 3 marks the last call. -/
  (j n : ℕ)
  /-- The proof that holds all that the chain has read. -/
  (pf : Proof ℕ A)
/-- The name of the 32 fresh bytes of rule M1. It consists of the session, the step, the prover and the king. -/
abbrev SaltName (A : Type) := Sid ℕ A × Step × ℕ × ℕ
variable {L : Type} [Field L] [Algebra Common.Fq L] (τ : Place (V L) → V L)
  (ς : SaltName (V L) → ℕ)
/-- The hashes in the proof of prover `j`, with the entry at index `k` replaced by an empty entry (empty vector, 0) when
`pair` holds for `j` and king `k + 1`, that is, when both are honest. -/
def Setup.veiled (p : Setup L) (s : Sid ℕ (V L)) (j : ℕ) (hs : List (List (V L) × ℕ)) : List (List (V L) × ℕ) :=
  hs.mapIdx fun k h => if p.pair s j (k + 1) then ([], 0) else h
/-- The proof `pf` of prover `j` with its hashes veiled by `veiled`. -/
def Setup.veil (p : Setup L) (s : Sid ℕ (V L)) (j : ℕ) (pf : Proof ℕ (V L)) : Proof ℕ (V L) :=
  { pf with hashes := p.veiled s j pf.hashes }

/-- The content of a frame from position `j` as the adversary sees it. If `hide` holds, the vector of rule M1 shows as
zeros and its bytes as 0. Proofs and echoed proofs show in their veiled form. Other contents stay unchanged. -/
def Setup.veilPay (p : Setup L) (s : Sid ℕ (V L)) (j : ℕ) (hide : Prop) : Pay ℕ (V L) → Pay ℕ (V L)
  | .mulVec st xs salt => if hide then .mulVec st (xs.map fun _ => 0) 0 else .mulVec st xs salt
  | .proof st pf => .proof st (p.veil s j pf)
  | .proofEcho st run h pf => .proofEcho st run h (p.veil s h pf)
  | pay => pay
/-- The position `positionOf` of the process `x` in the session `s`, or 0 if `x` has not joined `s`. -/
def positionOf (x : Proc ℕ (V L)) (s : Sid ℕ (V L)) : ℕ := ((x.joinedAt s).map (·.1)).getD 0
/-- A fact of the honest process `x` as the adversary sees it. Frame contents and proofs in the fact are veiled. The
vector that a king took from prover `j` shows as zeros when `pair` holds for `j` with itself. -/
def Setup.veilFact (p : Setup L) (x : Proc ℕ (V L)) : Fact ℕ (V L) → Fact ℕ (V L)
  | .made s l pay => .made s l (p.veilPay s (positionOf x s) (p.pair s l l) pay)
  | .sent s l pay => .sent s l (p.veilPay s (positionOf x s) (p.pair s l l) pay)
  | .got s h pay => .got s h (p.veilPay s h (p.pair s h h) pay)
  | .proved s st run j pf => .proved s st run j (p.veil s j pf)
  | .proofEchoed s st run j pf => .proofEchoed s st run j (p.veil s j pf)
  | .proofHeld s st run j pf => .proofHeld s st run j (p.veil s j pf)
  | .endsOn s st run j pf => .endsOn s st run j (p.veil s j pf)
  | .took s st j k ds pf xs => .took s st j k ds (p.veil s j pf) (if p.pair s j j then xs.map fun _ => 0 else xs)
  | y => y
/-- The state as the adversary sees it: without shares, points, and vectors and bytes between honest positions. The
network keeps the messages of honest processes, and a frame to a corrupt party shows its vector. -/
def Setup.blank₂ (p : Setup L) (σ : State ℕ (V L)) : State ℕ (V L) := blank { σ with
  procs := σ.procs.map fun x => { x with mem := x.mem.map (p.veilFact x) }
  net := σ.net.map fun y => match y.x.2 with
    | .frame fr => { y with x := (y.x.1, .frame { fr with pay := p.veilPay fr.sid fr.src (¬ p.cor y.x.1) fr.pay }) }
    | _ => y }
/-- The proof that an honest process made at position `j` in the given session, step and run, if its veiled form equals
that of `pf`. If there is no such proof, this returns the veiled form of `pf`. -/
def Setup.unveil (p : Setup L) (σ : State ℕ (V L)) (s : Sid ℕ (V L)) (st : Step) (run j : ℕ) (pf : Proof ℕ (V L)) :
    Proof ℕ (V L) :=
  (σ.procs.findSome? (·.mem.findSome? fun
    | .proved s' st' run' j' pf' => if (s', st', run', j') = (s, st, run, j) ∧ p.veil s j pf' = p.veil s j pf then some pf' else none
    | _ => none)).getD (p.veil s j pf)
/-- The action of the model's game that the adversary's action names. A dealer's keys and a prover's bytes are its own
draws. The adversary names a frame to send, and a proof that it echoes, as it sees them. All other actions go to
`resolve`. -/
def Setup.resolve₂ (p : Setup L) (o : Out ℕ (V L)) (σ : State ℕ (V L)) : Act ℕ (V L) → Option (Act ℕ (V L))
  | .loc pid (.deal (.deal s b _ N)) => (σ.running pid).map fun x => .loc pid (.deal (.deal s b (keys τ s b (positionOf x s)) N))
  | .loc pid (.arith (.mulSend s st _)) => (σ.running pid).map fun x =>
      .loc pid (.arith (.mulSend s st (s.positions.map fun k => ς (s, st, positionOf x s, k))))
  | .loc pid (.send s l pay) => (σ.running pid).bind fun x => x.mem.findSome? fun
      | .made s' l' pay' => if s' = s ∧ l' = l ∧ p.veilPay s (positionOf x s) (p.pair s l l) pay' = pay then
          some (.loc pid (.send s l pay')) else none
      | _ => none
  | .inject pid q (.frame ⟨s, i, a, l, b, .proofEcho st run j pf⟩) =>
      some (.inject pid q (.frame ⟨s, i, a, l, b, .proofEcho st run j (p.unveil σ s st run j pf)⟩))
  | a => resolve τ o σ a
/-- A call of the adversary: a call of the earlier game, a call of the chain of rule M2, or a guess at the bytes of a
prover. -/
inductive Call₂ (A : Type)
  /-- A call of the earlier game. -/
  | old (x : Call A)
  /-- A call of the chain of rule M2. -/
  | mul (x : MulCall A)
  /-- A guess that `v` is the number of the bytes at the given name. -/
  | salt (x : SaltName A) (v : ℕ)
/-- The type of the reply to a call. A call of the earlier game gets that call's reply type, and a chain call gets a
value. A salt call gets the hidden vector or nothing. -/
abbrev Call₂.Reply : Call₂ (V L) → Type | old x => x.Reply | mul _ => V L | salt .. => Option (List (V L))
/-- The vector of prover `j` for king `k`, taken from a proof that an honest process made in run 2. If there is no such
proof, this returns the empty list. -/
def vectorAt (σ : State ℕ (V L)) : SaltName (V L) → List (V L) := fun (s, st, j, k) =>
  (σ.procs.findSome? (·.mem.findSome? fun
    | .proved s' st' 2 j' pf => if (s', st', j') = (s, st, j) then pf.hashes[k - 1]?.map (·.1) else none
    | _ => none)).getD []

/-- The inputs on which answers are drawn: the inputs of H outside box M, the calls of the chains of rule M2, and the
names of fresh bytes. -/
abbrev Inputs (L : Type) := Finset (Place (V L)) × Finset (MulCall (V L)) × Finset (SaltName (V L))
/-- The number of the 32 bytes at a name, read from the draws `ς` on `S`. -/
def bytes (S : Finset (SaltName (V L))) (ς : S → Fin (2 ^ 256)) (x : SaltName (V L)) : ℕ := (table S ς x).val
end Gyre.Async.Base
