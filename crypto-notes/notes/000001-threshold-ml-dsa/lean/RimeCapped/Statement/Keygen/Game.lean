import RimeCapped.Statement.Keygen.Protocol
import Common.Hops.Game
/-! # The forgery game with key generation

Each honest party holds one uniform 32-byte seed. The adversary is the network, each coordinator and the corrupt parties. It gets the honest identity keys,
names one group description, starts runs of key generation, delivers their replies, starts a signing process of a party by Recover on data of its choice,
and sends requests to such a process. It may also use honest seeds on other descriptions and for acknowledgements (Away).

A party keeps one record for each group identifier, over all its processes. So a request may go on with a session that another process of this party
began, which only helps the adversary. Runs past the caps of the world are refused. Fresh bytes are uniform and unseen, no state is copied, each step runs
whole, and corruption is static. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Common.Hop
variable {G : Setting} {T : Signer G}

/-! ## Other work of an honest seed -/
/-- A description of this setting, or the bytes of any other one. -/
abbrev Root (G : Setting) := Description G ⊕ Bytes
def Root.value : Root G → Y T Dig | .inl p => H (.description p) | .inr x => H (.other x)
/-- A view, with its last two rounds written out. -/
inductive Trail (G : Setting) | root (z : Root G) | near (z : Root G) (s : Step) | far (V : Dig) (s s' : Step)
def Trail.value : Trail G → Y T Dig
  | root z => z.value
  | near z s => do H (.view (← z.value) s.1 s.2.1 s.2.2)
  | far V s s' => do H (.view (← H (.view V s.1 s.2.1 s.2.2)) s'.1 s'.2.1 s'.2.2)
/-- A run value, a signature on an entry, a certification, the pad of a certified box, and an acknowledgement. -/
inductive Away (G : Setting)
  | run (z : Root G) (r : Key) | round (V : Trail G) (k j : ℕ) (e : Dig) (rnd : Key)
  | certify (z : Root G) (V pub : Dig) (j : ℕ) (secret tail : Bytes) (rnd : Key)
  | reopen (z : Root G) (V pub : Dig) (j : ℕ) (b : Box) (s : G.W.identity.Sig) | ack (gid : Dig) (rnd : Key)
abbrev Away.Reply : Away G → Type
  | run .. => Dig | round .. | ack .. => G.W.identity.Sig | certify .. => Dig × B (33 * G.width) × G.W.identity.Sig
  | reopen .. => B (33 * G.width)
/-- The description that such work names. It must not be that of the group. -/
def Away.root : Away G → Option (Root G)
  | run z _ | certify z .. | reopen z .. | round (.root z) .. | round (.near z _) .. => some z
  | round (.far ..) .. | ack .. => none
def Away.answer (seed : Key) : (x : Away G) → Y T x.Reply
  | run z r => do H (.run seed (← z.value) r)
  | round V k j e rnd => do identitySign seed "round" (← H (.round (← V.value) k j e)) rnd
  | certify z V pub j secret tail rnd => do
    let gid ← H (.group (← z.value) V pub); let mac ← H (.mac seed gid j secret); let pad ← H (.box seed mac)
    pure (mac, pad, ← identitySign seed "certify" (← H (.certify gid j (xorBytes secret pad.bytes ++ tail, mac))) rnd)
  | reopen z V pub j b s => do
    let gid ← H (.group (← z.value) V pub)
    test (G.W.identity.verify (G.W.identity.gen (← H (.identity seed))).1 (context "certify") (← H (.certify gid j b)).bytes s)
    H (.box seed b.2)
  | ack gid rnd => identitySign seed "ack" gid rnd

/-! ## The game -/
/-- A call of an oracle, or a move. Runs and signing processes are named by their numbers. -/
inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Description G) | start (i : Party G) | step (m : ℕ) (r : Reply G) | recover (i : Party G) (r : RecoveryData G)
  | request (s : ℕ) (x : T.Req) | away (i : Party G) (x : Away G)
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ x => Option (T.Rep x) | away _ x => Option x.Reply
def Call.isOra : Call T → Bool | ora _ => true | _ => false
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → Option G.W.identity.VK) (description : Option (Description G)) (away : List (Description G))
  (runs : List (Party G × Option (Run G))) (signers : List (Group G × Held G)) (records : Dig × Party G → T.Record)
/-- The records under one identifier. -/
def under (records : Dig × Party G → T.Record) (gid : Dig) : Party G → T.Record := fun i => records (gid, i)
def Held.answer (a : Held G) : (x : Ask G T.P) → X T (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => pure (G.W.prf.use a.rootKey u) | .pair j u => pure (G.W.prf.use (a.pairKeys j) u)
def answer : (x : Call T) → State T → X T (x.Reply × State T)
  | .ora z, s => (·, s) <$> call z
  | .name p, s => pure ((), if s.description = none ∧ p ∉ s.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.vk i = some (p.keys i)
      then { s with description := p } else s)
  | .start i, s => match s.description with
    | some p => if Honest i ∧ s.runs.length < G.W.qRun ∧ (i = G.W.h → s.runs.countP (·.1 = i) < G.W.qG) then
        (fun r => (r.map (·.1), { s with runs := s.runs ++ [(i, r.map (·.2))] })) <$> (start p (s.seed i) i).run
      else pure (none, s)
    | none => pure (none, s)
  | .step m r, s => match s.description, s.runs[m]? with
    | some p, some (i, some a) =>
      (a.step p (s.seed i) i r).run >>= fun o => (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, s)
  | .recover i r, s => match s.description with
    | some p => if Honest i then
        (recover p (s.seed i) i r).run >>= fun o => (fun b => ((o.isSome, b.getD []), { s with signers := s.signers ++ o.toList })) <$>
          o.elim (unboxed p (s.seed i) i r).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | .request n x, s => match s.signers[n]? with
    | some (g, a) => (fun r => (some r.1, { s with records := update s.records (g.gid, a.i) r.2 }))
        <$> (T.step g a.toShare x (s.records (g.gid, a.i))).via a.answer
    | none => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (x.answer (s.seed i)).run
    else pure (none, s)
/-- Recovery data, a context, a message and the bytes of a signature. -/
structure Forgery (G : Setting) where (recoveryData : RecoveryData G) (ctx msg sig : Bytes)
/-- The stock verifier of ML-DSA-65 accepts (Rime.pointOf decodes the bytes, verifies and gives the challenge input), and the win holds. -/
def verdict {Q : Type} {R : Q → Type} (T : Signer G) (c : Win T) (hash : Bytes → Prog Q R Out) (k : PK)
    (l : Party G → T.Record) (ctx M sig : Bytes) : Prog Q R Bool := do
  let a ← pointOf hash k (format ctx M) sig
  pure (decide (ctx.length < 256 ∧ ∃ x ∈ a, c l (format ctx M) x))
/-- The adversary wins if Check accepts its recovery data for the description that it named, and the verdict holds under the key of these data. -/
def game (T : Signer G) (c : Win T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) where
  σ := State T
  Z := Ora T
  V := Ora.Ans
  ν := Ora.law
  first _ := lower do
    let seed ← sample (unif (Party G → Key))
    let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty⟩)
  host x s := lower (answer x s)
  last f s := lower <| s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.records g.gid) f.ctx f.msg f.sig
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)
end RimeCapped.Keygen
