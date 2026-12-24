import Refine.MoulinUnaided.Statement.Sessions
import Fips204.Statement.Algorithms
/-! # The mark of a share, and what a consent names

A party stores a mark when the last echo of the session that wrote its share has passed, and C12 reads it. The stored form ends in a tag under
the party's secret hk, and Mark::read takes no other bytes. No claim says that the tag is hard to forge,
and no game reads these tests. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

/-- The key file of a share's sharing, and its mark. -/
def Share.file (O : Calls) (S : Share) : Bytes := S.group.keyFile O S.com.order
def Share.mark (O : Calls) (S : Share) : Bytes := markOf (S.file O) S.index
/-- The stored form of a mark: its bytes, and a tag on them under hk. -/
def tagged (O : Calls) (hk mark : Bytes) : Bytes := mark ++ (O.prf hk (purpose "mark") [mark]).first 32
/-- The calls that write and read a mark under the secret hk. A mark of at most 67 bytes, as each mark of the code is, is written with its tag. Bytes are read just if they end in the tag on their first 67. -/
def Keeping (O : Calls) (hk : Bytes) (write : share.Mark → Result (alloc.vec.Vec U8)) (read : Slice U8 → Result (Option share.Mark)) : Prop :=
  (∀ m, m.bytes.val.length ≤ 67 → write m ⦃ y => bytes y.val = tagged O hk (bytes m.bytes.val) ⦄) ∧
  ∀ y : Slice U8, read y ⦃ o => o.map (bytes ·.bytes.val) = let m := (bytes y.val).take 67
    if y.val.length = 99 ∧ bytes y.val = tagged O hk m then some m else none ⦄
variable [Ext]
def Marked (x : share.Share × share.Mark) (S : Share) : Prop := ShareIs x.1 S ∧ bytes x.2.bytes.val = S.mark calls
/-- The call takes the step of a party's round, and gives the mark beside a share alone. -/
def Marking {S σ B : Type} (chan : S → channel.Channel) (Is : S → Chan → σ → List Field → Prop) (spec : Session σ Share B)
    (round : session.Party S → Slice U8 → Result (core.result.Result (session.Step (share.Share × share.Mark)) Abort × session.Party S)) :
    Prop := ∀ p st (y : Slice U8), PartyIs chan Is p st → round p y ⦃ r =>
  Ends (StepIs Marked) r.1 (Party.round calls spec st (bytes y.val)).1 ∧ PartyIs chan Is r.2 (Party.round calls spec st (bytes y.val)).2 ⦄
/-- A share names its key file. A mark is written under its tag, read back from any bytes and tested. Wherever the rounds of key generation or of a new party
meet a specification, as in Keygens and Reshares, the calls that give the mark meet it too. Where a party of key generation waits, so
does its call. -/
def Marks : Prop := Wide →
  (∀ s S, ShareIs s S → share.Share.key_file s ⦃ y => bytes y.val = S.file calls ⦄ ∧
    share.Mark.of s ⦃ m => bytes m.bytes.val = S.mark calls ⦄) ∧
  (∀ m (f : Slice U8) i, f.val.length ≤ 65 →
    share.Mark.fits m f i ⦃ r => r = true ↔ bytes m.bytes.val = markOf (bytes f.val) i.val ⦄) ∧
  (∀ i d, IdentityIs i d → Keeping calls d.hk (share.Mark.write · i) (share.Mark.read i)) ∧
  ∀ (E σ : Type) (I : engine.Engine E),
    (∀ Is (spec : Session σ Share Group) c, PartyMeets (·.channel) Is (keygenCode I) calls spec c ShareIs →
      Marking (·.channel) Is spec (keygen.Keygen.round I · c)) ∧
    (∀ Is (spec : Session σ Share Unit), PartyMeets (·.channel) Is (joinCode I) calls spec () ShareIs →
      Marking (·.channel) Is spec (reshare.join.Join.round I)) ∧
    ∀ (Is : _ → _ → σ → _) c, PartyWaits (·.channel) Is (keygenCode I) c → ∀ p st (y : Slice U8), PartyIs (·.channel) Is p st →
      keygen.Keygen.round I p c y ⦃ r => r.1 = .Err (if st.isSome then .Task else .OutOfTurn) ∧ r.2 = p ⦄
/-- What the tests at the start of a request give, on the specification. A signer starts on a message only for the sharing that the
consent names, and never on a key file. It starts on its key file only with the mark of its own index, and a share's mark has 67 bytes,
so its stored form is read back, begins with 254, and fits no other key file or index. Equal key files name one sharing (its committee by a hash), or Hash collides on
two named inputs. A party ends with a share only in the phase Stored, on a reply that passes the checks of the channel. That this phase
awaits the last echo stands in KeygenIs and JoinIs. -/
def Consents : Prop := ∀ O : Calls,
  (∀ (b b' : Batch) s y m x, b.sign O s y m = (.ok x, b') → s = b.keyFile ∧ Framed m ∧ ∀ (G : Group) order, m ≠ G.keyFile O order) ∧
  (∀ (b b' : Batch) mark y x, b.signKeyFile O mark y = (.ok x, b') →
    mark = markOf b.keyFile (b.ch.parties.signers.getD b.ch.place 0)) ∧
  (∀ S : Share, (S.mark O).length = 67 ∧ (S.mark O).head? = some 254 ∧
    ∀ file i, S.mark O = markOf file i → file = S.file O ∧ i % 256 = S.index % 256) ∧
  (∀ (G G' : Group) o o', G.keyFile O o = G'.keyFile O o' → let parts (g : Group) o := [g.committee, o, g.title, List.ofFn g.rho, g.tBytes]
    (G.committee = G'.committee ∧ o = o' ∧ G.title = G'.title ∧ G.rho = G'.rho ∧ G.t = G'.t) ∨
    parts G o ≠ parts G' o' ∧ O.hash (purpose "holds") (parts G o) = O.hash (purpose "holds") (parts G' o')) ∧
  ∀ (ε ω : Type) K (E : Engine ε ω) y S,
    (∀ expand R (p : Party (Making ε ω)), (Party.round O (making O expand K E R) (some p) y).1 = .ok (.done S) →
      (∃ G, p.state.phase = .stored G (some S)) ∧ ∃ x, p.ch.receive O p.waiting y = .ok x) ∧
    ∀ p : Party Joining, (Party.round O (joining O K E) (some p) y).1 = .ok (.done S) →
      p.state.phase = .stored S ∧ ∃ x, p.ch.receive O p.waiting y = .ok x
/-- The state, and each batch that it holds, have this key file. -/
def Batching.Keeps {ε ω : Type} (file : Bytes) (s : Batching ε ω) : Prop := s.keyFile = file ∧ (∀ b ∈ s.ready, b.keyFile = file) ∧
  match s.phase with | .commit _ b | .open _ _ b => b.keyFile = file | _ => True
/-- The tests pass where they should. A batch starts with the key file and at the index of its share, and its steps keep the file, the
place and the parties up to the ready batch. On this file and a framed message, or at a signer with the mark for this file and index, the
call is the plain start. -/
def Admits : Prop := ∀ O : Calls,
  (∀ (ε ω : Type) ready id (S : Share) y fresh (p : Party (Batching ε ω)) z, Batching.party O ready id S y fresh = .ok (p, z) →
    p.state.Keeps (S.file O) ∧ p.ch.parties.signers.getD p.ch.place 0 = S.index) ∧
  (∀ (ch ch' : Chan) r y l, ch.receive O r y = .ok (l, ch') → ch'.place = ch.place ∧ ch'.parties = ch.parties) ∧
  (∀ (ε ω : Type) (E : Engine ε ω) run ch ch' s s' l nx file, (batching O E run).step ch s l = .ok (nx, ch', s') → s.Keeps file →
    s'.Keeps file ∧ ch' = ch ∧ (nx = .done → ∃ b ∈ s'.ready, b.keyFile = file ∧ b.ch.place = ch.place ∧ b.ch.parties = ch.parties)) ∧
  ∀ (b : Batch) y, (∀ m, Framed m → b.sign O b.keyFile y m = b.start O y m) ∧ ∀ S : Share, b.ch.party → b.keyFile = S.file O →
    b.ch.parties.signers.getD b.ch.place 0 = S.index → b.signKeyFile O (S.mark O) y = b.start O y b.keyFile
/-- **Controls.** Framed are the forms of Algorithms 2 and 4 of FIPS 204, on five hashes. A digest of SHA-512 is framed. A digest of
SHA-256, one of the wrong length, a context that overruns the message and the empty message are not. Key generation refuses each committee
whose order is not 0, and starts at the order 0. -/
def Frames : Prop := (∀ m : Bytes, Framed m ↔ ∃ ctx : Bytes, ctx.length ≤ 255 ∧
    ((∃ M, m = Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ M) ∨
     ∃ n d, m = Fips204.integerToBytes 1 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ Fips204.hashOid n ++ d ∧
       (n.val, d.length) ∈ [(2, 48), (3, 64), (9, 48), (10, 64), (12, 64)])) ∧
  let named (i : Fin 256) (n : ℕ) : Bytes := [1, 0, 6, 9, 96, 134, 72, 1, 101, 3, 4, 2, i] ++ List.replicate n 0
  Framed (named 3 64) ∧ ¬ Framed (named 1 32) ∧ ¬ Framed (named 3 65) ∧ ¬ Framed [0, 1] ∧ ¬ Framed [] ∧
  ∀ (ε ω : Type) O id (com : Com) fresh, (com.order ≠ le 8 0 → ∀ ready y,
    keygenParty (ε := ε) (ω := ω) O ready id com y fresh = .error .Task ∧ keygenCoordinator (ε := ε) (ω := ω) O com = .error .Task) ∧
    (com.order = le 8 0 → id.pub ∈ com.indices.map com.key → (∃ x, keygenCoordinator (ε := ε) (ω := ω) O com = .ok x) ∧
      ∃ x, keygenParty (ε := ε) (ω := ω) O (fun _ => True) id com (encode (com.job O).parts) fresh = .ok x)
end Refine.MoulinUnaided.Wire
