import Refine.GyreHelpedBatch.Statement.Play.Reduction
import GyreHelped.Engine.Statement.Draws
/-! # The engine's game, played with the translated calls

Honest helpers, senders and signers are values of the crate: `Helper` on `Many<Attempts>`, `Sender` and `Signer`. The forger is the
coordinator and the corrupt parties. It starts them and sends their calls any bytes. A forger of this game gives a forger of
`Engine.game` that wins as often (`Carries`), so the model's bound carries over (`Unforgeable`).

The game keeps a *record*, a state of the model's game, which names what digests hash and holds the keys. Each request moves it as
`shim` says. The forger sees the crate's replies, and wins if the crate answers where `shim` refuses or the other way round.
So a message counts as signed only where the crate's signers answered round 1 on it.

What is ideal or absent, as in the model:
- Key generation is the model's own, with ideal links, and the forger makes its moves. No call of `keygen` or `links` occurs. The
  parties get their keys from its result, with one level. Corruption is static.
- Streams between honest parties are uniform and hidden: those of dealings come from the model's table, and those of hand-offs and
  pads are drawn when first read. The seed of a lock is fresh. A call reads an ideal value only at its own slot (label, key, name
  and digest), and elsewhere any fixed functions `O`, which the forger knows, as it knows all pair keys and private seeds.
- MACs cannot be forged. An echo passes only if each honest helper has made it on the same view of the same batch, and a take only
  if each honest sender has sent that hand-off. At the slot of an honest author that did not make a MAC, the call finds another value than the one given (`alt`).
- Digests are the values that they hash (`Named` for batches and `GyreHelped.Links` for labels and rounds show what they cover).
  Coins and `G` are random oracles on these values, which the forger calls classically. A helper's nonce is the number of its process
  with its task name, a signer's the number of the model's nonce, `kid` the number of the run, and a label the number of the
  hand-off. A take is read as the first hand-off with its bytes.
- So the bound has no term for ML-KEM, a forged MAC, a clash of digests or nonces, or a guess of a key or a seed.
- The forger names the task of each helper, and a name stands for one number of groups. The claims hold whether or not a name
  repeats. Each helper and each nonce of a signer gets a new seed, and each party the public value of its own key. No party is
  copied or restored, a batch has one sender, a holder one signer for each run, and `close`, `forget_nonce` and `resume` do not
  occur. The coordinator's calls (`relay`, `collect` and those of `finish`) are the forger's to make.
- The caller of a helper is written here from the inner calls. Statement/Prepare shows that `Preparer` makes the same helper, up to
  70 groups, and the same sender. Above 70 it makes none, and the game's helper sends its nonce and then refuses. The game is not stated
  again on it.
- On a key whose `ρ` ExpandA refuses, which the crate's key generation does not give out, the record answers in the crate's place
  and no forgery counts.
- Words have 64 bits, messages are shorter than `2^32` bytes, there are at most `2^255` helpers and nonces, and fewer than `2^32` hand-offs, and live nonces and attempts
  at a signer. At a signer's count `2^64 - 1` the game refuses a nonce in the crate's place, so the crate's own refusal is not played. The term of ExpandA has no bound in Lean at SHAKE128. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Common.Regularity
open scoped BigOperators ENNReal
variable {c : Scene} (O : Oracles) (key : Keys c)

/-! ## Ideal values -/

/-- The private oracles of the model, with one value for each pair of holders in place of the pads of a digest. -/
abbrev Raw : Oracle c.p lock → Type
  | .pad1 _ => Pairs c.N (Fin 308 → Fq)
  | .pad2 _ => Pairs c.N (Vec 5 Fq × Vec 6 Fq)
  | .pad3 _ => Pairs c.N (Third c.N)
  | x => x.Reply
def Raw.law : (x : Oracle c.p lock) → PMF (Raw x)
  | .pad1 _ => unif _ | .pad2 _ => unif _ | .pad3 _ => unif _ | .coin _ => unif _ | .g _ => unif _ | .stream .. => unif _
/-- The pad of each holder in `P`: the values of its pairs, added toward higher numbers and subtracted toward lower ones. -/
def sums {Γ : Type} [AddCommGroup Γ] (P : Finset (Fin c.N)) (u : Pairs c.N Γ) : Fin c.N → Γ := fun j =>
  if j ∈ P then (∑ i ∈ P, if j < i then u j i else 0) - ∑ i ∈ P, if i < j then u i j else 0 else 0
/-- What the model's oracles answer. -/
def cook : (x : Oracle c.p lock) → Raw x → x.Reply
  | .pad1 d, u => sums (d.1.1.req.signers \ c.Cs) u
  | .pad2 d, u => sums (d.1.1.req.signers \ c.Cs) u
  | .pad3 d, u => sums (d.1.1.req.signers \ c.Cs) u
  | .coin _, v => v | .g _, v => v | .stream .., v => v
/-- Programs that call the private oracles. -/
abbrev Run' (c : Scene) := Prog (W.Q ⊕ Oracle c.p lock) (Two W.R Raw)
def raw (x : Oracle c.p lock) : Run' c (Raw x) := call (R := Two W.R Raw) (.inr x)
def lift : (x : W.Q ⊕ Oracle c.p lock) → Run' c (Two W.R Oracle.Reply x)
  | .inl y => call (R := Two W.R Raw) (.inl y)
  | .inr x => cook x <$> raw x
/-- The model's host, whose signer takes `g` for its seed in round 3. -/
def answerAt (g : F11) (ω : Table c.p lock) : (mv : Move c.p lock) → Engine.State c.p lock →
    Act c.p lock W.Q W.R (mv.Reply × Engine.State c.p lock)
  | .round3 a j psi psi', s => match s.took a j, a.pub, s.msg1 a j, s.e2 a j, holderKey GyreHelped.expand slots ω s j a.1.rid.run with
    | some named, some (false, d), some msg, some e, some (sk, rho, t) => if s.v3 a j = none then do
        let mu ← digest (fun x => (pure (H x) : Act c.p lock W.Q W.R Common.Out)) (PK.of (rho, GyreHelped.expand rho) t) msg
        let w1 := Layer.highOfPacked d e
        let ch := Wrapped.chal H mu w1
        let s := { s with v3 := update s.v3 a (update (s.v3 a) j (some (psi, psi'))) }
        if Passes d t ch (w1, psi, psi') then do
          let mask ← ask (.g ((a, msg, e, psi, psi'), j, g))
          let pads ← ask (.pad3 (a, msg, e, psi, psi'))
          let sh ← shareOf a j named
          pure (some ((sh.2.2.2.1 + mask, Layer.lockOf lock a.1.req.signers j sh sk (ω.key a.1.rid.run j) g ch t
            (lock.pack (e, psi, psi'))) + pads j), s)
        else pure (none, s)
      else pure (none, s)
    | _, _, _, _, _ => pure (none, s)
  | mv, s => answer H GyreHelped.expand slots ω mv s

/-- The oracles with another digest, or another stream, at one input. -/
def setDigest (O : Oracles) (x : Inp) (v : Dig) : Oracles := { O with digest := fun l p => if (l, p) = x then v else O.digest l p }
def setValues (O : Oracles) (x : Inp × (ℕ → Fq)) : Oracles := { O with values := fun l p => if (l, p) = x.1 then x.2 else O.values l p }
/-- The oracles under which the MAC at one input differs from the given one. -/
def setMac (c : Scene) (O : Oracles) (x : Inp × Bytes) : Oracles :=
  { O with short := fun l p => if (l, p) = x.1 then fix 32 (c.alt x.2) else O.short l p }
/-- The streams of both takes between helper `e.j` and each honest helper, from the table. -/
def dealt (ω : Table c.p lock) (e : Entry c) : List (Inp × (ℕ → Fq)) :=
  (List.range 2).flatMap fun t => (List.range 3).flatMap fun u => ((List.finRange c.M).filter (· ∉ c.Ch)).flatMap fun b =>
    [(e.j, b), (b, e.j)].map fun x => ((label "deal", [ofFn (key e.r (.inl e.j) (.inl b)), e.y.rid, [.ofNat 256 (t + 1), .ofNat 256 u],
      le 4 x.1, le 4 x.2]), fun i => ω.streams e.r (.inl (e.t, e.ns)) t (.inl x.1) (.inl x.2) (Nat.pair u i))
/-- The oracles during one call, of the signer `who` if it is a round: ideal values at the slots that the hint names, and `O` elsewhere. -/
def ideal (ω : Table c.p lock) (g : F11) (who : Option (Fin c.N × Run c.p)) : Hint c → Run' c Oracles :=
  let padded (d : Bytes) (u : Pairs c.N (List Fq)) (g : F11) (G : Fin 640 → Fq) : Oracles :=
    who.elim O fun x => during O c.Cs x.1 (fun a => ofFn (key x.2 (.inr x.1) (.inr a))) d u g G
  fun
  | .skip | .plain => pure O
  | .refused x l forged => pure (forged.toList.foldl (setMac c) (setDigest O (label "label", x) l))
  | .helper n e coin forged =>
    let O₁ := setDigest O (label "nonce", [ofFn (key e.r (.inl e.j) (.inl e.j)), le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2])
      (nonceAt n e.given.2)
    let O₂ := (dealt key ω e ++ coin.toList.map fun x => (x.1, fun k => (ofFn x.2).getD k 0)).foldl setValues O₁
    pure (forged.foldl (setMac c) O₂)
  | .nonce x m => pure (setDigest O x (dig m))
  | .masks l e S slots => do
    let u ← slots.mapM fun x => (fun v : Share c.N => ((label "hand-off", [x.1, le 4 x.2.2.1, le 4 x.2.2.2, ofFn (dig l), le 4 x.2.1.val]),
      fun k => (v.flat S).getD k 0)) <$> raw (.stream e.2 x.2.1.val x.2.2.1 x.2.2.2)
    pure (u.foldl setValues (setDigest O (label "label", e.1) (dig l)))
  | .pad1 d x => (fun u => padded d (fun a b => ofFn (u a b)) 0 0) <$> raw (.pad1 x)
  | .pad2 d x => (fun u => padded d (fun a b => ofFn (u a b).1 ++ ofFn (u a b).2) 0 0) <$> raw (.pad2 x)
  | .pad3 d S x => do
    let G ← who.elim (pure 0) fun y => raw (.g (x, y.1, g))
    let u ← raw (.pad3 x)
    pure (padded d (fun a b => Third.flat S (u a b)) g G)
/-- The outside calls that compute the oracles `O`. No call of this game reads bytes of a stream or calls ML-KEM. -/
@[reducible] def calls (O : Oracles) : Streams where
  toExt := O.ext
  Stream := ℕ → Fq
  hash_stream l p := ok (O.values (bytes l.val) (parts p.val))
  hash_uniform s := ok (⟨BitVec.ofNat _ (s 0).val⟩, fun n => s (n + 1))
  hash_squeeze _ _ := fail .panic
  kem_key _ := fail .panic
  encapsulate _ _ := fail .panic
  decapsulate _ _ := fail .panic

/-! ## The crate's parties -/

abbrev Batch := shows.Many circuit.Attempts
abbrev program [Streams] : shows.Program Batch := shows.Many.Insts.Gyre_helpedShowsProgram circuit.Attempts.Insts.Gyre_helpedShowsProgram
/-- A helper as its caller holds it: the public value, its key, the geometry, the batch, and the sender once it is made. -/
structure Node where
  (pub : gyre_helped.key.Public) (sk : gyre_helped.key.HelperKey) (geo : pack.Geometry) (helper : engine.Helper Batch) (sender : Option hand_off.Sender)
/-- The helpers by number, and the signers with their public values. -/
structure Code (c : Scene) where
  (procs : ℕ → Option Node) (signers : Fin c.N → Run c.p → Option (gyre_helped.key.Public × sign.Signer))
def need {α : Type} : Option α → Result α | some x => ok x | none => fail .panic
def vecOf {α : Type} (l : List α) : Result (alloc.vec.Vec α) := if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic
/-- The caller makes a helper for `B` groups, with a task name and a seed. -/
def begin [Streams] (pub : gyre_helped.key.Public) (sk : gyre_helped.key.HelperKey) (B : ℕ) (task seed : Fin 32 → Fin 256) : Result Node := do
  let geo ← pack.Geometry.new pub.helpers pub.corrupt pub.lanes >>= need
  let row ← geo.to_points.index_usize sk.me
  let view ← shows.View.of row
  let a ← circuit.Attempts.for_key view pub
  let parts ← vecOf (List.replicate B a)
  let batch ← shows.Many.of circuit.Attempts.Insts.Gyre_helpedShowsProgram parts
  let x ← engine.Helper.new program geo sk.me sk.peers pub.kid (arr 32#usize task) (arr 32#usize seed) batch
  ok ⟨pub, sk, geo, x, none⟩
/-- The caller makes the sender of a batch, once, from what the helper gives out, if it gives anything out. -/
def Node.sends [Streams] (x : Node) : Result (Option hand_off.Sender) := match x.sender with
  | some s => ok (some s)
  | none => do
    let (batch, _) ← x.helper.program_mut program
    match batch with
    | none => ok none
    | some batch => do
      let groups ← batch.parts.val.mapM (fun a => Prod.fst <$> a.ready) >>= vecOf
      let kid ← engine.Helper.impl.kid program x.helper
      let rid ← engine.Helper.impl.rid program x.helper
      let shape ← engine.Helper.impl.shape program x.helper
      let s ← hand_off.Sender.new x.pub x.sk kid rid shape groups >>= need
      ok (some s)
/-- A reply of the crate in bytes. -/
def sent {α : Type} (f : α → Bytes) : core.result.Result α Abort → Except Abort Bytes
  | .Ok v => .ok (f v)
  | .Err e => .error e
/-- The call of the crate for a request, on the record `s`: its reply, if it gives one, and the parties after it. A party is made from
the key that the model's key generation left it. On a key whose `ρ` ExpandA refuses there is no party. -/
def act [Streams] (ω : Table c.p lock) (s : Engine.State c.p lock) (h : Hint c) :
    (a : Ask c) → Code c → Result (Option a.Reply × Code c) :=
  let signs (i r) (x : Code c) (f : gyre_helped.key.Public → sign.Signer → Result (Except Abort Bytes × sign.Signer)) :
      Result (Option (Except Abort Bytes) × Code c) := match x.signers i r with
    | some (pub, y) => do
      let (v, y') ← f pub y
      ok (some v, { x with signers := update x.signers i (update (x.signers i) r (some (pub, y'))) })
    | none => ok (none, x)
  let out (v : core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer) := (sent (bytes ·.val) v.1, v.2)
  fun
  | .model _, x => ok (none, x)
  | .start j r t, x => match h, helperKey GyreHelped.expand slots ω s j r with
    | .helper n .., some o => match some? (IsPublic · (c.setting r (o.rho, o.t))) with
      | some pub => do
        let sk ← need (some? (IsHelperKey · (P := c.setting r (o.rho, o.t)) ⟨j, fun i e => slots.elt (o.levels c.l i e),
          fun i => ofFn (key r (.inl j) (.inr i)), fun a => ofFn (key r (.inl j) (.inl a))⟩))
        let y ← begin pub sk (c.size t) t (c.seed (.inl n))
        ok (none, { x with procs := update x.procs n (some y) })
      | none => ok (none, x)
    | _, _ => fail .panic
  | .round n b, x => match x.procs n with
    | some y => do
      let (v, y') ← need (slice? b) >>= y.helper.round program y.geo
      ok (some (sent (bytes ·.val) v), { x with procs := update x.procs n (some { y with helper := y' }) })
    | none => ok (none, x)
  | .handOff n b, x => match x.procs n with
    | some y => do
      let z ← y.sends
      match z with
      | none => ok (some (.error .Step), x)
      | some z => do
        let (v, y') ← need (slice? b) >>= z.hand_off y.pub
        ok (some (sent (bytes ·.val) v), { x with procs := update x.procs n (some { y with sender := some y' }) })
    | none => ok (none, x)
  | .enrol i r, x => do
    let (share, pk) ← need (holderKey GyreHelped.expand slots ω s i r)
    match some? (IsPublic · (c.setting r pk)) with
    | some pub => do
      let sk ← need (some? fun sk => ∃ y : HolderKey (c.setting r pk), IsHolderKey sk y ∧ y.me = i ∧ y.share = share ∧ y.K = ω.key r i ∧
        y.holder = (fun a => ofFn (key r (.inr i) (.inr a))) ∧ y.helper = fun a => ofFn (key r (.inr i) (.inl a)))
      let y ← sign.Signer.new sk
      ok (none, { x with signers := update x.signers i (update (x.signers i) r (some (pub, y))) })
    | none => ok (none, x)
  | .nonce i r, x => match h with
    | .nonce _ m => signs i r x fun _ y => do let (v, y') ← y.nonce (arr 32#usize (c.seed (.inr m))); ok (sent (bytes ·.val) v, y')
    | _ => fail .panic
  | .take i r b, x => signs i r x fun pub y => do
      let (v, y') ← need (slice? b) >>= y.take pub; ok (sent (le 8 ·.val) v, y')
  | .round1 i r msg b, x => signs i r x fun pub y => do
      let m ← need (slice? msg)
      out <$> (need (slice? b) >>= y.round1 pub m)
  | .round2 i r b, x => signs i r x fun pub y => out <$> (need (slice? b) >>= y.round2 pub)
  | .round3 i r b, x => signs i r x fun pub y => out <$> (need (slice? b) >>= y.round3 pub)

/-! ## The game -/

/-- The state: the book, the model's record, the crate's parties, and whether a call failed. -/
structure State (c : Scene) where (book : Book c) (record : Engine.State c.p lock) (code : Code c) (failed : Prop)
/-- Whether a reply answers or refuses. -/
def Ask.answers : (a : Ask c) → a.Reply → Bool
  | .model _, _ | .start .., _ | .enrol .., _ => true
  | .round .., v | .handOff .., v | .nonce .., v | .take .., v | .round1 .., v | .round2 .., v | .round3 .., v => v.isOk
/-- The signer whose pads a request reads. -/
def Ask.signer : Ask c → Option (Fin c.N × Run c.p)
  | .round1 i r .. | .round2 i r _ | .round3 i r _ => some (i, r)
  | _ => none
/-- One request. The record takes the moves that it names, the crate's call runs under the ideal values, and the forger gets the
crate's reply. A call fails if it does not return, or if it answers where `shim` refuses or refuses where `shim` answers. -/
def host (ω : Table c.p lock) (a : Ask c) (st : State c) : Run' c (a.Reply × State c) := do
  let g ← sample (unif F11)
  let ((v, h, book), s) ← ((shim O key a st.book).serve (answerAt g ω) st.record).via lift
  if h matches .skip then pure (v, { st with book := book, record := s }) else do
    let O' ← ideal O key ω g a.signer h
    pure <| match some? fun y => @act c key (calls O') ω s h a st.code = ok y with
      | some (some v', x) => (v', ⟨book, s, x, st.failed ∨ a.answers v' ≠ a.answers v⟩)
      | some (none, x) => (v, ⟨book, s, x, st.failed⟩)
      | none => (v, ⟨book, s, st.code, True⟩)
/-- The law of the model's table. -/
def tables (p : Setup) (L : Layer.LockField) : PMF (Table p L) := unif _
/-- **The game.** The forger wins if a call fails, or with a signature that the translated stock verifier accepts under the key of
a run that counts, on a message that is not signed under that run, within the counts of the model's game. -/
def game (count n : ℕ) (B : Forger c) : W.Prog Prop := do
  let ω ← sample (tables c.p lock)
  let ((r, m, sig), st) ← aside Raw.law (B.serve (host O key ω) ⟨.empty, .empty, ⟨fun _ => none, fun _ _ => none⟩, False⟩)
  let pk := keyOf GyreHelped.expand ω st.record r
  pure (st.failed ∨ ((∃ pub, IsPublic pub (c.setting r (pk.1.1, pk.2)) ∧ ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true) ∧ r ∈ st.record.born ∧ ¬ st.record.Signed r m ∧
    st.record.born.length ≤ count ∧ ∀ r' ∈ st.record.born, (st.record.lanes r').length ≤ n))

/-- The forger's counts: calls of the coin hash and of `G`, batches and key generations of the least honest helper, new signers,
and messages to helpers. -/
structure Bounds (B : Forger c) (Qc QG Qb Rk E R : ℕ) : Prop where
  coin : B.Calls (fun | .model ⟨.coin _, _⟩ => true | _ => false) Qc
  lock : B.Calls (fun | .model ⟨.oracle _, _⟩ => true | _ => false) QG
  start : B.Calls (fun | .start j .. => decide (j ∈ c.p.first) | _ => false) Qb
  keygen : B.Calls (fun | .model ⟨.keygen (.inl j) _, _⟩ => decide (j ∈ c.p.first) | _ => false) Rk
  enrol : B.Calls (· matches .enrol ..) E
  round : B.Calls (· matches .round ..) R
/-- **The game on the code reduces to the model's game**, with one more call of the coin hash for each message to a helper and one
more batch for each new signer. -/
def Carries : Prop := Wide → ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Forger c) count n,
  W.Pr (game O key count n B) ≤ W.Pr (Engine.game H GyreHelped.expand slots count n (toModel O key B)) ∧
  ∀ Qc QG Qb Rk E R, Bounds B Qc QG Qb Rk E R → Bounded (toModel O key B) (Qc + R) QG (Qb + E) Rk
/-- **Unforgeability of the translated helpers, senders and signers**: the bound of `Engine.Lazy.Unforgeable65`. The stock signer
of `euf65` has `t` given, `t₀` shown and ideal draws, messages are the formatted ones of `verify_internal`, `count` bounds the runs
that count and `n` the live lanes taken under each. The MLWE loss is `3 n count` terms. At `QG = Qc + R = 2^128`, `Qb + E = 2^64` and
`Rk = 2^32` the term `2 QG/q^11` is `2^-124` a run, and luck is about `2^-240`. -/
def Unforgeable : Prop := Wide → ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Forger c) (count n Qc QG Qb Rk E R L : ℕ),
  Bounds B Qc QG Qb Rk E R → 6 ≤ L →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (toModel O key B)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  W.Pr (game O key count n B) ≤ ∑ g ∈ range count, (W.euf65 true L (prep.toStock H x L (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x L (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / q ^ 11) + luck c.p (Qc + R) (Qb + E) Rk
/-- Requests other than calls of the two hashes, those that start a batch of the model, and those that start a key generation. -/
def Ask.works : Ask c → Bool | .model ⟨.coin _, _⟩ | .model ⟨.oracle _, _⟩ => false | _ => true
def Ask.starts : Ask c → Bool | .start .. | .enrol .. => true | _ => false
def Ask.keys : Ask c → Bool | .model ⟨.keygen .., _⟩ => true | _ => false
/-- **What the solvers cost.** The simulator in the bound draws a counted number of bits, free of the caps on runs and processes, and
each forger of the stock signer asks for at most `n` signatures. Steps are not counted: as written, `shim` replays a helper's plan on
its public view at each request. -/
def Costs : Prop := ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Forger c) Qc QG Qb Rk E R, Bounds B Qc QG Qb Rk E R →
  ∀ n g pk, let x := GyreHelped.expand
  (∀ d a s r, Lazy.Draws B d → B.Calls Ask.works a → B.Calls Ask.starts s → B.Calls Ask.keys r →
    Lazy.Draws (Lazy.toBare H x slots g n (toModel O key B) pk)
      (d + 23 * (s * Lazy.batchSize c.M + r * Lazy.runSize c.M c.N) + 368 * (Qc + R) + 5 * a * Lazy.perMove c.M c.N slots.d)) ∧
  ∀ L, (prep.toStock H x L (Online.toWrapped H x (Layer.toOnline H x c.T
      (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (toModel O key B))))) pk).Calls Sum.isRight n
end Refine.GyreHelpedBatch.Play
