import Refine.GyreHelpedBatch.Statement.Play.Lifted
import Refine.GyreHelped.Statement.Oracle
import GyreHelped.Engine.Statement.Draws
/-! # The reduction under one random function: signers, calls of the function, and the claims

A forger of `Hashed.game` gives a forger of `Engine.game` at the cost `liftCost` (`Lifts`), so the model's bound carries over
(`Unforgeable`). The reduction passes a call of the function on to the model's coin hash or `G` if the digests that it has seen show
what the input hashes. Its searches over these digests (`unwind`, `Locks`) and `read` stand for parsing, and `trail` replays
the plan of a batch on public values at each call whose digest unwinds. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open MeasureTheory Common.Regularity
open scoped BigOperators ENNReal
variable {c : Scene} (key : Keys c)

section Signer
variable (i : Fin c.N) (r : Run c.p) (z : Holder c) (k : Notes c)
def Notes.put (z : Holder c) : Notes c := { k with toBook := k.toBook.put i r z }
/-- A take, as `Play.take`. It reads no MAC that an honest sender has not made. -/
def take (b : Bytes) : Steps c (Except Abort Bytes × Notes c) :=
  let P := c.setting r 0
  match read (takeBytes c.k) b with
  | none => pure (.error .Malformed, k)
  | some ⟨(q, rid, shown, given), _⟩ => if ¬ (q.Rules P ∧ i ∈ q.S P) then pure (.error .Rule, k) else
    match read (shownBytes (g := q.groups.length) (k := c.k)) shown with
    | none => pure (.error .Malformed, k)
    | some lane =>
      let S : List (Fin c.N) := q.S P
      let A : List (Fin c.M) := q.A P
      let nonce := q.nonces.getD (S.idxOf i) []
      if nonce ∉ z.live then pure (.error .Nonce, k) else do
        let input := [ofFn (dig r), rid, q.bytes, shown]
        let (l, k') ← hashed k (label "label", input)
        let pair (a : Fin c.M) := ofFn (key r (.inr i) (.inl a))
        let struck := { z with live := z.live.erase nonce }
        let refuse : Steps c (Except Abort Bytes × Notes c) := do
          let _ ← play (.accept i ⟨⟨r, 0, 0⟩, k.request r q, []⟩ 0)
          pure (.error .Echo, k'.put i r struck)
        match (k.labels.find? (·.1 = input)).filter fun x => ∀ a ∈ A, a ∉ c.Ch → (a, x) ∈ k.spoken with
        | none => refuse
        | some x => do
          let T ← fetch r ((q.groups.flatMap fun g => (A.filter (· ∈ c.Ch)).map fun a => (maskAt (pair a) a i l g, false)) ++
            A.map fun a => (macAt (pair a) a i l, decide (a ∉ c.Ch)))
          if given ≠ xorAll (A.map fun a => GyreHelped.mac (oraclesOf T) (pair a) a i l) then refuse else do
            let new := (List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
              (((l, .ofNat _ q.groups[p].val, .ofNat _ s.val), S, .held) : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)
            let _ ← play (.accept i x.2 fun g a => Share.of S (GyreHelped.masks (oraclesOf T) (pair a) a i l g))
            pure (.ok (le 8 new.length), { k'.put i r { struck with held := z.held ++ new.reverse } with taken := k.taken ++ [(i, r, l, x.2)] })
/-- The model's attempt that a name stands for at this signer. -/
def Notes.attempt (n : GyreHelped.Name) : Option (Engine.Name c.p) :=
  (k.taken.find? fun x => x.1 = i ∧ x.2.1 = r ∧ x.2.2.1 = n.1).bind fun x =>
    if h : n.2.2.val < c.k then some (x.2.2.2, n.2.1.val, ⟨_, h⟩) else none
/-- The digest after a message and the replies so far, the newest first. -/
def linked (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Steps c (Bytes × Notes c)
  | [] => do let (d, k') ← hashed k (firstInp n msg); pure (ofFn d, k')
  | x :: l => do let (d, k') ← linked n msg l; let (d', k'') ← hashed k' (nextInp d x); pure (ofFn d', k'')
/-- A round on an attempt at the due stage: the digest, the model's message, and the pad toward corrupt signers. -/
def forward (n : GyreHelped.Name) (S : List (Fin c.N)) (msg : Bytes) (replies : List (List Fq)) (mv : Move c.p lock)
    (held : List (GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)) (out : mv.Reply → (ℕ → Fq) → Except Abort Bytes)
    (goes : mv.Reply → Bool) : Steps c (Except Abort Bytes × Notes c) := do
  let v ← play mv
  if goes v then do
    let (d, k') ← linked k n msg replies
    let T ← fetch r ((S.filter (· ∈ c.Cs)).map fun a => (.val (padInp (ofFn (key r (.inr i) (.inr a))) i a d), false))
    pure (out v (padOut (oraclesOf T) key i r S d), k'.put i r { z with held := held })
  else pure (.error .Failed, k.put i r { z with held := held })
def round1 (msg b : Bytes) : Steps c (Except Abort Bytes × Notes c) := match read request1 b with
  | none => pure (.error .Malformed, k)
  | some (n, named) => if named ≠ msg then pure (.error .Message, k) else
    match z.held[z.place n]?, k.attempt i r n with
    | some (_, S, .held), some a => forward key i r z k n S msg [] (.round1 a i msg) (z.held.set (z.place n) (n, S, .first msg))
        (fun v pad => .ok (wire (ofFn (v.getD 0 + fun x : Fin 308 => pad x)))) fun _ => true
    | _, _ => pure (.error .Step, k)
def round2 (b : Bytes) : Steps c (Except Abort Bytes × Notes c) := match read request2 b with
  | none => pure (.error .Malformed, k)
  | some (n, e) => match z.held[z.place n]?, k.attempt i r n with
    | some (_, S, .first msg), some a => forward key i r z k n S msg [ofFn e] (.round2 a i e) (z.held.set (z.place n) (n, S, .second msg e))
        (fun v pad => let out : Vec 5 Fq × Vec 6 Fq := v.getD 0 + (fun x : Fin (5 * 256) => pad x, fun x : Fin (6 * 256) => pad (1280 + x))
          .ok (wire (ofFn out.1 ++ ofFn out.2))) fun _ => true
    | _, _ => pure (.error .Step, k)
def round3 (b : Bytes) : Steps c (Except Abort Bytes × Notes c) := match read request3 b with
  | none => pure (.error .Malformed, k)
  | some (n, psi, psi') => match z.held[z.place n]?, k.attempt i r n with
    | some (_, S, .second msg e), some a => forward key i r z k n S msg [ofFn psi ++ ofFn psi', ofFn e] (.round3 a i psi psi')
        (z.held.eraseIdx (z.place n)) (fun v pad => .ok (wire (Third.flat S (v.getD 0 + Third.of S pad)))) (·.isSome)
    | _, _ => pure (.error .Step, k)
end Signer

/-! ## Calls of the function -/

/-- The parts of the name of a batch and the broadcasts behind the digest `d`, by the digests seen. -/
def unwind (seen : List (Inp × Dig)) : ℕ → Bytes → Option (List Bytes × List Bytes)
  | 0, _ => none
  | f + 1, d => (seen.find? fun x => ofFn x.2 = d).bind fun x => if x.1.1 = label "batch" then some (x.1.2, []) else
      match x.1.2 with
      | [d', b] => if x.1.1 = label "common" then (unwind seen f d').map fun y => (y.1, y.2 ++ [b]) else none
      | _ => none
/-- The view at the first coin after the broadcasts `bs` that is the coin of the degree test if `last`, and another one if not. Coins on
the way count as a value off the nodes, since a digest does not hash them. -/
def trail {g : Geometry} {α : Type} (K : Plan g.κ Fq α) (last : Bool) : ℕ → List (Input g.κ) → List Bytes → Option (List (Input g.κ) × Tag)
  | 0, _, _ => none
  | f + 1, V, bs => match K.run V, bs with
    | .coin t _, _ => if bs = [] ∧ (t = .degree ↔ last) then some (V, t) else trail K last f (V ++ [.coin fun _ => 1]) bs
    | .deal .., _ => trail K last f (V ++ [.dealt]) bs
    | .take _, _ => trail K last f (V ++ [.taken]) bs
    | .echo _, _ => trail K last f (V ++ [.echoed]) bs
    | .show v _, b :: l => (readLanes g.κ v.length b).bind fun o => trail K last f (V ++ [.shown o]) l
    | .list v _, b :: l => (readLists g.M v.length b).bind fun L => trail K last f (V ++ [.listed (polysOf g.M v.length L)]) l
    | _, _ => none
/-- The model's coin at the input `x`, if the digests seen show what it hashes. The listed nonces are noted. `unwind` has fuel for one step more than the
digests seen, and `trail` for eight steps for each broadcast and eight more. The proof shows that both suffice unless two digests clash. -/
def coinAt (k : Notes c) (x : Inp) : Steps c (Option (Ext Fq) × Notes c) :=
  let d := x.2.headD []
  match unwind k.seen (k.seen.length + 1) d with
  | some ([kid, task, b], bs) => match some? fun r : Run c.p => ofFn (dig r) = kid with
    | some r => if task.length ≠ 32 ∨ b.length ≠ 64 * c.M then pure (none, k) else
      let k' := k.list (listing c.M task b)
      let rid : Rid c.p := ⟨r, c.size (fix 32 task), fun a => k'.helperNo (fix 32 task) a (chunks c.M b a)⟩
      let K := signOn (p := c.p) (S := Fq) 0 rid.task 0 0 0
      let coin (y : List (Input c.k) × Tag) := play (.coin (.inl (rid, Input.hashed y.1), y.2))
      match trail (g := c.g) K false (8 * bs.length + 8) [] bs, trail (g := c.g) K true (8 * bs.length + 8) [] bs with
      | some y, last => if x = coinInput ⟨.running, [], d, y.1, [], [], 0⟩ y.2 then (fun v => (some v, k')) <$> coin y else
        match last with
        | some y' => if x.1 ≠ label "degree" then pure (none, k) else do
          if x.2 = [d, three (ofFn (← coin y))] then (fun v => (some v, k')) <$> coin y' else pure (none, k')
        | none => pure (none, k)
      | none, _ => pure (none, k)
    | none => pure (none, k)
  | _ => pure (none, k)
/-- The input `x` of `G` hashes, by the digests seen, the values `y` of an attempt that its signer has taken. -/
def Locks (k : Notes c) (x : Inp) (y : GIn c.p lock) : Prop :=
  let at' (z : Inp) : Option Bytes := (k.seen.find? (·.1 = z)).map fun w => ofFn w.2
  ∃ r n, k.attempt y.2.1 r n = some y.1.1 ∧ y.1.1.2.1 ∈ y.1.1.1.req.groups ∧ ∃ d₁ ∈ at' (firstInp n y.1.2.1), ∃ d₂ ∈ at' (nextInp d₁ (ofFn y.1.2.2.1)),
    ∃ d₃ ∈ at' (nextInp d₂ (ofFn y.1.2.2.2.1 ++ ofFn y.1.2.2.2.2)), x = lockInp d₃ y.2.1 y.2.2
/-- A stream with its first values replaced. -/
def lead {n : ℕ} (v : Fin n → Fq) (s : Stream) : Stream := fun i => if h : i.val < n then v ⟨i, h⟩ else s i
def query (k : Notes c) : (z : Point) → Steps c (z.V × Notes c)
  | .dig x => hashed k x
  | .mac x => (·, k) <$> look (.mac x)
  | .val x => match some? fun y => x ∉ k.asked ∧ Locks k x y with
    | some y => do let v ← play (.oracle y); (fun s => (lead v s, k)) <$> look (.val x)
    | none => do
      let (v, k') ← coinAt k x
      (fun s => v.elim (s, { k' with asked := x :: k'.asked }) fun v => (lead v s, k')) <$> look (.val x)

/-! ## All requests -/

def toParty {α : Type} (k : Notes c) (x : Option α) (fits : Prop) (room : α → Prop) (f : α → Steps c (Except Abort Bytes × Notes c)) :
    Steps c (Except Abort Bytes × Notes c) := match x with
  | some x => if ¬ fits then pure (.error .Malformed, k) else if room x then f x else pure (.error .Step, k)
  | none => pure (.error .Step, k)
def shim : (q : Query c) → Notes c → Steps c (q.Reply × Notes c)
  | .inr z, k => query k z
  | .inl ⟨.model mv, _⟩, k => (fun y => (y.1, { k with toBook := y.2.2 })) <$> moves (Play.shim blank key (.model mv) k.toBook)
  | .inl ⟨.start j r t, _⟩, k => if 2 ^ 255 ≤ k.helpers then pure (none, k) else do
    match ← play (.start j r (c.size t)) with
    | some n => do
      let ν ← keep r (.dig (label "nonce", [ofFn (key r (.inl j) (.inl j)), le 4 j, ofFn (c.seed (.inl n)), ofFn t]))
      let e : Entry c := ⟨j, r, c.size t, 0, .new _, [], [], n, t⟩
      pure (some n, { k with procs := update k.procs n (some e), helpers := k.helpers + 1, made := k.made ++ [(ofFn ν, n)] })
    | none => pure (none, k)
  | .inl ⟨.enrol i r, _⟩, k => if 2 ^ 255 ≤ k.helpers then pure (false, k) else
      (fun y => (y.1, { k with toBook := y.2.2, helpers := if y.1 ∧ c.shared then k.helpers + 1 else k.helpers })) <$>
        moves (Play.shim blank key (.enrol i r) k.toBook)
  | .inl ⟨.round n b, _⟩, k => toParty k (k.procs n) (Small b) (fun _ => True) fun e =>
      round key n e k (((k.made.find? (·.2 = n)).map (·.1)).getD []) b
  | .inl ⟨.handOff n b, _⟩, k => toParty k (k.procs n) (Small b) (fun _ => True) fun e => handOff key n e k b
  | .inl ⟨.nonce i r, _⟩, k => toParty k (k.signers i r) True (fun z => Small z.live ∧ z.issued + 1 < 2 ^ 64 ∧ k.nonces < 2 ^ 255) fun z => do
      let _ ← play (.nonce i)
      let ν ← keep r (.dig (label "signer-nonce", [ofFn (key r (.inr i) (.inr i)), le 4 i, ofFn (c.seed (.inr k.nonces)), le 8 z.issued]))
      pure (.ok (ofFn ν), { k.put i r { z with live := z.live ++ [ofFn ν], issued := z.issued + 1 } with
        nonces := k.nonces + 1, given := k.given ++ [(ofFn ν, i, r, k.nonces)] })
  | .inl ⟨.take i r b, _⟩, k => toParty k (k.signers i r) (Small b) (fun z => Small z.held) fun z => take key i r z k b
  | .inl ⟨.round1 i r msg b, _⟩, k => toParty k (k.signers i r) (Small msg ∧ Small b) (fun _ => True) fun z => round1 key i r z k msg b
  | .inl ⟨.round2 i r b, _⟩, k => toParty k (k.signers i r) (Small b) (fun _ => True) fun z => round2 key i r z k b
  | .inl ⟨.round3 i r b, _⟩, k => toParty k (k.signers i r) (Small b) (fun _ => True) fun z => round3 key i r z k b
def Point.law : (z : Point) → PMF z.V | .dig _ => unif _ | .mac _ => unif _ | .val _ => unif _
def Own.law : (x : Point ⊕ Run c.p × Point) → PMF (Own c x) | .inl z => z.law | .inr x => x.2.law
/-- **The reduction.** It runs the forger once, with zero for each hidden key, and decodes its signature. -/
def toModel (named : Keys c) (B : Forger c) : Adversary c.p lock := do
  let ((r, m, sig), _) ← aside Own.law (B.serve (shim (keysOf named 0)) ⟨.empty, 0, 0, [], [], [], [], [], []⟩)
  let (ct, z, h) := Fips204.sigDecode Fips204.ml65 sig
  pure (r, m, Fips204.toSig ct z (h.getD (.replicate _ (.replicate _ false))))

/-- The forger's counts: calls of the function, coins of key generation, batches and key generations of the least honest helper, new
signers, and the requests to the crate's parties (all but calls of the function and moves of key generation). -/
structure Bounds (B : Forger c) (Q Qc Qb Rk E a : ℕ) : Prop where
  hash : B.Calls Sum.isRight Q
  coin : B.Calls (fun | .inl ⟨.model ⟨.coin _, _⟩, _⟩ => true | _ => false) Qc
  start : B.Calls (fun | .inl ⟨.start j .., _⟩ => decide (j ∈ c.p.first) | _ => false) Qb
  keygen : B.Calls (fun | .inl ⟨.model ⟨.keygen (.inl j) _, _⟩, _⟩ => decide (j ∈ c.p.first) | _ => false) Rk
  enrol : B.Calls (fun | .inl ⟨.enrol .., _⟩ => true | _ => false) E
  code : B.Calls (fun | .inl ⟨.model _, _⟩ | .inr _ => false | _ => true) a
/-- The cost of the step: a guess of a hidden key, a forged MAC, a digest or nonce that meets another or a
string named before, and a seed that meets an earlier call of `G`. `runs` is the scene's cap on the names of runs, not the number of
runs played, so the first term says nothing from `Q runs = 2^256` on. At `Q = 2^128`, `a = 2^64` and a cap of `2^32` the terms are
`2^-96`, `2^-192`, `2^-245` and `2^-125`. -/
def liftCost (runs Q a : ℕ) : ℝ := Q * runs / 2 ^ 256 + a / 2 ^ 256 + (Q + 3 * a) * (2 ^ 11 * (Q + a)) / 2 ^ 512 + Q / q ^ 11
/-- **The game under one random function reduces to the model's game.** -/
def Lifts : Prop := Wide → ∀ (c : Scene) (named : Keys c) (B : Forger c) count n Q Qc Qb Rk E a, Bounds B Q Qc Qb Rk E a →
  chance (game named count n B) ≤ W.Pr (Engine.game H GyreHelped.expand slots count n (toModel named B)) + liftCost c.runs Q a ∧
  Bounded (toModel named B) (Qc + 2 * Q + a) Q (Qb + E) Rk
/-- **Unforgeability under one random function**: the bound of `Play.Unforgeable` and the cost of the step. -/
def Unforgeable : Prop := Wide → ∀ (c : Scene) (named : Keys c) (B : Forger c) (count n Q Qc Qb Rk E a L : ℕ),
  Bounds B Q Qc Qb Rk E a → 6 ≤ L →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (toModel named B)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  chance (game named count n B) ≤ ∑ g ∈ range count, (W.euf65 true L (prep.toStock H x L (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x L (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * Q / q ^ 11) + luck c.p (Qc + 2 * Q + a) (Qb + E) Rk + liftCost c.runs Q a
/-- **What the solvers cost**, as in `Play.Costs`. The reduction reads one point for each call of the function and at most `2^21` for
each other request, and a point costs at most a stream of `2^30` values. At `Q = 2^128` and `a = 2^64` these draws come to under `2^163`
bits. The draws of the layers above the simulator are not counted. -/
def Costs : Prop := ∀ (c : Scene) (named : Keys c) (B : Forger c) Q Qc Qb Rk E a, Bounds B Q Qc Qb Rk E a → ∀ n g pk,
  let x := GyreHelped.expand
  (∀ d w s r, Lazy.Draws B d → B.Calls (Sum.elim (·.1.works) fun _ => false) w → B.Calls (Sum.elim (·.1.starts) fun _ => false) s →
    B.Calls (Sum.elim (·.1.keys) fun _ => false) r → Lazy.Draws (Lazy.toBare H x slots g n (toModel named B) pk)
      (d + 23 * 2 ^ 30 * (Q + 2 ^ 21 * a) + 23 * (s * Lazy.batchSize c.M + r * Lazy.runSize c.M c.N) + 368 * (Qc + 2 * Q + a) +
        5 * w * Lazy.perMove c.M c.N slots.d)) ∧
  ∀ L, (prep.toStock H x L (Online.toWrapped H x (Layer.toOnline H x c.T
      (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (toModel named B))))) pk).Calls Sum.isRight n
end Refine.GyreHelpedBatch.Play.Hashed
