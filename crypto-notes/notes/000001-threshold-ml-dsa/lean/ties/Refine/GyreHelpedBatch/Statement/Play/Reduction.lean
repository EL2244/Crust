import Refine.GyreHelpedBatch.Statement.Play.Names
/-! # The game on the code: from bytes to moves

`shim` reads a request in bytes with the book alone, makes the moves of the model that it names, and writes the reply from the
model's answers. It holds no secret: the kind of node at which a helper stands, the lengths, `D` and the void flags do not depend
on the helper's points, so it reads them from the plan on the public oracles `O`. The game uses it to keep its record, and the
reduction is the forger served by it. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable {c : Scene} (O : Oracles) (key : Keys c)
/-- Programs that make moves of the model. -/
abbrev Moves (c : Scene) := Prog (Move c.p lock) Move.Reply
def move (mv : Move c.p lock) : Moves c mv.Reply := call (R := Move.Reply) mv

/-! ## A helper -/
section Helper
variable (n : ℕ) (e : Entry c) (k : Book c)
/-- The node on public values. -/
def Entry.blank : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq) := e.y.node O (e.part key 0)
/-- The streams of take `t` from the helper (`out`) or to it, under its own keys. The model reads them for corrupt peers alone. -/
def Entry.named (t : ℕ) (out : Bool) : Role c.p → ℕ → Fq
  | .inl b => if out then e.y.streams O (e.part key 0) t e.j b else e.y.streams O (e.part key 0) t b e.j
  | .inr _ => 0
/-- The take of the delivered lists `v`. -/
def Entry.taken (v : Fin c.M → List Fq) : Moves c (Entry c) := do
  let _ ← move (.take (.inl n) (e.named O key e.y.got.length false) (Sum.elim v fun _ => []))
  pure { e with y := { e.y.after [.taken] with got := e.y.got ++ [v] } }
/-- The message as the answer to the node, as `Helper.hear`. An echo passes if the MACs are right and each honest helper has made
it on this view. A refused echo comes with the MACs of the honest helpers that have not made it. -/
def hear (b : Bytes) : Moves c (Except (Abort × List (Inp × Bytes)) (Entry c)) :=
  let w := e.part key 0
  let due (i : Fin c.M) : ℕ := sentCount (g := c.g) (e.y.counts.getLastD ⟨0, 0⟩) i e.j
  let echoed (len : Fin c.M → ℕ) (next : Entry c → (Fin c.M → List Fq) → Moves c (Entry c)) := match readDelivery len b with
    | some (v, t) => if (∀ i, i ≠ e.j → t i = e.y.mac O w i e.j (e.y.echoStage (e.blank O key))) ∧
          ∀ a ∉ c.Ch, (a, e.rid, e.y.view) ∈ k.echoes then
        do let _ ← move (.pass (.inl n)); .ok <$> next { e with y := e.y.after [.echoed] } v
      else pure (.error (.Echo, ((List.finRange c.M).filter fun a => a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ k.echoes).map fun a =>
        ((label "echo", [w.key a, e.y.rid, le 4 a, le 4 e.j, le 4 (e.y.echoStage (e.blank O key)), e.y.dg]), t a)))
    | none => pure (.error (.Malformed, []))
  match e.blank O key with
  | .take _ => match readDelivery due b with
    | some (v, _) => .ok <$> e.taken O key n v
    | none => pure (.error (.Malformed, []))
  | .echo (.take _) => echoed due fun e' v => e'.taken O key n v
  | .echo _ => echoed 0 fun e' _ => pure e'
  | .show v _ => match readLanes c.k v.length b with
    | some o => do
      let _ ← move (.shown (.inl n) (o.map ofFn))
      pure (.ok { e with y := { (e.y.absorb O b).after [.shown o] with pairs := e.y.pairs + (v.map (·.pairs.length)).sum } })
    | none => pure (.error (.Malformed, []))
  | .list v _ => match readLists c.M v.length b with
    | some L => if L e.j ≠ e.own then pure (.error (.Echo, []))
      else if ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (L a).getD i 0 then do
        let _ ← move (.lists (.inl n) L)
        pure (.ok { e with y := (e.y.absorb O b).after [.listed (polysOf c.M v.length L)] })
      else pure (.error (.Fit, []))
    | none => pure (.error (.Malformed, []))
  | _ => pure (.error (.Step, []))
/-- The input that a coin hashes, as in `Helper.coin`. -/
def coinInput {g : Geometry} (y : Helper g) : Tag → Inp
  | .coin i => (label "coin", [y.dg, le 4 i, three (match y.view.getLast? with
      | some (.listed ps) => ps.flatMap fun P => ofFn (toLanes g.κ P)
      | _ => [])])
  | _ => (label "degree", [y.dg, three (((y.view.filterMap fun | .coin r => some (ofFn r) | _ => none).getLast?).getD [])])
/-- A coin, which the reduction reads by one call of the coin hash. -/
def toss : Moves c (Entry c × Option (Inp × Ext Fq)) := match e.blank O key with
  | .coin t _ => do
    let _ ← move (.toss (.inl n))
    let r ← move (.coin (.inl (e.rid, Input.hashed e.y.view), t))
    pure ({ e with y := e.y.after [.coin r] }, some (coinInput e.y t, r))
  | _ => pure (e, none)
/-- What the node asks the helper to send, as `Helper.speak`, with the echo that it makes. -/
def speak : Moves c (Except Abort (Bytes × Entry c × Bool)) :=
  let w := e.part key 0
  match e.blank O key with
  | .deal r s next => if 2 ^ 28 < e.y.pairs then pure (.error .Rule) else do
    let out ← move (.deal (.inl n) (e.named O key e.y.counts.length true))
    let e' := { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨r, s⟩] } }
    match next with
    | .echo _ => do let _ ← move (.echo (.inl n)); pure (.ok (e.y.route O w (out.getD · []) (some 0), e', true))
    | _ => pure (.ok (e.y.route O w (out.getD · []) none, e', false))
  | .show .. => do let out ← move (.send (.inl n)); pure (.ok (3 :: wire (out.headD []), e, false))
  | .echo next => do
    let _ ← move (.echo (.inl n))
    pure (.ok (e.y.route O w (fun _ => []) (some (e.y.echoStage (.echo next))), e, true))
  | .list .. => do let out ← move (.send (.inl n)); pure (.ok (4 :: wire (out.headD []), { e with own := out.headD [] }, false))
  | .pass _ => pure (.ok ([], { e with y := { e.y with stage := .passed } }, false))
  | _ => pure (.error (match e.y.view.getLast? with | some (.coin _) => .Coin | some (.listed _) => .Check | _ => .Rule))
/-- One round of helper `n`, as `Helper.round`. Its nonce is its number with its task name. -/
def round (b : Bytes) : Moves c (Except Abort Bytes × Hint c × Book c) :=
  let stop (a : Abort) (coin forged) : Except Abort Bytes × Hint c × Book c :=
    (.error a, .helper n e coin forged, { k with procs := update k.procs n (some { e with y := { e.y with stage := .failed } }) })
  let send (e' : Entry c) (coin) : Moves c (Except Abort Bytes × Hint c × Book c) := do
    match ← speak O key n e' with
    | .ok (v, e'', made) => pure (.ok v, .helper n e'' coin [], { k with
        procs := update k.procs n (some e''), echoes := if made then (e.j, e''.rid, e''.y.view) :: k.echoes else k.echoes })
    | .error a => pure (stop a coin [])
  match e.y.stage with
  | .start => pure <| if b = ofFn e.given.2 then (.ok (1 :: ofFn (nonceAt n e.given.2)), .helper n e none [],
      { k with procs := update k.procs n (some { e with y := { e.y with stage := .nonces } }) }) else stop .Rule none []
  | .nonces => if b.length ≠ 64 * c.M then pure (stop .Malformed none [])
    else if (b.drop (64 * e.j)).take 64 ≠ ofFn (nonceAt n e.given.2) then pure (stop .Rule none []) else do
      let ns (a : Fin c.M) := listed e.given.2 ((b.drop (64 * a)).take 64)
      let rid := ofFn (O.digest (label "batch") [ofFn (dig e.r), ofFn e.given.2, b])
      let _ ← move (.join n ns)
      send { e with ns := ns, y := { e.y with stage := .running, rid := rid, dg := rid } } none
  | .running => do match ← hear O key n e k b with
    | .ok e' => do let x ← toss O key n e'; send x.1 x.2
    | .error a => pure (stop a.1 none a.2)
  | .passed | .failed => pure (.error .Step, .helper n e none [], k)
/-- A hand-off by the sender of a batch that has passed, as `Sender.handOff`. Its label is the number of the hand-off. -/
def handOff (b : Bytes) : Moves c (Except Abort Bytes × Hint c × Book c) :=
  let P := c.setting e.r 0
  match e.y.stage, e.blank O key, readRequest b with
  | .passed, .pass _, none => pure (.error .Malformed, .plain, k)
  | .passed, .pass o, some q =>
    if ¬ (q.Rules P ∧ e.j ∈ q.A P ∧ ∀ g ∈ q.groups, g.val < e.t.val ∧ g.val ∉ e.spent) then pure (.error .Rule, .plain, k)
    else if ¬ Small k.labels then pure (.error .Step, .skip, k) else do
      let outs := q.groups.filterMap fun g => if h : g.val < e.t.val then some (o ⟨_, h⟩) else none
      let x : Spoken c := ([ofFn (dig e.r), e.y.rid, q.bytes, outs.flatMap fun z => (readyOf z).shown],
        ⟨e.rid, requestOf e.r q, outs.map pubOf⟩)
      let labels := if x ∈ k.labels then k.labels else k.labels ++ [x]
      let l := labels.idxOf x
      let S : List (Fin c.N) := q.S P
      let pair (j : Fin c.N) := ofFn (key e.r (.inl e.j) (.inr j))
      let out ← move (.handoff n (requestOf e.r q) fun g j => Share.of S (GyreHelped.masks O (pair j) e.j j (dig l) g))
      pure (.ok (wire (out.flatMap (Share.flat S)) ++ S.flatMap fun j => GyreHelped.mac O (pair j) e.j j (dig l)),
        .masks l x S (q.groups.flatMap fun g => (S.filter (· ∉ c.Cs)).map fun j => (pair j, g, e.j, j)),
        { k with procs := update k.procs n (some { e with spent := e.spent ++ q.groups.map (·.val) }), labels := labels,
                 spoken := (e.j, x) :: k.spoken })
  | _, _, _ => pure (.error .Step, .plain, k)
end Helper

/-! ## A signer -/
section Signer
variable (i : Fin c.N) (r : Run c.p) (z : Holder c) (k : Book c)
def Book.put (z : Holder c) : Book c := { k with signers := update k.signers i (update (k.signers i) r (some z)) }
/-- The pad toward the corrupt signers among `S`, under the digest `d`. -/
def padOut (S : List (Fin c.N)) (d : Bytes) : ℕ → Fq :=
  HolderKey.pad O (P := c.setting r 0) ⟨i, 0, 0, 0, fun a => ofFn (key r (.inr i) (.inr a)), fun _ => []⟩ (S.filter (· ∈ c.Cs)) d
/-- A take, as `accept`. The MACs pass if they are right and each honest sender has sent this hand-off. If not, the reduction
strikes the nonce by a label that no sender says. -/
def take (b : Bytes) : Moves c (Except Abort Bytes × Hint c × Book c) :=
  let P := c.setting r 0
  match read (takeBytes c.k) b with
  | none => pure (.error .Malformed, .plain, k)
  | some ⟨(q, rid, shown, given), _⟩ => if ¬ (q.Rules P ∧ i ∈ q.S P) then pure (.error .Rule, .plain, k) else
    match read (shownBytes (g := q.groups.length) (k := c.k)) shown with
    | none => pure (.error .Malformed, .plain, k)
    | some lane =>
      let S : List (Fin c.N) := q.S P
      let A : List (Fin c.M) := q.A P
      let nonce := q.nonces.getD (S.idxOf i) []
      let pair (a : Fin c.M) := ofFn (key r (.inr i) (.inl a))
      let struck := { z with live := z.live.erase nonce }
      let input := [ofFn (dig r), rid, q.bytes, shown]
      let found := k.labels.find? (·.1 = input)
      let lab : Dig := found.elim (O.digest (label "label") input) fun x => dig (k.labels.idxOf x)
      let honest := A.filter (· ∉ c.Ch)
      let author := (honest.filter fun a => ∀ x ∈ found, (a, x) ∉ k.spoken).head?
      let forged := author.map fun a => ((label "mac", [pair a, le 4 a, le 4 i, ofFn lab]), GyreHelped.mac O (pair a) a i lab)
      let right := given = xorAll (A.map fun a => GyreHelped.mac O (pair a) a i lab)
      let refuse := (.error .Echo, .refused input lab (if right then forged else none), k.put i r struck)
      if nonce ∉ z.live then pure (.error .Nonce, .plain, k) else
      match found.filter fun x => (∀ a ∈ A, a ∉ c.Ch → (a, x) ∈ k.spoken) ∧ right with
      | none => do let _ ← move (.accept i ⟨⟨r, 0, 0⟩, requestOf r q, []⟩ 0); pure refuse
      | some x => do
        let l := k.labels.idxOf x
        let new := (List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
          (((dig l, .ofNat _ q.groups[p].val, .ofNat _ s.val), S, .held) : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)
        if ← move (.accept i x.2 fun g a => Share.of S (GyreHelped.masks O (pair a) a i (dig l) g)) then
          pure (.ok (le 8 new.length), .masks l x S (q.groups.flatMap fun g => (A.filter (· ∉ c.Ch)).map fun a => (pair a, g, a, i)),
            k.put i r { struck with held := z.held ++ new.reverse })
        else pure refuse
/-- The place of the first attempt with a name. -/
def Holder.place (n : GyreHelped.Name) : ℕ := z.held.findIdx (·.1 = n)
/-- The three rounds. To each message of the model's signer the reduction adds the pads toward corrupt signers. -/
def round1 (msg b : Bytes) : Moves c (Except Abort Bytes × Hint c × Book c) := match read request1 b with
  | none => pure (.error .Malformed, .plain, k)
  | some (n, named) => if named ≠ msg then pure (.error .Message, .plain, k) else
    match z.held[z.place n]?, k.attempt n with
    | some (_, S, .held), some a => do
      let d := firstLink O n msg
      let v ← move (.round1 a i msg)
      pure (.ok (wire (ofFn (v.getD 0 + fun x : Fin 308 => padOut O key i r S d x))), .pad1 d (a, msg),
        k.put i r { z with held := z.held.set (z.place n) (n, S, .first msg) })
    | _, _ => pure (.error .Step, .plain, k)
def round2 (b : Bytes) : Moves c (Except Abort Bytes × Hint c × Book c) := match read request2 b with
  | none => pure (.error .Malformed, .plain, k)
  | some (n, e) => match z.held[z.place n]?, k.attempt n with
    | some (_, S, .first msg), some a => do
      let d := nextLink O (firstLink O n msg) (ofFn e)
      let pad := padOut O key i r S d
      let v ← move (.round2 a i e)
      let out : Vec 5 Fq × Vec 6 Fq := v.getD 0 + (fun x : Fin (5 * 256) => pad x, fun x : Fin (6 * 256) => pad (1280 + x))
      pure (.ok (wire (ofFn out.1 ++ ofFn out.2)), .pad2 d (a, msg, e),
        k.put i r { z with held := z.held.set (z.place n) (n, S, .second msg e) })
    | _, _ => pure (.error .Step, .plain, k)
def round3 (b : Bytes) : Moves c (Except Abort Bytes × Hint c × Book c) := match read request3 b with
  | none => pure (.error .Malformed, .plain, k)
  | some (n, psi, psi') => match z.held[z.place n]?, k.attempt n with
    | some (_, S, .second msg e), some a => do
      let d := nextLink O (nextLink O (firstLink O n msg) (ofFn e)) (ofFn psi ++ ofFn psi')
      let k' := k.put i r { z with held := z.held.eraseIdx (z.place n) }
      match ← move (.round3 a i psi psi') with
      | some v => pure (.ok (wire (Third.flat S (v + Third.of S (padOut O key i r S d)))), .pad3 d S (a, msg, e, psi, psi'), k')
      | none => pure (.error .Failed, .plain, k')
    | _, _ => pure (.error .Step, .plain, k)
end Signer

/-! ## All requests -/

/-- A request to a party that the book holds, on strings under `2^32` bytes. -/
def toParty {α : Type} (k : Book c) (x : Option α) (fits : Prop) (f : α → Moves c (Except Abort Bytes × Hint c × Book c)) :
    Moves c (Except Abort Bytes × Hint c × Book c) := match x with
  | some x => if fits then f x else pure (.error .Malformed, .skip, k)
  | none => pure (.error .Step, .skip, k)
/-- The moves, the reply and the new book for each request. A signer is made once, for an honest holder with a key: in setting A the
reduction learns this by starting an idle batch of that helper, and in setting B from the holder's last step. -/
def shim : (a : Ask c) → Book c → Moves c (a.Reply × Hint c × Book c)
  | .model ⟨.receive i r rc, _⟩, k => do
    let v ← move (.receive i r rc)
    pure (v, .skip, if v then { k with stored := (i, r) :: k.stored } else k)
  | .model mv, k => (·, .skip, k) <$> move mv.1
  | .start j r t, k => do
    match ← move (.start j r (c.size t)) with
    | some n =>
      let e : Entry c := ⟨j, r, c.size t, 0, .new _, [], [], n, t⟩
      pure (if n < 2 ^ 255 then (some n, .helper n e none [], { k with procs := update k.procs n (some e) }) else (none, .skip, k))
    | none => pure (none, .skip, k)
  | .round n b, k => toParty k (k.procs n) (Small b) fun e => round O key n e k b
  | .handOff n b, k => toParty k (k.procs n) (Small b) fun e => handOff O key n e k b
  | .enrol i r, k => if i ∈ c.Cs ∨ (k.signers i r).isSome then pure (false, .skip, k) else do
    let has ← if c.shared then (if h : i.val < c.M then Option.isSome <$> move (.start ⟨i, h⟩ r 0) else pure false)
      else pure (decide ((i, r) ∈ k.stored))
    pure (if has then (true, .plain, k.put i r ⟨[], 0, []⟩) else (false, .skip, k))
  | .nonce i r, k => toParty k (k.signers i r) True fun z => if ¬ (Small z.live ∧ z.issued + 1 < 2 ^ 64) then
      pure (.error .Step, .skip, k) else do
    match ← move (.nonce i) with
    | some m => pure (if m < 2 ^ 255 then (.ok (ofFn (dig m)), .nonce (label "signer-nonce",
        [ofFn (key r (.inr i) (.inr i)), le 4 i, ofFn (c.seed (.inr m)), le 8 z.issued]) m,
        k.put i r { z with live := z.live ++ [ofFn (dig m)], issued := z.issued + 1 }) else (.error .Step, .skip, k))
    | none => pure (.error .Step, .skip, k)
  | .take i r b, k => toParty k (k.signers i r) (Small b) fun z =>
      if Small z.held then take O key i r z k b else pure (.error .Step, .skip, k)
  | .round1 i r msg b, k => toParty k (k.signers i r) (Small msg ∧ Small b) fun z => round1 O key i r z k msg b
  | .round2 i r b, k => toParty k (k.signers i r) (Small b) fun z => round2 O key i r z k b
  | .round3 i r b, k => toParty k (k.signers i r) (Small b) fun z => round3 O key i r z k b

/-- **The reduction.** It runs the forger once, and decodes its signature. -/
def toModel (B : Forger c) : Adversary c.p lock := do
  let ((r, m, sig), _) ← B.serve (fun a k => (fun x => (x.1, x.2.2)) <$> shim O key a k) Book.empty
  let (ct, z, h) := Fips204.sigDecode Fips204.ml65 sig
  pure (r, m, Fips204.toSig ct z (h.getD (.replicate _ (.replicate _ false))))
end Refine.GyreHelpedBatch.Play
