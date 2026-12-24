import Refine.GyreHelped.Statement.Signer
import Rust.Std.SpecFuns
/-! # The model's game, played with the translated calls

Honest holders are values of the crate's `Signer`, and the adversary sends their calls `round1`, `round2` and `round3` any bytes.
It wins if a call fails, or with a signature that the translated stock verifier accepts on a message that is not signed. A forger
of this game gives a forger of `Layer.game` that wins as often (`Carries`), so the model's bound carries over (`Unforgeable`).

What is ideal or absent here, as in the model:
- Key generation is ideal, there is one key, and corruption is static: the forger names the corrupt holders first.
- The hand-off is ideal. It stores shares as `store` does, which lists what the crate's `take` lists once `accept` passes (`Stores`).
  The forger cannot call `nonce`, `take`, `accept`, `close` or `forget_nonce`, and each hand-off bears a new name. The crate gives new names at one
  signer, also across restarts at a count that does not lag (`Once`), and each sender sends a group once (`SendsOnce`). No theorem joins
  these to the game. A nonce of the crate hashes the private seed that also keys the seed of a lock, and the game
  gives out no nonce.
- Digests are the values that they hash. The game's tables are keyed by the name, message and replies that a digest hashes, and
  `Links` says that two equal digests come from equal values or from a clash of the digest.
- Under the digest of each round, the streams of pairs of honest holders and the seed of a lock are fresh and uniform, and `G` is
  a random oracle that the forger calls, classically, on the values that the digest hashes. The forger names all pair keys and
  private seeds, but a call reads the ideal value only at its own slot: a call that misses it reads `O`, which the forger knows.
  All other oracle calls go to any fixed functions `O`. In the crate all of them are cSHAKE256 under labels, apart from `H`
  (`Statement/Hash`), and in its setting A the pair keys also serve the hand-off's streams and MACs, which the game does not run.
- So the bound has no term for a clash of digests or for a guess of a pair key or a private seed. `Statement/Oracle` adds them.
- All calls get one public value `p` (by `Pins` a call under another setting refuses, but the game has no such call), and no `Signer` is copied or restored.
- Requests and approved messages are shorter than `2^32` bytes. A hand-off of the game is one attempt, one lane of a hand-off of
  the crate. There are at most `2^32` of them, and `n` counts them.
- The term of ExpandA in the bound, `n 𝔼 min 1 (7/4 fine (expand ρ))`, has no bound in Lean at SHAKE128. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common Common.Regularity _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped BigOperators ENNReal

/-! ## From values of the specification to values of the crate -/

/-- Some value with the property `R`, if there is one. -/
def some? {α : Type} (R : α → Prop) : Option α := if h : ∃ x, R x then some h.choose else none
/-- A string of fewer than `2^32` bytes as a slice. -/
def slice? (b : Bytes) : Option (Slice U8) :=
  if h : b.length < 2 ^ 32 then some (.from (unbytes b) (by have := usize_big; rw [unbytes_length]; omega)) else none
/-- The outside calls that compute the oracles `O`. -/
@[reducible] def Oracles.ext (O : Oracles) : Ext where
  hash_digest l p := ok (arr 64#usize (O.digest (bytes l.val) (parts p.val)))
  hash_short l p := ok (arr 32#usize (O.short (bytes l.val) (parts p.val)))
  hash_values l p n := words .U32 ((List.range n.val).map fun c => (O.values (bytes l.val) (parts p.val) c).val)
/-- The reply and the new state of a call that returns. -/
def settle (r : Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer)) : Option (Except Abort Bytes × sign.Signer) :=
  (some? fun y => r = ok y).map fun
    | (.Ok v, x) => (.ok (bytes v.val), x)
    | (.Err e, x) => (.error e, x)
/-- ExpandA, out of the transform, and zero where it passes its bound. -/
def expand (rho : Rho) : Mat := ((Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn rho)).map Fips204.toMat).getD 0

/-! ## The game -/
variable {N : ℕ}

/-- What the adversary asks: a hand-off under a new name, a round of holder `j` on any bytes (round 1 with the message that its
caller approves), or a value of `G`, which names an attempt by its place among the hand-offs. -/
inductive Ask (N : ℕ)
  | handoff (id : Name) (d : Vec 6 Fq) (S : List (Fin N)) (named : Fin N → Share N) (coord : Share N)
  | round1 (j : Fin N) (msg b : Bytes)
  | round2 (j : Fin N) (b : Bytes)
  | round3 (j : Fin N) (b : Bytes)
  | oracle (d : Layer.D3) (j : Fin N) (g : F11)
abbrev Ask.Reply : Ask N → Type
  | .handoff .. => Bool
  | .oracle .. => Fin 640 → Fq
  | _ => Except Abort Bytes
def Ask.isHandoff : Ask N → Bool
  | .handoff .. => true
  | _ => false
def Ask.isOracle : Ask N → Bool
  | .oracle .. => true
  | _ => false

/-- The record of a hand-off: its name, its signers, and the message and the reply on which each holder answered. -/
structure Log (N : ℕ) where
  (id : Name) (S : List (Fin N)) (msg : Fin N → Option Bytes) (e : Fin N → Option (Fin 308 → Fq))
/-- The place of a name among the hand-offs. -/
def placeOf (logs : List (Log N)) (id : Name) : ℕ := logs.findIdx (·.id = id)
/-- A hand-off is taken if it names `T` distinct holders under a new name, among fewer than `2^32` hand-offs. -/
def Takes (T : ℕ) (logs : List (Log N)) (id : Name) (S : List (Fin N)) : Prop :=
  S.Nodup ∧ S.length = T ∧ (∀ r ∈ logs, r.id ≠ id) ∧ Small logs
/-- One value for each pair of holders. -/
abbrev Pairs (N : ℕ) (Γ : Type) := Fin N → Fin N → Γ
/-- The state: the signers, the records, the pairs' values under each digest, the table of `G`, and whether a call failed. -/
structure State (N : ℕ) where
  (signer : Fin N → sign.Signer) (logs : List (Log N))
  (pairs1 : Layer.D1 → Option (Pairs N (Fin 308 → Fq))) (pairs2 : Layer.D2 → Option (Pairs N (Vec 5 Fq × Vec 6 Fq)))
  (pairs3 : Layer.D3 → Option (Pairs N (Third N))) (table : Layer.D3 × Fin N × F11 → Option (Fin 640 → Fq)) (failed : Bool)
/-- The value in a table, or a fresh uniform one. -/
def drawAt {Q K Γ : Type} {R : Q → Type} [Fintype Γ] [Nonempty Γ] (tab : K → Option Γ) (k : K) : Prog Q R (Γ × (K → Option Γ)) :=
  match tab k with
  | some v => pure (v, tab)
  | none => do let v ← sample (unif Γ); pure (v, update tab k (some v))
/-- The oracles during one call of holder `j` with the pair keys `key`, under the digest `d`: the values `u` on pairs with honest
holders, the seed `g`, the value `G` at that seed, and `O` elsewhere. -/
def during (O : Oracles) (C : Finset (Fin N)) (j : Fin N) (key : Fin N → Bytes) (d : Bytes) (u : Pairs N (List Fq)) (g : F11)
    (G : Fin 640 → Fq) : Oracles :=
  { O with values := fun l p c =>
      if l = label "draw" ∧ p = [key j, d, le 4 j] then (ofFn (coords g)).getD c 0
      else if l = label "lock" ∧ p = [d, le 4 j, three (ofFn (coords g))] then (ofFn G).getD c 0
      else match (List.finRange N).find? fun i =>
          i ∉ C ∧ l = label "pad" ∧ p = [key i, le 4 (min j i : Fin N), le 4 (max j i : Fin N), d] with
        | some i => (u (min j i) (max j i)).getD c 0
        | none => O.values l p c }

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (O : Oracles) (P : Setting)
  (p : key.Public) (s : Pair) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (key : Fin P.N → Fin P.N → Bytes)
/-- One call `f` of an honest holder. A first run under `O` shows whether it refuses, and then no hidden oracle is read. If it
answers, `prepare` draws the oracles that it reads and notes the round, on what the request and the records give (`known`), and the
call runs under them. -/
def turn {τ : Type} (st : State P.N) (j : Fin P.N)
    (f : Ext → Option (Result (core.result.Result (alloc.vec.Vec U8) Abort × sign.Signer))) (known : Option τ)
    (prepare : τ → Prog Q R (Oracles × State P.N)) : Prog Q R (Except Abort Bytes × State P.N) :=
  if j ∈ C then pure (.error .Step, st) else
  match (f O.ext).map settle, known with
  | none, _ => pure (.error .Malformed, st)
  | some (some (.error e, x)), _ => pure (.error e, { st with signer := update st.signer j x })
  | some (some (.ok _, _)), some x => do
    let (O', st') ← prepare x
    match (f O'.ext).bind settle with
    | some (r, x) => pure (r, { st' with signer := update st'.signer j x })
    | none => pure (.error .Step, { st' with failed := true })
  | _, _ => pure (.error .Step, { st with failed := true })
/-- Holder `j` stores its share of a new attempt, as `Signer.take` does after `accept`. -/
def store (x : sign.Signer) (a : Attempt P) : Option sign.Signer := do
  let v ← some? fun v : alloc.vec.Vec hand_off.Share => List.Forall₂ IsShare v.val [a]
  let l ← some? fun l => sign.Signer.take_loop ⟨0#usize, 1#usize⟩ x.attempts v = ok l
  pure { x with attempts := l }
/-- The ideal hand-off, the translated signers and `G`, as one host. -/
def holders : (x : Q₀ ⊕ Ask P.N) → State P.N → Prog Q R (Two R₀ Ask.Reply x × State P.N)
  | .inl y, st => (·, st) <$> up y
  | .inr (.handoff id d S named coord), st =>
    if ¬ Takes P.T st.logs id S then pure (false, st) else do
      let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16))); let e ← sample maskKey
      let x := scaled P.a.2 xi (image P.a.2 e) u
      let E := Layer.packE (digits d (rounded d x u))
      let total : Share P.N := (xi, x, E, packMask (modq e.1), fun i => Layer.dot lock (K i) (pack (E, xi, x)))
      let share ← sample (Layer.fill (S.toFinset \ C) (total - (∑ c ∈ S.toFinset ∩ C, named c) - coord))
      let next (j : Fin P.N) : Option sign.Signer := if j ∈ S.toFinset \ C then
        store P (st.signer j) ⟨id, S, fun k => ((d k).val % 1024 : ℕ), share j⟩ else some (st.signer j)
      pure (true, { st with signer := fun j => (next j).getD (st.signer j), logs := st.logs ++ [⟨id, S, fun _ => none, fun _ => none⟩],
                            failed := st.failed || decide (∃ j, next j = none) })
  | .inr (.round1 j msg b), st =>
    turn O P C st j (fun X => do pure (@sign.Signer.round1 X (st.signer j) p (← slice? msg) (← slice? b)))
      (do let (id, _) ← read request1 b; pure (id, ← st.logs[placeOf st.logs id]?)) fun (id, r) => do
        let n := placeOf st.logs id
        let (u, tab) ← drawAt st.pairs1 (n, msg)
        pure (during O C j (key j) (firstLink O id msg) (fun a b => ofFn (u a b)) 0 0,
          { st with logs := st.logs.set n { r with msg := update r.msg j (some msg) }, pairs1 := tab })
  | .inr (.round2 j b), st =>
    turn O P C st j (fun X => do pure (@sign.Signer.round2 X (st.signer j) p (← slice? b)))
      (do let (id, e) ← read request2 b; let r ← st.logs[placeOf st.logs id]?; pure (id, e, r, ← r.msg j)) fun (id, e, r, msg) => do
        let n := placeOf st.logs id
        let (u, tab) ← drawAt st.pairs2 (n, msg, e)
        pure (during O C j (key j) (nextLink O (firstLink O id msg) (ofFn e)) (fun a b => ofFn (u a b).1 ++ ofFn (u a b).2) 0 0,
          { st with logs := st.logs.set n { r with e := update r.e j (some e) }, pairs2 := tab })
  | .inr (.round3 j b), st =>
    turn O P C st j (fun X => do pure (@sign.Signer.round3 X (st.signer j) p (← slice? b)))
      (do let (id, v) ← read request3 b; let r ← st.logs[placeOf st.logs id]?; pure (id, v, r, ← r.msg j, ← r.e j))
      fun (id, (psi, psi'), r, msg, e) => do
        let n := placeOf st.logs id
        let g ← sample (unif F11)
        let (G, table) ← drawAt st.table ((n, msg, e, psi, psi'), j, g)
        let (u, tab) ← drawAt st.pairs3 (n, msg, e, psi, psi')
        pure (during O C j (key j) (nextLink O (nextLink O (firstLink O id msg) (ofFn e)) (ofFn psi ++ ofFn psi'))
          (fun a b => Third.flat r.S (u a b)) g G, { st with pairs3 := tab, table := table })
  | .inr (.oracle d j g), st => do
    let (v, table) ← drawAt st.table (d, j, g)
    pure (v, { st with table := table })
end Host

/-- The world of SHAKE256 and ExpandA. -/
abbrev W : World := Layer.W H expand
/-- A forger in two stages, as in the model. It also names the pair keys of 32 bytes, and outputs a signature in bytes. -/
structure Forger (N : ℕ) where
  (σ : Type)
  (first : (Rho × Mat) × Vec 6 Fq → W.Prog ((Finset (Fin N) × (Fin N → Fin 284 → F11)) × Pairs N (Fin 32 → Fin 256) × σ))
  (rest : σ → (Fin N → Option (Layer.KeyShare lock N)) → Prog (W.Q ⊕ Ask N) (Two W.R Ask.Reply) (Bytes × Bytes))
/-- The forger makes at most `n` hand-offs and at most `Q` calls of `G`. -/
def Forger.Bounds (B : Forger N) (n Q : ℕ) : Prop := ∀ x held,
  (B.rest x held).Calls (Sum.elim (fun _ => false) Ask.isHandoff) n ∧ (B.rest x held).Calls (Sum.elim (fun _ => false) Ask.isOracle) Q
/-- The game in the shape of the setting `P₀`, under a fresh key. Where ExpandA passes its bound there is no key, and no win
(`Witness.winnable` shows that the game can be won). -/
def game (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let P : Setting := { P₀ with a := a, t := image a.2 s }
  let ((C, named), pair, x) ← B.first (a, P.t)
  if P.T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin P.N → Fin 284 → F11))
    let K : Fin P.N → Fin 284 → F11 := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (P.T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin P.N → Fin (P.T - 1) → Fin 256 → F11))
    let share : Fin P.N → Layer.KeyShare lock P.N := fun j =>
      (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock a.2 s (K i)) (cσ i) j)
    let key : Fin P.N → Fin P.N → Bytes := fun j i => ofFn (pair j i)
    match some? (IsPublic · P), some? fun f : Fin P.N → sign.Signer => ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
        y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = key j ∧ sign.Signer.new k = ok (f j) with
    | none, _ => pure False
    | some _, none => pure True
    | some p, some f => do
      let ((m, sig), st) ← (B.rest x fun j => if j ∈ C then some (share j) else none).serve
        (holders (fun y => call y) O P p C K key) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
      pure (st.failed ∨ ((∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧
        ¬ ∃ r ∈ st.logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some m))

/-! ## The reduction -/
section Shim
variable (O : Oracles) (P : Setting) (C : Finset (Fin P.N))
/-- The calls of the reduction: those of the world, and the asks of the model's game. -/
abbrev Up (N : ℕ) := Prog (W.Q ⊕ Layer.Ask lock N) (Two W.R Layer.Ask.Reply)
/-- One round at the reduction. It keeps the public part of each signer's state, with no share and no key but the pair keys, and
takes the step of the specification for the verdict. If the signer answers, it takes the message from the model's game. -/
def relay {τ : Type} (st : (Fin P.N → Signer P) × List Name) (j : Fin P.N) (small : Prop) (step : Except Abort Bytes × Signer P)
    (known : Option τ) (answer : τ → Up P.N Bytes) : Up P.N (Except Abort Bytes × (Fin P.N → Signer P) × List Name) :=
  if j ∈ C then pure (.error .Step, st) else if ¬ small then pure (.error .Malformed, st) else
  match step.1, known with
  | .ok _, some x => do pure (.ok (← answer x), update st.1 j step.2, st.2)
  | r, _ => pure (r, update st.1 j step.2, st.2)
/-- How the reduction answers. To each message of the model's signer it adds the pads of pairs with corrupt holders. -/
def shim : (x : W.Q ⊕ Ask P.N) → (Fin P.N → Signer P) × List Name →
    Up P.N (Two W.R Ask.Reply x × (Fin P.N → Signer P) × List Name)
  | .inl y, st => (·, st) <$> call (R := Two W.R Layer.Ask.Reply) (Sum.inl y)
  | .inr (.handoff id d S named coord), st =>
    if ¬ (S.Nodup ∧ S.length = P.T ∧ id ∉ st.2 ∧ Small st.2) then pure (false, st) else do
      let _ ← call (R := Two W.R Layer.Ask.Reply) (Sum.inr (.handoff d S.toFinset named coord))
      pure (true, fun j => if j ∈ S.toFinset \ C then
        { st.1 j with held := (st.1 j).held ++ [(⟨id, S, fun k => ((d k).val % 1024 : ℕ), 0⟩, .held)] } else st.1 j, st.2 ++ [id])
  | .inr (.round1 j msg b), st => relay P C st j (Small msg ∧ Small b) ((st.1 j).round1 O msg b)
      (do let (id, _) ← read request1 b; pure (id, ← (st.1 j).held[(st.1 j).place id]?)) fun (id, a, _) => do
        let pad := (st.1 j).key.pad O (a.S.filter (· ∈ C)) (firstLink O id msg)
        let v ← call (R := Two W.R Layer.Ask.Reply) (Sum.inr (.round1 (st.2.idxOf id) j msg))
        pure (wire (ofFn (v.getD 0 + fun c : Fin 308 => pad c)))
  | .inr (.round2 j b), st => relay P C st j (Small b) ((st.1 j).round2 O b)
      (do let (id, e) ← read request2 b
          let (a, .first msg) ← (st.1 j).held[(st.1 j).place id]? | none
          pure (id, e, a, msg)) fun (id, e, a, msg) => do
        let pad := (st.1 j).key.pad O (a.S.filter (· ∈ C)) (nextLink O (firstLink O id msg) (ofFn e))
        let v ← call (R := Two W.R Layer.Ask.Reply) (Sum.inr (.round2 (st.2.idxOf id) j e))
        let out : Vec 5 Fq × Vec 6 Fq := v.getD 0 + (fun i : Fin (5 * 256) => pad i, fun i : Fin (6 * 256) => pad (1280 + i))
        pure (wire (ofFn out.1 ++ ofFn out.2))
  | .inr (.round3 j b), st => relay P C st j (Small b) ((st.1 j).round3 O b)
      (do let (id, v) ← read request3 b
          let (a, .second msg e) ← (st.1 j).held[(st.1 j).place id]? | none
          pure (id, v, a, msg, e)) fun (id, (psi, psi'), a, msg, e) => do
        let pad := (st.1 j).key.pad O (a.S.filter (· ∈ C))
          (nextLink O (nextLink O (firstLink O id msg) (ofFn e)) (ofFn psi ++ ofFn psi'))
        let v ← call (R := Two W.R Layer.Ask.Reply) (Sum.inr (.round3 (st.2.idxOf id) j psi psi'))
        pure (wire (Third.flat a.S (v.getD 0 + .of a.S pad)))
  | .inr (.oracle d j g), st => (·, st) <$> call (R := Two W.R Layer.Ask.Reply) (Sum.inr (.oracle d j g))
end Shim

/-- The forger of the model's game. It runs `B` once, and decodes its signature. -/
def toLayer (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) : Layer.Forger H expand lock P₀.N where
  σ := ((Rho × Mat) × Vec 6 Fq) × Finset (Fin P₀.N) × Pairs P₀.N (Fin 32 → Fin 256) × B.σ
  first pk := do let (named, pair, x) ← B.first pk; pure (named, pk, named.1, pair, x)
  rest := fun (pk, C, pair, x) held => do
    let P : Setting := { P₀ with a := pk.1, t := pk.2 }
    let ((m, sig), _) ← (B.rest x held).serve (shim O P C)
      (fun j => ⟨⟨j, 0, 0, 0, fun i => ofFn (pair j i), fun _ => []⟩, [], [], 0⟩, [])
    let (ct, z, h) := Fips204.sigDecode Fips204.ml65 sig
    pure (m, Fips204.toSig ct z (h.getD (.replicate _ (.replicate _ false))))

/-! ## What joins the game to the crate -/

/-- A clash of the digest under the label `l` at two named inputs. -/
def Clash (O : Oracles) (l : Bytes) (p p' : List Bytes) : Prop := p ≠ p' ∧ O.digest l p = O.digest l p'
/-- **Digests cover what the game keys on.** Two equal links come from equal names, messages and replies, or from a clash of the
digest at the two inputs that they name, and so do two equal labels of hand-offs. A first link that equals a later link is itself
a clash, across two labels. So unless there is a clash, the game's tables, keyed by these values, are keyed by the digests. -/
def Links : Prop := ∀ O : Oracles,
  (∀ n n' m m', firstLink O n m = firstLink O n' m' → (n, m) = (n', m') ∨
    Clash O (label "attempt") [ofFn n.1, le 4 n.2.1, le 4 n.2.2, m] [ofFn n'.1, le 4 n'.2.1, le 4 n'.2.2, m']) ∧
  (∀ d d' r r', nextLink O d r = nextLink O d' r' → (d, r) = (d', r') ∨ Clash O (label "reply") [d, three r] [d', three r']) ∧
  (∀ n m d r, firstLink O n m = nextLink O d r → label "attempt" ≠ label "reply" ∧
    O.digest (label "attempt") [ofFn n.1, le 4 n.2.1, le 4 n.2.2, m] = O.digest (label "reply") [d, three r]) ∧
  ∀ (P : Setting) rid rid' (r r' : Request) shown shown', r.Fits → r'.Fits → labelOf O P rid r shown = labelOf O P rid' r' shown' →
    (rid, r, shown) = (rid', r', shown') ∨ Clash O (label "label") [P.kid, rid, r.bytes, shown] [P.kid, rid', r'.bytes, shown']
/-- **Take stores what store gives.** When `accept` gives its attempts, the translated `take` appends the records that `store`
appends, one attempt at a time, in the opposite order of `accept`'s list. This binds the list of attempts alone: not the law of the
shares, nor one label at all signers, nor new names (`Once`). -/
def Stores : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p x (s : Signer P) (b : Slice U8) (l : List (Attempt P)),
  Plays X O → IsPublic p P → IsSigner O x s → Small b.val → Small s.held → (accept O s.key s.nonces (bytes b.val)).1 = .ok l →
  x.take p b ⦃ r x' => ∃ z, l.reverse.foldlM (store P) x = some z ∧ x'.attempts = z.attempts ⦄

/-- **The game on the code reduces to the model's game**, with no loss and no further hand-off or call of `G`. -/
def Carries : Prop := ∀ (O : Oracles) (P₀ : Setting) (B : Forger P₀.N),
  W.Pr (game O P₀ B) ≤ W.Pr (Layer.game H expand P₀.T (toLayer O P₀ B)) ∧
  ∀ n Q, B.Bounds n Q → (toLayer O P₀ B).Bounds n Q
/-- **Unforgeability of the translated signers**: the bound of `Layer.Unforgeable65`, with `Q/q¹¹` for the locks. `n` counts
attempts, and the ideal oracles and hand-off of the header stand in place of pair keys, digests and `take`. -/
def Unforgeable : Prop := ∀ (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) (n Q L : ℕ), B.Bounds n Q → 6 ≤ L →
  let B₁ := Layer.toOnline H expand P₀.T (toLayer O P₀ B)
  let B₂ := Online.toWrapped H expand B₁
  W.Pr (game O P₀ B) ≤ W.euf65 true L (prep.toStock H expand L B₂) +
    ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expand true B₁ τ)) -
      W.mlwe65 (Ladder.widenM widening (Online.lieTest H expand false B₁ τ)) +
      W.mlwe65 (Ladder.widenM widening (prep.test H expand L B₂ τ))) +
    n * (𝔼 rho, min 1 (7 / 4 * fine (expand rho))) + n / 2 ^ 299 + Q / q ^ 11
end Refine.GyreHelped
