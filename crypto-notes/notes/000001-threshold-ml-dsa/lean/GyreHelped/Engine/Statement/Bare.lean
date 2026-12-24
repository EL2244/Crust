import GyreHelped.Statement.Layer
/-! # The bare signing layer

Helped Gyre prepares attempts of the signer ahead of any message: a committee of *helpers* runs an *engine*, batches of a
circuit on packed Shamir shares with a check, and hands each attempt off as additive shares to `T` signers, who then sign as in
the signing layer `GyreHelped.Layer`. The proof of the engine replaces the helpers by a *simulator* that runs them on
draws of its own and asks an ideal layer for the attempts. That ideal layer is not the signing layer itself but the *bare
layer* of this file, with a reduction `toLayer` from the bare layer to the signing layer. The bare layer is the signing layer
with six changes, each of which the simulator needs. The engine's claim that its game is won no more often than this
game under the simulator, summed over the runs that count, up to the luck of its checks, is stated with the engine's claims (`Engine.Realizes`), and
`Reduces` below carries that bound to the signing layer.

1. The corrupt holders `C` are fixed before the game (corruption is static), and the forger is one program.
2. The forger names the keys `Kᵢ` of the corrupt holders by an ask, `keys`, at any point of its run, and hand-offs are refused
   until it has. In the engine a corrupt holder deals its key to the helpers, so the simulator learns that key only during
   the run, from the dealing that the honest helpers took.
3. Nonces are named by values of any type `ν`, and the digests and `G` take the name in place of a number. The engine names
   an attempt by its label, group and lane. A hand-off under a name that was used before is refused.
4. The shares of the key are fixed: holder `j` holds `Z(j') s₁` and `Z(j') σᵢ` for each holder `i`, where `j' = j + 1` is its
   point and `Z` is the polynomial of degree `|P|` that is one at zero and zero at the points of a set `P` of fewer than `T`
   holders that holds `C` (`vanishing`). So corrupt holders hold zero, and nothing is shown to them.
5. A hand-off gives the whole honest total to the honest signer of lowest index, and zero to the others.
6. The game draws the honest holders' keys and the values of `n` hand-offs (`ξ`, the dither `u` and the masks) before the
   forger starts, and the `k`-th hand-off that is taken uses the `k`-th values; a hand-off past the `n`-th is refused. The
   simulator's coupling acts on these draws.

Every message of an honest signer carries a pad, and the pads of the honest signers under one digest are uniform with sum
zero. So the messages depend on the honest signers' shares only through their sum over the honest signers, and changes 4
and 5 keep those sums but for one term: in the signing layer the honest signers' weighted shares of `s₁` sum to
`s₁ - ∑_{c ∈ S ∩ C} λ_c [s₁]_c`, where `[s₁]_c` is holder `c`'s share, and in the bare layer to `s₁`, since `Z` vanishes at the
corrupt points and `∑_{j ∈ S} λ_j Z(j') = Z(0) = 1`. The same holds for each `σᵢ`.

**The reduction** `toLayer` is a forger of the signing layer that runs a forger `B` of the bare layer. In its first stage it
runs `B` up to its ask `keys` and names `C` and those keys. A forger of the signing layer keeps a value of a type between its
stages, and a program does not fit in one (`Prog` lies in `Type 1`), so it keeps the *place* (`Path`): the draws and replies
that led there. In its second stage it runs `B` on from that place. It passes hand-offs on, with each name's number in the
order of hand-offs, and adds to the messages of rounds 2 and 3 of the honest signer of lowest index the terms `λ_c [s₁]_c`
and `λ_c [σᵢ]_c` of the corrupt holders' shares, which it is shown. It answers `G` from a table of its own at names that have
no number yet.

**The claim** (`Reduces`). The bare layer is won no more often than the signing layer against `toLayer B`, but for `Q/|F|`
for `Q` calls of `G`: a call at a name before its hand-off is answered from `toLayer`'s table, and the games part only if
that call's point holds the fresh seed of an honest signer, which is uniform in `F`. `toLayer B` makes no more hand-offs and
calls of `G` than `B` (`Bounded`).

**`D` modulo 1024.** The engine's public data holds `D` modulo 1024 alone. The layer reads `D` only through that residue:
the offset `o` is the residue of `D - q` in `[-511, 512]` and `q ≡ 1 (mod 1024)`, and the high bits read `D` modulo 16
(`ReadsLow`). -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common Common.Regularity
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W)
open Gyre.Online (View)
open scoped BigOperators ENNReal

/-! ## Places in a program -/

section Path
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type}
/-- A place in a program: its end, or one of its asks, named by the draws and replies that lead there. -/
def Path : Prog Q R α → Type
  | .ret _ => Unit
  | .draw _ k => Σ b, Path (k b)
  | .ask x k => Unit ⊕ Σ r : R x, Path (k r)
/-- The program that runs on from a place: the end's value, or the ask at the place with what follows it. -/
def Path.rest : (p : Prog Q R α) → Path p → Prog Q R α
  | .ret a, _ => .ret a
  | .draw _ k, ⟨b, w⟩ => Path.rest (k b) w
  | .ask x k, .inl _ => .ask x k
  | .ask _ k, .inr ⟨r, w⟩ => Path.rest (k r) w
/-- The ask at a place, or nothing at the end. -/
def Path.ask : (p : Prog Q R α) → Path p → Option Q
  | .ret _, _ => none
  | .draw _ k, ⟨b, w⟩ => Path.ask (k b) w
  | .ask x _, .inl _ => some x
  | .ask _ k, .inr ⟨r, w⟩ => Path.ask (k r) w
/-- Runs a program under a host up to its first ask with `stop`, and gives the place that it reached (that ask, or the end)
and the host's state there. -/
def upTo (stop : Q → Bool) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : (p : Prog Q R α) → σ → Prog Q' R' (Path p × σ)
  | .ret _, s => .ret ((), s)
  | .draw p k, s => .draw p fun b => (upTo stop h (k b) s).bind fun w => .ret (⟨b, w.1⟩, w.2)
  | .ask x k, s => if stop x then .ret (.inl (), s) else
      (h x s).bind fun r => (upTo stop h (k r.1) r.2).bind fun w => .ret (.inr ⟨r.1, w.1⟩, w.2)
end Path

/-! ## The game -/

variable {ν : Type}

/-- `Z(y) = ∏_{p ∈ P} (p' - y)/p'` for the points `p' = p + 1`: the polynomial of degree `|P|` that is one at zero and zero at
the points of `P`. -/
def vanishing {N : ℕ} (P : Finset (Fin N)) (y : Fq) : Fq := ∏ p ∈ P, (point p - y) * (point p)⁻¹
/-- The digest of round 1: the nonce's name and the message. -/
abbrev D1 (ν : Type) := ν × Bytes
/-- The digest of round 2: that of round 1 and the reply `Ē*`. -/
abbrev D2 (ν : Type) := ν × Bytes × (Fin 308 → Fq)
/-- The digest of round 3: that of round 2 and the replies `ψ*` and `ψ'*`. -/
abbrev D3 (ν : Type) := ν × Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq

/-- The values that a hand-off draws: `ξ`, the dither `u` and the masks `(m, -m')`. -/
abbrev Draw := Vec 5 Fq × Vec 6 (ZMod 16) × Pair
/-- The law of one hand-off's values, as the signing layer draws them. -/
def drawLaw : PMF Draw := do
  let xi ← unif (Vec 5 Fq); let u ← unif (Vec 6 (ZMod 16)); let e ← maskKey
  pure (xi, u, e)
/-- The values of `n` hand-offs, drawn independently. -/
def draws (n : ℕ) : PMF (Fin n → Draw) := each n fun _ => drawLaw

/-- What the adversary asks of the parties. -/
inductive Ask (ν : Type) (L : LockField) (N : ℕ)
  /-- Names the keys `Kᵢ` of the corrupt holders; the values at honest holders are ignored. Only the first such ask counts. -/
  | keys (K : Fin N → Fin L.ℓ → L.F)
  /-- A hand-off of a new nonce under a name, after the opened value `D`, to the holders `S`, with the shares `named` of its
  corrupt members and `coord` of the coordinator. It is refused before the keys are named, under a name that was used,
  unless `S` has `T` members, or once `n` hand-offs were taken. -/
  | handoff (name : ν) (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
  /-- Honest signer `j` takes a message for the nonce of this name and sends round 1. -/
  | round1 (name : ν) (j : Fin N) (msg : Bytes)
  /-- Honest signer `j` receives the reply `Ē*` and sends round 2. -/
  | round2 (name : ν) (j : Fin N) (e : Fin 308 → Fq)
  /-- Honest signer `j` receives the replies `ψ*` and `ψ'*` and sends round 3 if the test passes on them. -/
  | round3 (name : ν) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
  /-- A call of `G`. -/
  | oracle (d : D3 ν) (j : Fin N) (g : L.F)
/-- The answers, as in the signing layer; the ask `keys` has none. -/
abbrev Ask.Reply {ν : Type} {L : LockField} {N : ℕ} : Ask ν L N → Type
  | .keys _ => Unit
  | .handoff .. => Bool
  | .round1 .. => Option (Fin 308 → Fq)
  | .round2 .. => Option (Vec 5 Fq × Vec 6 Fq)
  | .round3 .. => Option (Third L N)
  | .oracle .. => Fin 640 → Fq
/-- The ask that names the keys. -/
def Ask.isKeys {L : LockField} {N : ℕ} : Ask ν L N → Bool
  | .keys _ => true
  | _ => false
/-- The asks that hand off a nonce. -/
def Ask.isHandoff {L : LockField} {N : ℕ} : Ask ν L N → Bool
  | .handoff .. => true
  | _ => false
/-- The calls of `G`. -/
def Ask.isOracle {L : LockField} {N : ℕ} : Ask ν L N → Bool
  | .oracle .. => true
  | _ => false

/-- The state of a run: the keys of all holders once named, the count of hand-offs taken, the nonces by name (each kept as in
the signing layer), the pads drawn so far under each digest, and the table of `G`. -/
structure State (ν : Type) (L : LockField) (N : ℕ) where
  (K : Option (Fin N → Fin L.ℓ → L.F)) (count : ℕ) (nonces : ν → Option (NonceRec L N))
  (pads1 : D1 ν → Option (Fin N → Fin 308 → Fq)) (pads2 : D2 ν → Option (Fin N → Vec 5 Fq × Vec 6 Fq))
  (pads3 : D3 ν → Option (Fin N → Third L N)) (table : D3 ν × Fin N × L.F → Option (Fin 640 → Fq))
/-- The empty state. -/
def State.empty {L : LockField} {N : ℕ} : State ν L N :=
  ⟨none, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
/-- The message `msg` is signed: every honest member of the signers of some nonce has sent round 1 for it. -/
def State.Signed {L : LockField} {N : ℕ} (st : State ν L N) (C : Finset (Fin N)) (msg : Bytes) : Prop :=
  ∃ name r, st.nonces name = some r ∧ ∀ j ∈ r.S \ C, r.msg1 j = some msg

/-- Holder `j`'s shares of the key, for the keys `K` of all holders: `Z(j') s₁`, and `Z(j') σᵢ` for each holder `i`. -/
def keyOf (L : LockField) {N : ℕ} (A : Mat) (s : Pair) (P : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (j : Fin N) :
    KeyShare L N :=
  (vanishing P (point j) • modq s.1, fun i => vanishing P (point j) • sigma L A s (K i))
/-- The shares of a hand-off: what the honest signers must hold, `total` less the named shares and the coordinator's, all at
the honest signer of lowest index, and zero elsewhere. -/
def handShares {L : LockField} {N : ℕ} (S C : Finset (Fin N)) (total : Share L N) (named : Fin N → Share L N)
    (coord : Share L N) : Fin N → Share L N := fun j =>
  if (S \ C).min = (j : WithTop (Fin N)) then total - (∑ c ∈ S ∩ C, named c) - coord else 0

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (H : Bytes → Out)
  (L : LockField) {N : ℕ} (T : ℕ) (A : Mat) (s : Pair) (pk : PK) (C P : Finset (Fin N)) (K₀ : Fin N → Fin L.ℓ → L.F)
  {n : ℕ} (hs : Fin n → Draw)
/-- The ideal hand-off and the honest holders of the bare layer, as one host, on the honest keys `K₀` and the hand-offs' values
`hs` drawn ahead. The hand-off and the rounds are those of the signing layer (`Layer.parties`), on the fixed shares. -/
def parties : (x : Q₀ ⊕ Ask ν L N) → State ν L N → Prog Q R (Two R₀ Ask.Reply x × State ν L N)
  | .inl y, st => (·, st) <$> up y
  | .inr (.keys named), st =>
    match st.K with
    | some _ => pure ((), st)
    | none => pure ((), { st with K := some fun i => if i ∈ C then named i else K₀ i })
  | .inr (.handoff name d S named coord), st =>
    match st.K with
    | none => pure (false, st)
    | some K => if S.card ≠ T ∨ st.nonces name ≠ none then pure (false, st) else
      if hc : st.count < n then
        let (xi, u, e) := hs ⟨st.count, hc⟩
        let x := scaled A xi (image A e) u
        let E := packE (digits d (rounded d x u))
        let total : Share L N := (xi, x, E, packMask (modq e.1), fun i => dot L (K i) (L.pack (E, xi, x)))
        let r : NonceRec L N := ⟨d, S, handShares S C total named coord, fun _ => none, fun _ => none, fun _ => none⟩
        pure (true, { st with count := st.count + 1, nonces := update st.nonces name (some r) })
      else pure (false, st)
  | .inr (.round1 name j msg), st =>
    match st.nonces name with
    | some r => if j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none then do
        let (p, pads) ← padAt (r.S \ C) st.pads1 (name, msg)
        pure (some ((r.share j).2.2.1 + p j),
          { st with nonces := update st.nonces name (some { r with msg1 := update r.msg1 j (some msg) }), pads1 := pads })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.round2 name j e), st =>
    match st.nonces name with
    | some r =>
      match r.msg1 j with
      | some msg => if r.e2 j = none then do
          let mu ← digest (fun x => (pure (H x) : Prog Q R Out)) pk msg
          let c := Wrapped.chal H mu (highOfPacked r.d e)
          let w := weight r.S j • (keyOf L A s P (st.K.getD 0) j).1
          let (p, pads) ← padAt (r.S \ C) st.pads2 (name, msg, e)
          pure (some (((r.share j).1 + 8 • scale c w, (r.share j).2.1 + 16 • A.app (scale c w)) + p j),
            { st with nonces := update st.nonces name (some { r with e2 := update r.e2 j (some e) }), pads2 := pads })
        else pure (none, st)
      | none => pure (none, st)
    | none => pure (none, st)
  | .inr (.round3 name j psi psi'), st =>
    match st.nonces name with
    | some r =>
      match r.msg1 j, r.e2 j with
      | some msg, some e => if r.v3 j = none then do
          let mu ← digest (fun x => (pure (H x) : Prog Q R Out)) pk msg
          let w1 := highOfPacked r.d e
          let c := Wrapped.chal H mu w1
          let K := st.K.getD 0
          let st := { st with nonces := update st.nonces name (some { r with v3 := update r.v3 j (some (psi, psi')) }) }
          if Passes r.d (image A s) c (w1, psi, psi') then do
            let g ← sample (unif L.F)
            let (mask, table) ← oracleAt st.table ((name, msg, e, psi, psi'), j, g)
            let (p, pads) ← padAt (r.S \ C) st.pads3 (name, msg, e, psi, psi')
            let lock := lockOf L r.S j (r.share j) (keyOf L A s P K j) (K j) g c (image A s) (L.pack (e, psi, psi'))
            pure (some (((r.share j).2.2.2.1 + mask, lock) + p j), { st with pads3 := pads, table := table })
          else pure (none, st)
        else pure (none, st)
      | _, _ => pure (none, st)
    | none => pure (none, st)
  | .inr (.oracle d j g), st => do
    let (v, table) ← oracleAt st.table (d, j, g)
    pure (v, { st with table := table })
end Host

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- A forger of the bare layer: one program that, having seen `ρ`, `A` and `t`, runs the network and the coordinator, names
the corrupt holders' keys by the ask `keys`, and outputs a message and a signature. -/
def Forger (ν : Type) (L : LockField) (N : ℕ) : Type 1 :=
  (Rho × Mat) × Vec 6 Fq → Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)
/-- The forger makes at most `n` hand-offs and at most `Q` calls of `G`. -/
def Forger.Bounds {H : Bytes → Out} {expandA : Rho → Mat} {L : LockField} {N : ℕ} (B : Forger H expandA ν L N)
    (n Q : ℕ) : Prop :=
  ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isHandoff) n ∧ (B pk).Calls (Sum.elim (fun _ => false) Ask.isOracle) Q
/-- The game of the bare layer, under a key with the distribution of FIPS 204, with the corrupt holders `C` and the zero set
`P` of the shares of the key fixed. The keys of honest holders are uniform, and they and the values of `n` hand-offs are
drawn before the forger starts. The forger wins with a signature that the stock verifier accepts on a message that is not
signed. -/
def game {L : LockField} {N : ℕ} (T : ℕ) (C P : Finset (Fin N)) (n : ℕ) (B : Forger H expandA ν L N) :
    (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let K₀ ← sample (unif (Fin N → Fin L.ℓ → L.F)); let hs ← sample (draws n)
  let t := image a.2 s
  let ((m, σ), st) ← (B (a, t)).serve (parties (fun y => call y) H L T a.2 s (PK.of a t) C P K₀ hs) State.empty
  pure ((← accepts (W H expandA).hash 55 (PK.of a t) m σ) ∧ ¬ st.Signed C m)
end Game

/-! ## The reduction to the signing layer -/

/-- A table of `G` at names. -/
abbrev Table (ν : Type) (L : LockField) (N : ℕ) := D3 ν × Fin N × L.F → Option (Fin 640 → Fq)
/-- What `toLayer` keeps for a nonce that it has handed off: its name, `D` and signers, and for each signer the message of
its round 1 and the reply of its round 2, once the signing layer has taken them. -/
structure Handed (ν : Type) (N : ℕ) where
  (name : ν) (d : Vec 6 Fq) (S : Finset (Fin N)) (msg1 : Fin N → Option Bytes) (e2 : Fin N → Option (Fin 308 → Fq))
/-- The state of `toLayer` after the keys: the nonces in order of hand-off, so that a nonce's number is its place in the
list, and its own table of `G`. -/
structure Late (ν : Type) (L : LockField) (N : ℕ) where
  (handed : List (Handed ν N)) (table : Table ν L N)
/-- The number of the nonce of a name, with what `toLayer` keeps for it. -/
def Late.find {L : LockField} {N : ℕ} (st : Late ν L N) (name : ν) : Option (ℕ × Handed ν N) :=
  (st.handed.findIdx? fun r => decide (r.name = name)).bind fun n => (st.handed[n]?).map (n, ·)
/-- What the corrupt holders' shares of `s₁` add in round 2 of a nonce with signers `S` at the challenge `c`:
`∑_{i ∈ S ∩ C} λᵢ (8 c [s₁]ᵢ, 16 A c [s₁]ᵢ)`. -/
def added2 {L : LockField} {N : ℕ} (A : Mat) (C S : Finset (Fin N)) (held : Fin N → Option (KeyShare L N))
    (c : Fin 256 → ℤ) : Vec 5 Fq × Vec 6 Fq :=
  ∑ i ∈ S ∩ C, (8 • scale c (weight S i • ((held i).getD 0).1), 16 • A.app (scale c (weight S i • ((held i).getD 0).1)))
/-- What the corrupt holders' shares of `σᵢ` add to lock `i` in round 3: `∑_{i' ∈ S ∩ C} ∑ₖ cₖ λᵢ' [σᵢ]ᵢ'ₖ`. -/
def added3 {L : LockField} {N : ℕ} (C S : Finset (Fin N)) (held : Fin N → Option (KeyShare L N)) (c : Fin 256 → ℤ) :
    Fin N → L.F := fun i =>
  if i ∈ S then ∑ i' ∈ S ∩ C, ∑ k, c k • (weight S i' • ((held i').getD 0).2 i k) else 0

section Reduction
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ}
/-- The ask `keys`, among the forger's calls. -/
def isKeys : (W H expandA).Q ⊕ Ask ν L N → Bool := Sum.elim (fun _ => false) Ask.isKeys
/-- The keys that an ask `keys` names, or zero. -/
def namedKeys : Option ((W H expandA).Q ⊕ Ask ν L N) → Fin N → Fin L.ℓ → L.F
  | some (.inr (.keys K)) => K
  | _ => 0
/-- How `toLayer` answers before the keys are named: it passes calls of the world on, refuses hand-offs (so no nonce exists
and every round is refused too), and answers `G` from its own table. -/
def early : (x : (W H expandA).Q ⊕ Ask ν L N) → Table ν L N →
    (W H expandA).Prog (Two (W H expandA).R Ask.Reply x × Table ν L N)
  | .inl y, tab => (·, tab) <$> call y
  | .inr (.keys _), tab => pure ((), tab)
  | .inr (.handoff ..), tab => pure (false, tab)
  | .inr (.round1 ..), tab => pure (none, tab)
  | .inr (.round2 ..), tab => pure (none, tab)
  | .inr (.round3 ..), tab => pure (none, tab)
  | .inr (.oracle d j g), tab => oracleAt tab (d, j, g)
/-- The calls of `toLayer`'s second stage: those of the world, and the asks of the signing layer. -/
abbrev LayerProg (N : ℕ) := Prog ((W H expandA).Q ⊕ Layer.Ask L N) (Two (W H expandA).R Layer.Ask.Reply)
/-- How `toLayer` answers after the keys are named. It passes each ask on to the signing layer under the nonce's number,
and refuses a hand-off under a name that was used and a round under a name that has no number. To the messages of rounds 2 and 3 of
the honest signer of lowest index it adds `added2` and `added3` at the challenge of that signer's digest. A call of `G`
is answered from its own table where that has a value, else passed on if the name has a number, else drawn into its own
table. -/
def late (pk : (Rho × Mat) × Vec 6 Fq) (C : Finset (Fin N)) (held : Fin N → Option (KeyShare L N)) :
    (x : (W H expandA).Q ⊕ Ask ν L N) → Late ν L N →
      LayerProg H expandA L N (Two (W H expandA).R Ask.Reply x × Late ν L N)
  | .inl y, st => (·, st) <$> call (R := Two (W H expandA).R Layer.Ask.Reply) (Sum.inl y)
  | .inr (.keys _), st => pure ((), st)
  | .inr (.handoff name d S named coord), st =>
    if (st.find name).isSome then pure (false, st) else do
      let b ← call (R := Two (W H expandA).R Layer.Ask.Reply) (Sum.inr (Layer.Ask.handoff d S named coord))
      pure (b, if b then { st with handed := st.handed ++ [⟨name, d, S, fun _ => none, fun _ => none⟩] } else st)
  | .inr (.round1 name j msg), st =>
    match st.find name with
    | none => pure (none, st)
    | some (n, r) => do
      let o ← call (R := Two (W H expandA).R Layer.Ask.Reply) (Sum.inr (Layer.Ask.round1 n j msg))
      pure (o, if o.isSome then { st with handed := st.handed.set n { r with msg1 := update r.msg1 j (some msg) } } else st)
  | .inr (.round2 name j e), st =>
    match st.find name with
    | none => pure (none, st)
    | some (n, r) => do
      let o ← call (R := Two (W H expandA).R Layer.Ask.Reply) (Sum.inr (Layer.Ask.round2 n j e))
      match o, r.msg1 j with
      | some v, some msg => do
        let mu ← digest (fun x => (pure (H x) : LayerProg H expandA L N Out)) (PK.of pk.1 pk.2) msg
        let c := Wrapped.chal H mu (highOfPacked r.d e)
        pure (some (v + if (r.S \ C).min = (j : WithTop (Fin N)) then added2 pk.1.2 C r.S held c else 0),
          { st with handed := st.handed.set n { r with e2 := update r.e2 j (some e) } })
      | _, _ => pure (o, st)
  | .inr (.round3 name j psi psi'), st =>
    match st.find name with
    | none => pure (none, st)
    | some (n, r) => do
      let o ← call (R := Two (W H expandA).R Layer.Ask.Reply) (Sum.inr (Layer.Ask.round3 n j psi psi'))
      match o, r.msg1 j, r.e2 j with
      | some v, some msg, some e => do
        let mu ← digest (fun x => (pure (H x) : LayerProg H expandA L N Out)) (PK.of pk.1 pk.2) msg
        let c := Wrapped.chal H mu (highOfPacked r.d e)
        pure (some (v.1, v.2 + if (r.S \ C).min = (j : WithTop (Fin N)) then added3 C r.S held c else 0), st)
      | _, _, _ => pure (o, st)
  | .inr (.oracle (name, rest) j g), st =>
    match st.table ((name, rest), j, g), st.find name with
    | some v, _ => pure (v, st)
    | none, some (n, _) => do
      let v ← call (R := Two (W H expandA).R Layer.Ask.Reply) (Sum.inr (Layer.Ask.oracle (n, rest) j g))
      pure (v, st)
    | none, none => do
      let (v, table) ← oracleAt st.table ((name, rest), j, g)
      pure (v, { st with table := table })

/-- **The reduction to the signing layer.** Its first stage runs `B` up to the ask `keys` (answering by `early`) and names
`C` and those keys; it keeps the public key, the place and its table. Its second stage runs `B` on from that place under
`late`. If `B` ends without naming keys, the second stage gives its output. -/
def toLayer (C : Finset (Fin N)) (B : Forger H expandA ν L N) : Layer.Forger H expandA L N where
  σ := Σ pk : (Rho × Mat) × Vec 6 Fq, Path (B pk) × Table ν L N
  first pk := do
    let (w, tab) ← upTo (isKeys H expandA L) (early H expandA L) (B pk) (fun _ => none)
    pure ((C, namedKeys H expandA L (Path.ask (B pk) w)), ⟨pk, w, tab⟩)
  rest x held := Prod.fst <$> (Path.rest (B x.1) x.2.1).serve (late H expandA L x.1 C held) ⟨[], x.2.2⟩
end Reduction

/-! ## The claims -/

/-- **The bare layer reduces to the signing layer.** For fixed corrupt holders `C`, within a set `P` of fewer than `T`
holders, a forger of the bare layer that makes at most `n` hand-offs and `Q` calls of `G` wins no more often than
`toLayer` wins the signing layer, but for `Q/|F|`. The holders' points `1, …, N` must be distinct and nonzero modulo `q`. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (ν : Type) (L : LockField) (N T n Q : ℕ)
    (C P : Finset (Fin N)) (B : Forger H expandA ν L N), B.Bounds n Q → N < q → C ⊆ P → P.card < T →
  let W : World := .plain H expandA
  W.Pr (game H expandA T C P n B) ≤ W.Pr (Layer.game H expandA T (toLayer H expandA L C B)) + Q / Fintype.card L.F
/-- `toLayer` makes no more hand-offs and calls of `G` than the forger that it runs. -/
def Bounded : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (ν : Type) (L : LockField) (N n Q : ℕ)
    (C : Finset (Fin N)) (B : Forger H expandA ν L N), B.Bounds n Q → (toLayer H expandA L C B).Bounds n Q

/-- `D` read modulo 1024, coefficient by coefficient, as the engine's public data holds it. -/
def lowD (d : Vec 6 Fq) : Vec 6 Fq := fun k => (((d k).val % 1024 : ℕ) : Fq)
/-- **The layer reads `D` only modulo 1024.** The offset, the lift, the rounding, the digits, the high bits that a signer
reads and the public test are the same at `D` and at `lowD D`. So the hand-off and the three rounds of the signing layer and
of the bare layer do the same at both. -/
def ReadsLow : Prop := ∀ d : Vec 6 Fq,
  (∀ k, offset (d k) = offset (lowD d k)) ∧ (∀ k x, lift (d k) x = lift (lowD d k) x) ∧ rounded d = rounded (lowD d) ∧
  digits d = digits (lowD d) ∧ highOf d = highOf (lowD d) ∧ highOfPacked d = highOfPacked (lowD d) ∧
  Passes d = Passes (lowD d)
end GyreHelped.Engine.Bare
