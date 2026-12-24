import GyreHelped.Statement.Online
/-! # The signing layer

This file states the protocol that the holders run on attempts that helpers prepared, and its reduction to the online game
with false replies (`GyreHelped.Online`). The preparation and the hand-off are ideal here.

**Holders, signers and the coordinator.** `N` holders keep Shamir shares of degree `T - 1` of `s₁` and of one vector `σᵢ` for
each holder `i` (below), at the points `1, …, N`, with Lagrange weights for the signer set in use. Each holder `i` also knows
a lasting key `Kᵢ`, uniform in `F^ℓ`. A *hand-off* gives one prepared attempt, a *nonce*, to a set `S` of `T` holders and to the
coordinator, as additive shares of `ξ`, `x`, the packed digits `Ē` (five base-16 digits of `E` to an element of `ℤ/q`, so 308
elements), the packed mask `m̄` (the mask `m` shared packed, as the design does: two values to an element,
`m̄_g = m_{2g} + 1024 m_{2g+1}`, so 640 elements for the 1,280 values of `m`; `packMask`), and the *tags* `τᵢ = ⟨Kᵢ, V₀⟩`
for `i ∈ S`, where `V₀` packs `(Ē, ξ, x)`. Each nonce serves one attempt. (The design hands off groups of `κ` lanes at once,
from senders `H'` among `M` helpers of which at most `h` are corrupt; each lane is a nonce here.)

**Signing** takes three rounds. Every message of an honest signer carries a *pad* (the design's masks that sum to zero), and
the pads of the honest signers of `S` under one *digest* sum to zero. The digest of round 1 names the nonce and the formatted
message `M'`, and each later digest adds the coordinator's reply to the round before. So the sum of a round shows only once
every honest signer has sent it under one digest, that is, on one message and one chain of replies. Each honest signer
answers each round of a nonce once.
1. On a message, signer `j` sends its share of `Ē`. The coordinator replies with a sum `Ē*`, from which `j` reads
   `w₁* = (-D - E*) mod 16`, with the five low base-16 digits of each element as `E*`, and the challenge `c*`.
2. It sends its shares of `ψ(c*) = ξ + 8 c* s₁` and of `ψ'(c*) + 16 c* t = x + 16 A c* s₁`, with its Lagrange weight on its
   share of `s₁`. The coordinator replies with `ψ*` and `ψ'*`.
3. If the public test passes on `V* = (Ē*, ψ*, ψ'*)`, it draws a seed `gⱼ` in `F` and sends its share of the packed mask
   `m̄` plus `G(d₃, j, gⱼ)`, where `G` is a random oracle and `d₃` the digest of round 3. Beside it, for each `i ∈ S`, it
   sends its part of *lock* `i`, `[τᵢ] + ∑ₖ c*ₖ λⱼ [σᵢ]ₖ` (a share of the tag, and its weighted shares of `σᵢ`), and adds
   `gⱼ + ⟨Kⱼ, P(c*) - V*⟩` at `i = j` (`lockOf`).
The sum of lock `i` is `gᵢ + ⟨Kᵢ, V(c*) - V*⟩` (`LockSum`) plus what the corrupt parties add, where `V(c*)` packs the true
`(Ē, ψ(c*), ψ'(c*))`. So if the coordinator's replies were true, the locks give every seed and the coordinator removes `G`
from the sum of `m̄`. If a reply was false, the lock of each honest holder hides its seed behind `⟨Kᵢ, V(c*) - V*⟩`, which is
uniform in `F`, and `m̄` stays shut unless the adversary calls `G` at a seed. Anyone computes the signature from `E`, `ψ` and `m`,
which unpacks from `m̄`.

**Lock vectors.** `V(c)` is `pack (Ē, ψ(c), ψ'(c))` for an injective linear map `pack` into `F^ℓ`. Since
`ψ(c) = ξ + ∑ₖ cₖ 8 Xᵏ s₁` and `ψ'(c) = x + ∑ₖ cₖ 16 A Xᵏ s₁ - 16 c t`, linearity gives `V(c) = V₀ + ∑ₖ cₖ Σₖ + P(c)` with the
*key columns* `Σₖ = pack (0, 8 Xᵏ s₁, 16 A Xᵏ s₁)` and `P(c) = pack (0, 0, -16 c t)`. So `⟨Kᵢ, V(c)⟩` is the tag plus
`∑ₖ cₖ σᵢₖ` with `σᵢₖ = ⟨Kᵢ, Σₖ⟩`, plus a public term. The design takes `F = 𝔽_{q^11}`, with the eleven values of `(ψ, ψ')`
at one NTT position as one element and `Ē` as 28 more, which is an injective `pack` into `F^284`, and writes `σᵢ` in the NTT
basis, a fixed invertible linear change of the basis here. The claims hold for every finite field over `ℤ/q` and every
injective `pack`. With `E` coefficient by coefficient the design's map would not be injective, and a reply with the same
packed value and other high bits would open the locks at a false challenge.

**The adversary** runs the network and the coordinator. Having seen `ρ` and `t`, it names a set `C` of at most `T - 1`
corrupt holders and their keys `Kᵢ`, and it is shown their shares of the key. It names `D` for each nonce, and for each
hand-off the shares of the corrupt members of `S` and of the coordinator (the design draws these uniformly, which a forger
may do too). It decides which round each honest signer takes next and with what reply, and calls `G`. A message is
*signed* once every honest member of some `S` has sent round 1 for it. The adversary wins with a signature that the stock
verifier accepts on a message that is not signed.

**What is ideal, and what this file leaves out.**
* The preparation and the hand-off, by an ideal dealer. The coordinator lies here only in signing; its lies in the batch,
  the hand-off and key generation, which key-recovery attacks on weaker forms of the design use, are not covered here;
  the engine's own game and claims (`GyreHelped.Engine`) are stated and proved there (`GyreHelped.engineUnforgeable'`), with static
  corruption and ideal links. `GyreHelped.Statement.Ahead` and `GyreHelped.Statement.Handoff` state the
  circuit's property Ahead and the hand-off's privacy and correctness, and steps 2, 3 and 5 of the proof in `proofs/gyre-helped.md` join them to this game:
  the hand-off gives the honest signers shares that are uniform but for their sum, with the coordinator's and the corrupt
  signers' shares computable from the adversary's view, which is what this game's hand-off does with those as the named
  shares. Labels, MACs and the rule `2|H'| > M + h` (for the sets `H'` of senders among the `M` helpers, at most `h` of them
  corrupt), which give each nonce one hand-off, are in step 3 there
  (`Handoff.Overlap` is their counting step).
* Key generation: a uniform polynomial through each secret, and one key `Kᵢ` for each holder in both its tags and its `σᵢ`.
  The design's check of key generation ties the two; without that tie the key leaks. Additive errors that corrupt helpers
  put on `σᵢ` are known to the adversary and left out.
* The seed `gⱼ`, which the design derives from a private seed of `j` by a pseudorandom function of `(d₃, j)`: since `j`
  answers round 3 of a nonce once, an ideal function gives a fresh uniform seed, as drawn here.
* The pairwise keys from which the pads and the streams come: the pads of distinct digests are independent uniform vectors
  that sum to zero over the honest signers, and the pads that pairs with a corrupt party give are left out, since the
  adversary computes those itself. Digests are the values that they hash.
* So the design's terms for the batch check (`(Q_b + 3 R_k) ε_c`), for ML-KEM (`n_ct Adv^KEM`), for calls of the check's coins
  (`Q_o/q^16`), for guesses and collisions at 256 bits (`(4 Q_o + n_ct²)/2^256 + N_p N_n²/2^257`) and for collisions of the
  digests (`Q_o²/2^512`) do not appear, and one key
  generation is modelled (the design's factor `R_k`).
* In the engine a holder's key may be `Kᵢ + δ` for a `δ` that the adversary knows; that moves the holder's own lock by the
  public `⟨δ, P(c*) - V*⟩`, which the engine's simulator `toBare` subtracts (`GyreHelped.Engine.Statement.Claims`; its
  claim Realizes is proved there).
* Corruption is static, where the design's theorem is adaptive (steps 7 and 8 of its proof), and calls of `G` are classical.

**The claim.** A forger of this game gives a forger of the online game with false replies that wins as often, but for
`Q/|F|`, where `Q` counts all of the forger's calls of `G` (those at seeds that the locks opened too): each call names one
`(d₃, j)` and so can hit one seed. This is at most the design's `(Q_o + Q_s T) q^-11`. The count `n` of hand-offs counts lanes, and is at least the count of attempts. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

/-! ## Locks -/

/-- The field of the locks and the map that puts an attempt's values into it. -/
structure LockField where
  (F : Type) [field : Field F] [fin : Fintype F] [alg : Algebra Fq F]
  (ℓ : ℕ)
  (pack : ((Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) →ₗ[Fq] (Fin ℓ → F))
  (inj : Injective pack)
attribute [instance] LockField.field LockField.fin LockField.alg

variable (L : LockField) (N : ℕ)
/-- `⟨K, v⟩ = ∑ₐ Kₐ vₐ`. -/
def dot (K v : Fin L.ℓ → L.F) : L.F := ∑ a, K a * v a
/-- The key column `Σₖ = pack (0, 8 Xᵏ s₁, 16 A Xᵏ s₁)`. -/
def column (L : LockField) (A : Mat) (s : Pair) (k : Fin 256) : Fin L.ℓ → L.F :=
  L.pack (0, 8 • scale (Pi.single k 1) (modq s.1), 16 • A.app (scale (Pi.single k 1) (modq s.1)))
/-- `σ = (⟨K, Σₖ⟩)ₖ` for the key `K` of one holder. -/
def sigma (L : LockField) (A : Mat) (s : Pair) (K : Fin L.ℓ → L.F) : Fin 256 → L.F := fun k => dot L K (column L A s k)
/-- The public part `P(c) = pack (0, 0, -16 c t)`. -/
def pubPart (L : LockField) (c : Fin 256 → ℤ) (t : Vec 6 Fq) : Fin L.ℓ → L.F := L.pack (0, 0, -(16 • scale c t))

/-! ## Shares, pads and digests -/

/-- A party's additive shares for one nonce, in this order: `ξ`, `x`, the packed digits `Ē`, the packed mask `m̄` (of `m` read modulo
`q`), and the tags `τᵢ`, listed by holder. -/
abbrev Share (L : LockField) (N : ℕ) := Vec 5 Fq × Vec 6 Fq × (Fin 308 → Fq) × (Fin 640 → Fq) × (Fin N → L.F)
/-- A holder's shares of the key: of `s₁`, and of `σᵢ` for each holder `i`. -/
abbrev KeyShare (L : LockField) (N : ℕ) := Vec 5 Fq × (Fin N → Fin 256 → L.F)
/-- What round 3 sends: a share of the packed mask `m̄` under a value of `G`, and one lock for each holder. -/
abbrev Third (L : LockField) (N : ℕ) := (Fin 640 → Fq) × (Fin N → L.F)
/-- The packed digits that are shared and opened: five base-16 digits to an element, `Ē_j = ∑_{i<5} 16^i E_{5j+i}`, so 308
elements for the 1,536 digits. -/
def packE (e : Vec 6 Fq) : Fin 308 → Fq := fun j =>
  ∑ i : Fin 5, if h : 5 * j.val + i.val < 6 * 256 then 16 ^ (i : ℕ) * e ⟨5 * j.val + i.val, h⟩ else 0
/-- The packed mask: two values to an element, `m̄_g = m_{2g} + 1024 m_{2g+1}`, so 640 elements for the 1,280 values of `m`. -/
def packMask (v : Vec 5 Fq) : Fin 640 → Fq := fun g =>
  v ⟨2 * g.val, by have := g.2; omega⟩ + 1024 * v ⟨2 * g.val + 1, by have := g.2; omega⟩
/-- The high bits `w₁ = (-D - E) mod 16` that a signer reads from `D` and packed digits: digit `k` is the base-16 digit of place
`k mod 5` of element `⌊k/5⌋`, read from its value in `[0, q)`, so a false element's digits above those that it holds are
ignored (the lock covers the whole element). -/
def highOfPacked (d : Vec 6 Fq) (y : Fin 308 → Fq) : Vec 6 (ZMod 16) := fun k =>
  -(((d k).val : ZMod 16)) - ((((y ⟨k.val / 5, by have := k.2; omega⟩).val / 16 ^ (k.val % 5) : ℕ)) : ZMod 16)
/-- The digest of round 1: the nonce and the message. -/
abbrev D1 := ℕ × Bytes
/-- The digest of round 2: that of round 1 and the reply `Ē*`. -/
abbrev D2 := ℕ × Bytes × (Fin 308 → Fq)
/-- The digest of round 3: that of round 2 and the replies `ψ*` and `ψ'*`. -/
abbrev D3 := ℕ × Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq

/-- The point of holder `j`: `j + 1`. -/
def point {N : ℕ} (j : Fin N) : Fq := (j.val + 1 : ℕ)
/-- The share at holder `j` of a polynomial with constant term `secret` and higher coefficients `coef`. -/
def shamir {N : ℕ} {M : Type} [AddCommGroup M] [Module Fq M] {k : ℕ} (secret : M) (coef : Fin k → M) (j : Fin N) : M :=
  secret + ∑ i : Fin k, point j ^ (i.val + 1) • coef i
/-- The Lagrange weight at zero of holder `j` among `S`: `∏_{i ∈ S, i ≠ j} i' / (i' - j')` for the points `i'` and `j'`. -/
def weight {N : ℕ} (S : Finset (Fin N)) (j : Fin N) : Fq := ∏ i ∈ S.erase j, point i * (point i - point j)⁻¹
/-- Uniform values for the parties of `P` whose sum over `P` is `target`, and zero elsewhere. With `target = 0` these are
the pads of one digest. -/
def fill {N : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] (P : Finset (Fin N)) (target : Γ) : PMF (Fin N → Γ) :=
  (unif (Fin N → Γ)).map fun p j => if j ∈ P then p j + (if P.min = (j : WithTop (Fin N)) then target - ∑ i ∈ P, p i else 0)
    else 0

/-! ## The game -/

/-- What the adversary asks of the parties. -/
inductive Ask (L : LockField) (N : ℕ)
  /-- A hand-off of a new nonce after the opened value `D` to the holders `S`, with the shares `named` of its corrupt members
  and `coord` of the coordinator. It is refused unless `S` has `T` members. -/
  | handoff (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
  /-- Honest signer `j` takes a message for nonce `n` (counted from 0) and sends round 1. -/
  | round1 (n : ℕ) (j : Fin N) (msg : Bytes)
  /-- Honest signer `j` receives the reply `Ē*` and sends round 2. -/
  | round2 (n : ℕ) (j : Fin N) (e : Fin 308 → Fq)
  /-- Honest signer `j` receives the replies `ψ*` and `ψ'*` and sends round 3 if the test passes on them. -/
  | round3 (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
  /-- A call of `G`. -/
  | oracle (d : D3) (j : Fin N) (g : L.F)
/-- The answers: whether a hand-off is taken, what an honest signer sends (or nothing), and the value of `G`. -/
abbrev Ask.Reply {L : LockField} {N : ℕ} : Ask L N → Type
  | .handoff .. => Bool
  | .round1 .. => Option (Fin 308 → Fq)
  | .round2 .. => Option (Vec 5 Fq × Vec 6 Fq)
  | .round3 .. => Option (Third L N)
  | .oracle .. => Fin 640 → Fq
/-- The asks that hand off a nonce. -/
def Ask.isHandoff {L : LockField} {N : ℕ} : Ask L N → Bool
  | .handoff .. => true
  | _ => false
/-- The calls of `G`. -/
def Ask.isOracle {L : LockField} {N : ℕ} : Ask L N → Bool
  | .oracle .. => true
  | _ => false

/-- A nonce: its `D`, its signers, the shares of all parties, and for each honest signer the message of its round 1, the
reply of its round 2 and the replies of its round 3, once taken. -/
structure NonceRec (L : LockField) (N : ℕ) where
  (d : Vec 6 Fq) (S : Finset (Fin N)) (share : Fin N → Share L N)
  (msg1 : Fin N → Option Bytes) (e2 : Fin N → Option (Fin 308 → Fq)) (v3 : Fin N → Option (Vec 5 Fq × Vec 6 Fq))
/-- The state of a run: the nonces in order of hand-off, the pads drawn so far under each digest, and the table of `G`. -/
structure State (L : LockField) (N : ℕ) where
  (nonces : List (NonceRec L N))
  (pads1 : D1 → Option (Fin N → Fin 308 → Fq)) (pads2 : D2 → Option (Fin N → Vec 5 Fq × Vec 6 Fq))
  (pads3 : D3 → Option (Fin N → Third L N)) (table : D3 × Fin N × L.F → Option (Fin 640 → Fq))
/-- The empty state. -/
def State.empty {L : LockField} {N : ℕ} : State L N := ⟨[], fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
/-- The message `msg` is signed: every honest member of the signers of some nonce has sent round 1 for it. -/
def State.Signed {L : LockField} {N : ℕ} (st : State L N) (C : Finset (Fin N)) (msg : Bytes) : Prop :=
  ∃ r ∈ st.nonces, ∀ j ∈ r.S \ C, r.msg1 j = some msg
/-- The pads under a digest: those in the table, or fresh ones that sum to zero over `P`. -/
def padAt {N : ℕ} {Q : Type} {R : Q → Type} {K Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] (P : Finset (Fin N))
    (tab : K → Option (Fin N → Γ)) (k : K) : Prog Q R ((Fin N → Γ) × (K → Option (Fin N → Γ))) :=
  match tab k with
  | some p => pure (p, tab)
  | none => do let p ← sample (fill P 0); pure (p, update tab k (some p))
/-- The value of `G` at a point: the one in the table, or a fresh uniform one. -/
def oracleAt {Q : Type} {R : Q → Type} {K : Type} (tab : K → Option (Fin 640 → Fq)) (k : K) :
    Prog Q R ((Fin 640 → Fq) × (K → Option (Fin 640 → Fq))) :=
  match tab k with
  | some v => pure (v, tab)
  | none => do let v ← sample (unif (Fin 640 → Fq)); pure (v, update tab k (some v))

/-- What honest signer `j` of `S` sends in lock `i` before its pad, from its share of the nonce, its key share, its key `Kⱼ` and
seed `g`, the challenge `c`, `t` and the packed claimed values `v = V*`: `[τᵢ] + ∑ₖ cₖ λⱼ [σᵢ]ₖ`, and `g + ⟨Kⱼ, P(c) - V*⟩` at
`i = j`. Locks of holders outside `S` are zero. -/
def lockOf (L : LockField) {N : ℕ} (S : Finset (Fin N)) (j : Fin N) (sh : Share L N) (key : KeyShare L N)
    (Kj : Fin L.ℓ → L.F) (g : L.F) (c : Fin 256 → ℤ) (t : Vec 6 Fq) (v : Fin L.ℓ → L.F) : Fin N → L.F := fun i =>
  if i ∈ S then sh.2.2.2.2 i + (∑ k, c k • (weight S j • key.2 i k)) + (if i = j then g + dot L Kj (pubPart L c t - v) else 0)
  else 0

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (H : Bytes → Out)
  (L : LockField) {N : ℕ} (T : ℕ) (A : Mat) (s : Pair) (pk : PK) (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
/-- The ideal hand-off and the honest holders, as one host. Honest signers act only on asks that name them. -/
def parties : (x : Q₀ ⊕ Ask L N) → State L N → Prog Q R (Two R₀ Ask.Reply x × State L N)
  | .inl y, st => (·, st) <$> up y
  | .inr (.handoff d S named coord), st =>
    if S.card ≠ T then pure (false, st) else do
      let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16))); let e ← sample maskKey
      let x := scaled A xi (image A e) u
      let E := packE (digits d (rounded d x u))
      let total : Share L N := (xi, x, E, packMask (modq e.1), fun i => dot L (K i) (L.pack (E, xi, x)))
      let share ← sample (fill (S \ C) (total - (∑ c ∈ S ∩ C, named c) - coord))
      pure (true, { st with nonces := st.nonces ++ [⟨d, S, share, fun _ => none, fun _ => none, fun _ => none⟩] })
  | .inr (.round1 n j msg), st =>
    match st.nonces[n]? with
    | some r => if j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none then do
        let (p, pads) ← padAt (r.S \ C) st.pads1 (n, msg)
        pure (some ((r.share j).2.2.1 + p j),
          { st with nonces := st.nonces.set n { r with msg1 := update r.msg1 j (some msg) }, pads1 := pads })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.round2 n j e), st =>
    match st.nonces[n]? with
    | some r =>
      match r.msg1 j with
      | some msg => if r.e2 j = none then do
          let mu ← digest (fun x => (pure (H x) : Prog Q R Out)) pk msg
          let c := Wrapped.chal H mu (highOfPacked r.d e)
          let w := weight r.S j • (key j).1
          let (p, pads) ← padAt (r.S \ C) st.pads2 (n, msg, e)
          pure (some (((r.share j).1 + 8 • scale c w, (r.share j).2.1 + 16 • A.app (scale c w)) + p j),
            { st with nonces := st.nonces.set n { r with e2 := update r.e2 j (some e) }, pads2 := pads })
        else pure (none, st)
      | none => pure (none, st)
    | none => pure (none, st)
  | .inr (.round3 n j psi psi'), st =>
    match st.nonces[n]? with
    | some r =>
      match r.msg1 j, r.e2 j with
      | some msg, some e => if r.v3 j = none then do
          let mu ← digest (fun x => (pure (H x) : Prog Q R Out)) pk msg
          let w1 := highOfPacked r.d e
          let c := Wrapped.chal H mu w1
          let st := { st with nonces := st.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) } }
          if Passes r.d (image A s) c (w1, psi, psi') then do
            let g ← sample (unif L.F)
            let (mask, table) ← oracleAt st.table ((n, msg, e, psi, psi'), j, g)
            let (p, pads) ← padAt (r.S \ C) st.pads3 (n, msg, e, psi, psi')
            let lock := lockOf L r.S j (r.share j) (key j) (K j) g c (image A s) (L.pack (e, psi, psi'))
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
/-- The world of fixed functions `H` and ExpandA. -/
abbrev W : World := .plain H expandA
/-- A forger in two stages. Having seen `ρ`, `A` and `t`, and with no call of `G`, it names the corrupt holders and their keys `Kᵢ`. Shown their
shares of the key (none for an honest holder), it runs the network and the coordinator, and outputs a message and a
signature. -/
structure Forger (L : LockField) (N : ℕ) where
  (σ : Type) (first : (Rho × Mat) × Vec 6 Fq → (W H expandA).Prog ((Finset (Fin N) × (Fin N → Fin L.ℓ → L.F)) × σ))
  (rest : σ → (Fin N → Option (KeyShare L N)) →
    Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig))
/-- The forger makes at most `n` hand-offs and at most `Q` calls of `G`. -/
def Forger.Bounds {H : Bytes → Out} {expandA : Rho → Mat} {L : LockField} {N : ℕ} (B : Forger H expandA L N) (n Q : ℕ) :
    Prop :=
  ∀ x held, (B.rest x held).Calls (Sum.elim (fun _ => false) Ask.isHandoff) n ∧
    (B.rest x held).Calls (Sum.elim (fun _ => false) Ask.isOracle) Q
end Game

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The game, under a key with the distribution of FIPS 204. A forger that names `T` or more corrupt holders loses. Each
secret, `s₁` and each `σᵢ`, is the constant term of a uniform polynomial of degree `T - 1`, and the keys of honest holders
are uniform. -/
def game {L : LockField} {N : ℕ} (T : ℕ) (B : Forger H expandA L N) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s
  let ((C, named), x) ← B.first (a, t)
  if T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin N → Fin L.ℓ → L.F))
    let K : Fin N → Fin L.ℓ → L.F := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin N → Fin (T - 1) → Fin 256 → L.F))
    let key : Fin N → KeyShare L N := fun j => (shamir (modq s.1) c1 j, fun i => shamir (sigma L a.2 s (K i)) (cσ i) j)
    let ((m, σ), st) ← (B.rest x fun j => if j ∈ C then some (key j) else none).serve
      (parties (fun y => call y) H L T a.2 s (PK.of a t) C K key) State.empty
    pure ((← accepts (W H expandA).hash 55 (PK.of a t) m σ) ∧ ¬ st.Signed C m)
end Game

/-! ## The reduction -/

/-- What the reduction keeps for a nonce: its `D`, signers and the shares that the adversary named, the progress of each
honest signer as in the game, what each honest signer sent in each round, the high bits of the online attempt once round 1
sums, and the opening of the online attempt (the values at `c*` and the mask, if any) once round 2 sums. -/
structure SimNonce (L : LockField) (N : ℕ) where
  (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
  (msg1 : Fin N → Option Bytes) (e2 : Fin N → Option (Fin 308 → Fq)) (v3 : Fin N → Option (Vec 5 Fq × Vec 6 Fq))
  (sent1 : Fin N → Fin 308 → Fq) (sent2 : Fin N → Vec 5 Fq × Vec 6 Fq) (sent3 : Fin N → Third L N)
  (w1 : Option (Vec 6 (ZMod 16))) (opened : Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ)))
/-- The state of the reduction: its nonces, and its own table of `G`. -/
structure Sim (L : LockField) (N : ℕ) where
  (nonces : List (SimNonce L N)) (table : D3 × Fin N × L.F → Option (Fin 640 → Fq))
/-- The sum of the shares that the corrupt members and the coordinator hold. -/
def SimNonce.corrupt {L : LockField} {N : ℕ} (r : SimNonce L N) (C : Finset (Fin N)) : Share L N :=
  (∑ c ∈ r.S ∩ C, r.named c) + r.coord

section Simulator
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (pk : (Rho × Mat) × Vec 6 Fq)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)
/-- The calls of the reduction: those of the world, and the asks of the online game. -/
abbrev SimProg := Prog ((W H expandA).Q ⊕ Online.Ask) (Two (W H expandA).R Online.Ask.Reply)
/-- How the reduction answers one ask. It knows no key and no honest share. A round that does not yet sum is answered with
uniform values. The round-1 message that makes round 1 sum starts the online attempt and sends what the honest total `Ē`
(less the named shares) lacks. The round-2 message that makes round 2 sum opens the online attempt at the high bits that
the reply gives, and sends what the honest totals lack. At round 3 the locks of corrupt holders are sums of values that
the adversary knows. If the replies were true, the reduction draws the honest seeds and masks the true packed mask
`m̄` with `G` at them; otherwise the honest locks and the sum of `m̄` are uniform. A reply of round 1 that is false but keeps
the high bits opens the online attempt at its true bits, and the mask that the online game then gives stays unused, since the lock is shut. -/
def simulator : (x : (W H expandA).Q ⊕ Ask L N) → Sim L N → SimProg H expandA (Two (W H expandA).R Ask.Reply x × Sim L N)
  | .inl y, st => (·, st) <$> call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inl y)
  | .inr (.handoff d S named coord), st =>
    if S.card ≠ T then pure (false, st) else do
      let _ ← call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inr (Online.Ask.nonce d))
      pure (true, { st with nonces := st.nonces ++
        [⟨d, S, named, coord, fun _ => none, fun _ => none, fun _ => none, 0, 0, 0, none, none⟩] })
  | .inr (.round1 n j msg), st =>
    match st.nonces[n]? with
    | some r => if j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none then do
        let others := (r.S \ C).erase j
        let (out, w1) ← if ∀ i ∈ others, r.msg1 i = some msg then do
            let w ← call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inr (Online.Ask.attempt n msg))
            let w1 := w.getD 0
            pure (packE (digits r.d w1) - (r.corrupt C).2.2.1 - ∑ i ∈ others, r.sent1 i, some w1)
          else do pure (← sample (unif (Fin 308 → Fq)), r.w1)
        pure (some out, { st with nonces := (st.nonces.set n
          { r with msg1 := update r.msg1 j (some msg), sent1 := update r.sent1 j out, w1 := w1 }) })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.round2 n j e), st =>
    match st.nonces[n]? with
    | some r =>
      match r.msg1 j with
      | some msg => if r.e2 j = none then do
          let others := (r.S \ C).erase j
          let (out, opened) ← if ∀ i ∈ others, r.msg1 i = some msg ∧ r.e2 i = some e then do
              let o ← call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inr (Online.Ask.reveal n (highOfPacked r.d e)))
              let ((psi, psi'), mo) := o.getD (0, none)
              let mu ← digest (fun x => (pure (H x) : SimProg H expandA Out)) (PK.of pk.1 pk.2) msg
              let c := Wrapped.chal H mu (highOfPacked r.d e)
              let keyPart : Vec 5 Fq × Vec 6 Fq := ∑ i ∈ r.S ∩ C,
                (8 • scale c (weight r.S i • (held i).1), 16 • pk.1.2.app (scale c (weight r.S i • (held i).1)))
              let total := (psi, psi' + 16 • scale c pk.2) - keyPart - ((r.corrupt C).1, (r.corrupt C).2.1)
              pure (total - ∑ i ∈ others, r.sent2 i, some ((psi, psi'), mo))
            else do pure (← sample (unif (Vec 5 Fq × Vec 6 Fq)), r.opened)
          pure (some out, { st with nonces := (st.nonces.set n
            { r with e2 := update r.e2 j (some e), sent2 := update r.sent2 j out, opened := opened }) })
        else pure (none, st)
      | none => pure (none, st)
    | none => pure (none, st)
  | .inr (.round3 n j psi psi'), st =>
    match st.nonces[n]? with
    | some r =>
      match r.msg1 j, r.e2 j with
      | some msg, some e => if r.v3 j = none then do
          let mu ← digest (fun x => (pure (H x) : SimProg H expandA Out)) (PK.of pk.1 pk.2) msg
          let w1' := highOfPacked r.d e
          let c := Wrapped.chal H mu w1'
          let r := { r with v3 := update r.v3 j (some (psi, psi')) }
          if Passes r.d pk.2 c (w1', psi, psi') then do
            let honest := r.S \ C
            let others := honest.erase j
            let d3 : D3 := (n, msg, e, psi, psi')
            let (out, table) ← if ∀ i ∈ others, r.msg1 i = some msg ∧ r.e2 i = some e ∧ r.v3 i = some (psi, psi') then do
                let ((psiT, psi'T), mo) := r.opened.getD (0, none)
                let Vc := L.pack (packE (digits r.d (r.w1.getD 0)), psiT, psi'T)
                let lockCorrupt (i : Fin N) : L.F := (∑ i' ∈ r.S ∩ C, ∑ k, c k • (weight r.S i' • (held i').2 i k)) +
                  (r.corrupt C).2.2.2.2 i
                let corruptLock (i : Fin N) : L.F := dot L (K i) (Vc - pubPart L c pk.2) - lockCorrupt i
                if L.pack (e, psi, psi') = Vc then do
                  let g ← sample (unif (Fin N → L.F))
                  let fresh ← sample (unif (Fin N → Fin 640 → Fq))
                  let G (i : Fin N) : Fin 640 → Fq := (st.table (d3, i, g i)).getD (fresh i)
                  let table := fun (k : D3 × Fin N × L.F) =>
                    if k.1 = d3 ∧ k.2.1 ∈ honest ∧ k.2.2 = g k.2.1 then some (G k.2.1) else st.table k
                  let total : Third L N := (packMask (modq (mo.getD 0)) - (r.corrupt C).2.2.2.1 + ∑ i ∈ honest, G i,
                    fun i => if i ∈ r.S then (if i ∈ C then corruptLock i else g i - lockCorrupt i) else 0)
                  pure (total - ∑ i ∈ others, r.sent3 i, table)
                else do
                  let u ← sample (unif (Third L N))
                  let total : Third L N := (u.1, fun i => if i ∈ r.S then (if i ∈ C then corruptLock i else u.2 i) else 0)
                  pure (total - ∑ i ∈ others, r.sent3 i, st.table)
              else do pure (← sample (unif (Third L N)), st.table)
            pure (some out, { nonces := st.nonces.set n { r with sent3 := update r.sent3 j out }, table := table })
          else pure (none, { st with nonces := st.nonces.set n r })
        else pure (none, st)
      | _, _ => pure (none, st)
    | none => pure (none, st)
  | .inr (.oracle d j g), st => do
    let (v, table) ← oracleAt st.table (d, j, g)
    pure (v, { st with table := table })
end Simulator

section Claims
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The forger of the online game with false replies. It runs `B` once. It draws the corrupt holders' shares of the key
uniformly, which with at most `T - 1` of them is their true law, and answers the rest by `simulator`. A forger that names `T`
or more corrupt holders loses the game, and the reduction then gives up. -/
def toOnline {L : LockField} {N : ℕ} (T : ℕ) (B : Forger H expandA L N) : Online.Forger H expandA := fun pk => do
  let ((C, K), x) ← (B.first pk).via fun y => call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inl y)
  if T ≤ C.card then pure ([], ⟨[], 0, fun _ => false⟩) else do
    let held ← sample (unif (Fin N → KeyShare L N))
    Prod.fst <$> (B.rest x fun j => if j ∈ C then some (held j) else none).serve
      (simulator H expandA L T pk C K held) ⟨[], fun _ => none⟩

/-- **The layer reduces to the online game with false replies.** A forger of the signing layer that makes at most `n`
hand-offs and `Q` calls of `G` gives a forger of the online game that wins as often, but for `Q/|F|`. The holders' points
`1, …, N` must be distinct and nonzero modulo `q`. -/
def Reduces : Prop := ∀ (L : LockField) (N T n Q : ℕ) (B : Forger H expandA L N), B.Bounds n Q → N < q →
  let W : World := .plain H expandA
  W.Pr (game H expandA T B) ≤ W.Pr (Online.game H expandA (toOnline H expandA T B)) + Q / Fintype.card L.F
/-- The online forger starts at most one attempt for each hand-off. -/
def StartsFew : Prop := ∀ (L : LockField) (N T n Q : ℕ) (B : Forger H expandA L N), B.Bounds n Q →
  Online.Starts H expandA (toOnline H expandA T B) n
/-- **At most one signature for each hand-off.** The forger of the stock signer that the bounds below use, which runs
`toOnline` and then `Online.toWrapped`, asks the signing oracle at most `n` times for a forger of this game that makes at
most `n` hand-offs. Here `lock` is the lock field and `L` the stock signer's count of passes. -/
def Asks : Prop := ∀ (lock : LockField) (N T n Q L : ℕ) (B : Forger H expandA lock N), B.Bounds n Q →
  ∀ pk, (prep.toStock H expandA L (Online.toWrapped H expandA (toOnline H expandA T B)) pk).Calls Sum.isRight n
end Claims

/-- **Unforgeability of the signing layer**, for every function in place of the hash and of ExpandA, with static corruption and
classical calls of `G`, for `N < q`. A forger that makes at most `n` hand-offs and `Q` calls of `G` gives a forger of the stock signer with
`L ≥ 6` passes and `t` given. The loss is three terms of decision MLWE at the masks' distribution for each hand-off (each with
its sign, one subtracted), `n` times majority Gyre's statistical term (its mean over a uniform matrix is under `2^-394`; for a fixed ExpandA
its size is a premise on that function), `n/2^299` for capped loops, and `Q/|F|`. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (lock : LockField) (N T n Q L : ℕ)
    (B : Forger H expandA lock N), B.Bounds n Q → N < q → 6 ≤ L →
  let W : World := .plain H expandA
  let B₁ := toOnline H expandA T B
  let B₂ := Online.toWrapped H expandA B₁
  W.Pr (game H expandA T B) ≤ W.euf65 true L (prep.toStock H expandA L B₂) +
    ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true B₁ τ) -
      W.mlwe maskKey (Online.lieTest H expandA false B₁ τ) + W.mlwe maskKey (prep.test H expandA L B₂ τ)) +
    n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + Q / Fintype.card lock.F


/-- **The same onto ML-DSA-65's own MLWE** (rung 2): each MLWE term is one of ML-DSA-65's own instance, for the distinguisher
that adds a fresh widening to its sample. -/
def Unforgeable65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (lock : LockField) (N T n Q L : ℕ)
    (B : Forger H expandA lock N), B.Bounds n Q → N < q → 6 ≤ L →
  let W : World := .plain H expandA
  let B₁ := toOnline H expandA T B
  let B₂ := Online.toWrapped H expandA B₁
  W.Pr (game H expandA T B) ≤ W.euf65 true L (prep.toStock H expandA L B₂) +
    ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true B₁ τ)) -
      W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false B₁ τ)) +
      W.mlwe65 (Ladder.widenM widening (prep.test H expandA L B₂ τ))) +
    n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + Q / Fintype.card lock.F

/-- **The locks sum as they should.** Let the shares of a nonce add up over `S` and the coordinator to its true tags, let the key
shares be those of the game's polynomials, and let `|S| = T` with distinct nonzero points. Then for each `i ∈ S` the parts of
lock `i` that the members of `S` send, with the coordinator's share of `τᵢ`, sum to `gᵢ + ⟨Kᵢ, V(c) - v⟩`, where `V(c)` packs
`(Ē, ψ(c), ψ'(c))` and `v` packs the coordinator's replies. So on true replies every lock gives its seed. -/
def LockSum : Prop := ∀ (L : LockField) (N T : ℕ) (A : Mat) (s : Pair) (K : Fin N → Fin L.ℓ → L.F) (S : Finset (Fin N))
    (xi : Vec 5 Fq) (x : Vec 6 Fq) (E : Fin 308 → Fq) (share : Fin N → Share L N) (coord : Share L N)
    (c1 : Fin (T - 1) → Vec 5 Fq) (cσ : Fin N → Fin (T - 1) → Fin 256 → L.F) (c : Fin 256 → ℤ) (v : Fin L.ℓ → L.F)
    (g : Fin N → L.F),
  N < q → S.card = T → (∀ i ∈ S, (∑ j ∈ S, (share j).2.2.2.2 i) + coord.2.2.2.2 i = dot L (K i) (L.pack (E, xi, x))) →
  let key : Fin N → KeyShare L N := fun j =>
    (shamir (modq s.1) c1 j, fun i => shamir (sigma L A s (K i)) (cσ i) j)
  ∀ i ∈ S, (∑ j ∈ S, lockOf L S j (share j) (key j) (K j) (g j) c (image A s) v i) + coord.2.2.2.2 i =
    g i + dot L (K i) (L.pack (E, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)) - v)
end GyreHelped.Layer
