import Freshet.Statement.Core
import Freshet.Statement.Locks
import Common.Tools.RingSlots
/-! # Freshet: the views

`N` validators run consensus in views. A view has two votes. A quorum of `T = N - f` notarize votes on one block makes a
*notarization*, and a quorum of finalize votes makes the block final. Here the finalization is one stock ML-DSA-65
signature under a key that serves the `L` views of its *terms*, assembled from the finalize votes of one view.

For each view a dealing gave four polynomials in two variables (`Statement.Locks`). A block `M` of view `v` has the
digest `dig = G(tab ‖ M)`, over the party's own table `tab`, and the multipliers `(α₁, α₂) = G(dig)`, and `Φ = Φ₀ + α₁ Φ₁ + α₂ Φ₂`.
* *Notarize vote* of party `i`, at most one a view: the row `Φ(x_i, Y)`, a tag `G(dig, i, j, Φ(x_j, x_i))` for each party
  `j`, and the check `chk_i = G(dig, i, Φ(0, x_i))`, signed with the block and `tab` by `i`'s identity key.
* *Notarization*: `M`, a polynomial `φ` of degree at most `f`, and `T` distinct listed parties, each with the check
  `G(dig, j, φ(x_j))` and its signature.
* *Finalize vote* of party `i`, at most one a view, on a notarization that passes: the salt `G(dig, φ)` of 48 bytes, the
  challenge of the key whose terms cover `v` on the message `salt ‖ body M` and the nonce of `v`, and then the row
  `Ψ(x_i, Y)`, tags, the check `G(dig, i, Ψ(0, x_i))` and the party's share of the response under the pad
  `G(dig, i, Ψ(0, x_i))`.
A *finalization* is a salt and a signature that the stock verifier accepts for `salt ‖ body M` under the key.

A *block* here is the specification's message `M` of a view, which names the view and the proposal. Its *body* is the part that
a finalization signs, and the whole block enters `dig`. In the specification and the code a block is its body (`body M = M`).
The other case serves the dealing's reduction, which puts the number of a session in front of each block, so that sessions
that serve the same views of the chain share one run of this game. A block follows from its body and its key
(`block_body`). This says only that under one key no two blocks have one body, so the part outside the body holds no more
than the key's number gives. A body that is a digest of the block is no instance, and no program runs `block`.

Each key and each nonce is the sum of the lots of several dealers, at least one of them honest. The game plays one honest
lot for each, as the core does (`Statement.Core`), and leaves the others to the adversary as offsets. A lot is shared
*packed*: `ν` of the five ring elements of its first part lie at fixed points (*slots*) of one polynomial of degree
`e = f + ν - 1` modulo `q`, so the `f` corrupt parties' shares are uniform whatever the lot holds, and with the lot they
fix the honest shares (`shareOf`). A party's share of the response is `X^g [y]_i + c X^r [s₁]_i`.

**The adversary** corrupts a set `C` of exactly `f` of `N ≥ 3f + 1` parties from the start (fewer is a special case). It is
the network, the coordinator and the application: it fixes each key with an offset, shows the nonces of a key with their
rotations, then gives each honest party its table of the key after seeing the commitments: for each view the number of
its nonce, or none, and the nonce's `w₁` (honest parties test only that the numbers rise), gives the known part of each view's polynomials, and asks honest parties for votes. It calls `H`
and `G`. The claims on this game, its reduction to the core and the probability of Lemma 3, are in
`Statement.Reduction` and `Statement.Claims`, and `Freshet.Main` holds their theorems. The adversary wins with a
finalization under key `κ` for a block `M` of a view in `κ`'s terms if fewer than `D = N - 2f` honest parties sent a finalize vote on `M` (`fewFinal` in `game`), or, for the weaker claim, a notarize vote on `M`
(`fewNotarize`).
`D` honest votes and the `f` corrupt ones make the quorum `T` on which the safety of consensus rests.

**What the model leaves out.**
* The dealing of lots is ideal. The game of Freshet's dealing, with lots packed at degree `e`, the tests of degree for lots
  and rows, the spares and the table, is `Freshet.Dealing`, whose joined theorem reduces it to this game
  (it has no step for complaints, and the head of lean/Freshet/Dealing/Statement/Game.lean says why). Rotations and offsets are the adversary's, which only helps it.
* The view's polynomials have the distribution of Lemma 1: the adversary gives their whole known part as coefficients of the dealt
  shape, and the free part `Z(X) Z(Y) φ` is uniform (`Locks.DealtLaw`, `Locks.Fibre`). A known part that a real dealing
  fixes only after the honest points at `C` are seen is a special case.
* Identity signatures and links are ideal: an honest party's notarize vote is what the game recorded, and a corrupt
  party's is whatever the adversary lists. The key's card and its vouches are not modelled: the forgery names one of the
  game's keys.
* A party's table gives view `v` of key `v / L` at most one nonce of that key; the numbers rise with the views, which
  the party tests. A view that a party's table leaves out is voted with lists by that party, outside this game. Two
  parties with one `tab` hold one table, and all full digests in the views of one key have one `tab` (`Locks.OneTable`), so no
  nonce serves two of them (`Locks.OneNonce`).
* The game knows keys and views, and no sessions. The game of the dealing (`Freshet.Dealing`) lets sessions
  overlap. Its reduction gives each session keys and views of its own in this game, so it pays the locks' loss once for
  one list of parties. This needs tables that name their session, by numbers in their entries or by the digest of the plan.
* On a chain `M` holds the digest of the block's header. The step from the header to `M`, and collisions of that digest,
  lie outside all claims.
* Progress (Theorem 2 of proofs/freshet.md: that honest parties finalize) is not claimed here.
* The salt stands in front of the body under the empty context, the form of the specification and the code.
  No argument changes if it stands in the context string.
* Corruption is static, nothing is erased, the hashes are classical random oracles, tags and checks are whole outputs of
  `G` where the design cuts them short, and running time is not counted. Nullify votes and the rules of consensus are not
  modelled, so an honest party finalizes any notarization that passes, once a view.
* The entries of a table are typed on all numbers of keys for ease, and a reduction looks up a call of `G(table, …)` by
  equality of such functions. So costs are meant for tables that are given as finite lists. `view` and `body` are any
  functions, which the reduction to the core runs. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function

/-- The parameters: `N` parties with their points in the lock's field `F`, the corrupt set `C`, `f`, the number `U` of
keys, the core signer `S` whose `cap` is the number `L` of views of a key, the number `ν` of values in one sharing
polynomial, the type of tags, the view named by a block, the body of a block, and the block with a given body under a
given key. -/
structure Setting where
  (N f U ν : ℕ) (C : Finset (Fin N)) (S : Signer)
  (F : Type) [fieldF : Field F] [finF : Fintype F] [decF : DecidableEq F]
  (x : Fin N → F)
  (Tag : Type) [finTag : Fintype Tag] [neTag : Nonempty Tag]
  (view : Bytes → ℕ) (body : Bytes → Bytes) (block : ℕ → Bytes → Bytes)
  (block_body : ∀ M, block (view M / S.cap) (body M) = M)
attribute [instance] Setting.fieldF Setting.finF Setting.decF Setting.finTag Setting.neTag

namespace Setting
variable (St : Setting)
/-- Views of one key. -/
abbrev L : ℕ := St.S.cap
/-- A quorum. -/
def T : ℕ := St.N - St.f
/-- Honest votes that make a quorum with the corrupt ones. -/
def D : ℕ := St.N - 2 * St.f
/-- Sharing polynomials for each coefficient: `⌈5/ν⌉`. -/
def Gp : ℕ := (5 + St.ν - 1) / St.ν
/-- The sizes that the claims need. -/
def Valid : Prop := 3 * St.f + 1 ≤ St.N ∧ St.C.card = St.f ∧ Function.Injective St.x ∧ (∀ i, St.x i ≠ 0) ∧
  1 ≤ St.ν ∧ St.ν ≤ 5 ∧ St.ν ≤ St.N - 2 * St.f ∧ St.N + St.ν < Common.q ∧ 1 ≤ St.L
end Setting

variable {St : Setting}

/-! ## Packed shares -/
/-- A party's share of a lot: `⌈5/ν⌉` ring elements. -/
abbrev Share (St : Setting) := Vec St.Gp Fq
/-- The point of party `i` modulo `q` is `i + 1`, and slot `u` is at `-(u + 1)`. -/
def ptq (i : Fin St.N) : Fq := ((i : ℕ) + 1 : ℕ)
def slotq (u : Fin St.ν) : Fq := -(((u : ℕ) + 1 : ℕ) : Fq)
/-- The points through which a sharing polynomial is interpolated: the slots and the corrupt parties, `e + 1` in all. -/
def basePts (St : Setting) : Finset Fq := (univ.image (slotq (St := St))) ∪ St.C.image ptq
/-- The Lagrange basis polynomial of the point `p` of `basePts` at `z`. -/
def lagq (St : Setting) (p z : Fq) : Fq := ∏ p' ∈ (basePts St).erase p, (z - p') / (p - p')
/-- The value that slot `u` of polynomial `m` holds: coefficient `j` of ring element `m ν + u` of the lot's first part. -/
def slotVal (v : Vec 5 Fq) (m : ℕ) (u : Fin St.ν) (j : Fin 256) : Fq :=
  if h : m * St.ν + u < 5 then v (finProdFinEquiv (⟨m * St.ν + u, h⟩, j)) else 0
/-- **The share of party `i`** of a lot with first part `v`, when the corrupt parties hold `coins`: the value at `i` of the
polynomial of degree `e` through the slots and the corrupt points. -/
def shareOf (v : Vec 5 Fq) (coins : St.C → Share St) (i : Fin St.N) : Share St := fun idx =>
  ∑ u : Fin St.ν, lagq St (slotq u) (ptq i) * slotVal v idx.divNat u idx.modNat +
    ∑ c : St.C, lagq St (ptq c.1) (ptq i) * coins c idx

/-! ## Oracles -/
/-- The inputs of `G`, the protocol's hash, by label: the digest `tab` of a table over its entries, for one key or several,
and what else the table holds (`extra`: in the protocol the number of parties, the plan's digest, the terms, the base
and the shifts), the block's digest, multipliers, tag (for lock 0 or 1), check, the check of the second lock (`key`),
salt and pad. The entries `ents` are meant as a finite list, with no entry for all but finitely many keys. -/
inductive GIn (St : Setting)
  | table (extra : Bytes) (ents : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) | digest (M : Bytes) | mult (dig : Dig)
  | tag (dig : Dig) (second : Bool) (i j : Fin St.N) (v : St.F)
  | check (dig : Dig) (i : Fin St.N) (v : St.F) | key (dig : Dig) (i : Fin St.N) (v : St.F)
  | salt (dig : Dig) (φ : Fin (St.f + 1) → St.F) | pad (dig : Dig) (i : Fin St.N) (v : St.F)
abbrev GIn.Ans : GIn St → Type
  | .table .. => Dig | .digest _ => Dig | .mult _ => Fin 2 → St.F | .tag .. => St.Tag | .check .. => Fin 32 → Fin 256
  | .key .. => Fin 24 → Fin 256 | .salt .. => Core.Salt | .pad .. => Share St
/-- The random oracles: `H` of FIPS 204 and `G`. -/
inductive Point (St : Setting) | h (x : Bytes) | g (z : GIn St)
abbrev Point.Ans : Point St → Type | .h _ => Out | .g z => z.Ans
/-- Each answer of `G` is uniform. -/
def GIn.law : (z : GIn St) → PMF z.Ans
  | .table .. => unif Dig | .digest _ => unif Dig | .mult _ => unif (Fin 2 → St.F) | .tag .. => unif St.Tag | .check .. => unif (Fin 32 → Fin 256)
  | .key .. => unif (Fin 24 → Fin 256) | .salt .. => unif Core.Salt | .pad .. => unif (Share St)
def Point.law : (z : Point St) → PMF z.Ans | .h _ => unif Out | .g z => z.law
abbrev O (St : Setting) := Prog (Point St) Point.Ans
def hashH (x : Bytes) : O St Out := call (Point.h x)
def hashG (z : GIn St) : O St z.Ans := call (Point.g z)

/-! ## Votes and states -/
/-- A notarize vote: the row, a tag for each party and the check. -/
structure Vote1 (St : Setting) where (row : St.F → St.F) (tags : Fin St.N → St.Tag) (chk : Fin 32 → Fin 256)
set_option maxRecDepth 4000 in
/-- A finalize vote: the row of the second lock, tags, its check and the ciphertext of the share. -/
structure Vote3 (St : Setting) where
  (row : St.F → St.F) (tags : Fin St.N → St.Tag) (check : Fin 24 → Fin 256) (ct : Share St)
/-- A key: the honest lot's first and second parts, its rotation, the key vector, and the corrupt parties' shares. -/
structure Key (St : Setting) where (s : Pair) (r : ZMod 512) (t : Vec 6 Fq) (coins : St.C → Share St)
/-- A nonce: the honest lot, its rotation and the corrupt parties' shares. -/
structure Nonce (St : Setting) where (y : Pair) (g : ZMod 512) (coins : St.C → Share St)
/-- The keys, the nonces of the keys whose table was shown, each honest party's table of each key (for each view the number of its nonce with a `w₁`, or none,
as the coordinator gave it, and its digest `tab`), the polynomials `Φ₀, Φ₁, Φ₂, Ψ` of each dealt view, and the records of
honest votes: the block, digest and check of each notarize vote, and the block of each finalize vote. -/
structure State (St : Setting) where
  (keys : ℕ → Option (Key St)) (nonces : ℕ → ℕ → Option (Nonce St))
  (tabs : Fin St.N → ℕ → Option (Dig × (Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16)))))
  (locks : ℕ → Option (Fin 4 → St.F → St.F → St.F))
  (v1 : Fin St.N → ℕ → Option (Bytes × Dig × (Fin 32 → Fin 256))) (v3 : Fin St.N → ℕ → Option Bytes)
def State.empty : State St := ⟨fun _ => none, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ _ => none, fun _ _ => none⟩

/-- A polynomial in two variables given by its coefficients, of degree below `T` in the first and at most `f` in the second. -/
def poly2 (ψ : Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (a b : St.F) : St.F :=
  ∑ l, ∑ τ, ψ l τ * a ^ (l : ℕ) * b ^ (τ : ℕ)
/-- The polynomial of the first lock for multipliers `α`. -/
def firstLock (P : Fin 4 → St.F → St.F → St.F) (α : Fin 2 → St.F) (a b : St.F) : St.F :=
  P 0 a b + α 0 * P 1 a b + α 1 * P 2 a b
/-- A notarization passes at an honest party if it lists `T` distinct parties, each honest one among them recorded a
notarize vote on `M` with the digest `dig` and its check, and each listed check is `G(dig, j, φ(x_j))`. -/
def passes (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N))
    (chks : Fin St.N → Fin 32 → Fin 256) : O St Prop := do
  let ok ← each St.N fun j => do
    let h ← hashG (.check dig j (Locks.evalRow φ (St.x j)))
    pure (chks j = h)
  pure (listed.card = St.T ∧ (∀ j ∈ listed, ok j) ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j))

/-- The entry of a party's table for view `v`: the number of its nonce among the nonces of the key and its `w₁`, if the table gives
`v` a nonce. -/
def entAt (ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) (v : ℕ) : Option (Fin St.L × Vec 6 (ZMod 16)) :=
  if h : v % St.L < St.L then ent ⟨v % St.L, h⟩ else none
/-- The numbers of a table's nonces rise with the views, as each party tests. -/
def Rising (ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) : Prop :=
  ∀ a b : Fin St.L, a < b → ∀ x y, ent a = some x → ent b = some y → x.1 < y.1

/-! ## The steps -/
/-- The adversary calls `H` or `G`, fixes key `κ` with a rotation and an offset, shows the nonces of key `κ` with their
rotations, gives an honest party a table for a key that is shown (for each key and view the number of its
nonce and its `w₁`, which no party tests against the commitments, with the rest of the table as bytes `extra`; the party
tests that the numbers of the key rise and computes the digest `tab` over it all), gives the known part of the polynomials of view `v`, or asks party `i` for a notarize vote on `M`
in view `v`, or for a finalize vote on a notarization. -/
inductive Move (St : Setting)
  | hash (x : Bytes) | oracle (z : GIn St)
  | key (κ : ℕ) (r : ZMod 512) (o : Vec 6 Fq)
  | table (κ : ℕ) (g : Fin St.L → ZMod 512) | entry (i : Fin St.N) (κ : ℕ) (extra : Bytes) (ents : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16)))
  | deal (v : ℕ) (ψ : Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F)
  | notarize (i : Fin St.N) (v : ℕ) (M : Bytes)
  | finalize (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N))
      (chks : Fin St.N → Fin 32 → Fin 256)
abbrev Move.Reply : Move St → Type
  | .hash _ => Out | .oracle z => z.Ans | .key .. => Option (Vec 6 Fq × (St.C → Share St))
  | .table .. => Option (Fin St.L → St.S.X × (St.C → Share St)) | .entry .. => Bool | .deal .. => Bool
  | .notarize .. => Option (Vote1 St) | .finalize .. => Option (Vote3 St)
def Move.isH : Move St → Bool | .hash _ => true | _ => false
def Move.isG : Move St → Bool | .oracle _ => true | _ => false
def Move.isVote : Move St → Bool | .notarize .. | .finalize .. => true | _ => false

variable (St)
/-- The game's steps. -/
def step (a : Rho × Mat) : (m : Move St) → State St → O St (m.Reply × State St)
  | .hash x, s => (·, s) <$> hashH x
  | .oracle z, s => (·, s) <$> hashG z
  | .key κ r o, s => if κ < St.U ∧ s.keys κ = none then do
      let sh ← sample St.S.share
      let coins ← sample (unif (St.C → Share St))
      let t := image a.2 (rotP r sh) + o
      pure (some (t, coins), { s with keys := update s.keys κ (some ⟨sh, r, t, coins⟩) })
    else pure (none, s)
  | .table κ g, s => if (s.keys κ).isSome ∧ ∀ n, s.nonces κ n = none then do
      let ys ← sample (each St.L fun _ => St.S.nonce)
      let coins ← sample (unif (Fin St.L → St.C → Share St))
      let xs := fun n => St.S.form (image a.2 (rotP (g n) (ys n)))
      let ns : ℕ → Option (Nonce St) := fun n =>
        if h : n < St.L then some ⟨ys ⟨n, h⟩, g ⟨n, h⟩, coins ⟨n, h⟩⟩ else none
      pure (some fun n => (xs n, coins n), { s with nonces := update s.nonces κ ns })
    else pure (none, s)
  | .entry i κ extra ents, s => if i ∉ St.C ∧ (s.nonces κ 0).isSome ∧ s.tabs i κ = none ∧ Rising (ents κ) then do
      let tab ← hashG (.table extra ents)
      pure (true, { s with tabs := update s.tabs i (update (s.tabs i) κ (some (tab, ents κ))) })
    else pure (false, s)
  | .deal v ψ, s => if s.locks v = none then do
      let φ ← sample (unif (Fin 4 → Fin (St.N - 2 * St.f) → Fin 1 → St.F))
      pure (true, { s with locks := update s.locks v (some fun k a b => poly2 (ψ k) a b + Locks.shift St.x St.C (φ k) a b) })
    else pure (false, s)
  | .notarize i v M, s => match s.locks v, s.tabs i (v / St.L) with
    | some P, some (tab, ent) => if i ∉ St.C ∧ St.view M = v ∧ s.v1 i v = none ∧ (entAt ent v).isSome then do
        let dig ← hashG (.digest (List.ofFn tab ++ M))
        let α ← hashG (.mult dig)
        let Φ := firstLock P α
        let tags ← each St.N fun j => hashG (.tag dig false i j (Φ (St.x j) (St.x i)))
        let chk ← hashG (.check dig i (Φ 0 (St.x i)))
        pure (some ⟨fun b => Φ (St.x i) b, tags, chk⟩, { s with v1 := update s.v1 i (update (s.v1 i) v (some (M, dig, chk))) })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .finalize i v M φ listed chks, s =>
    match s.locks v, s.keys (v / St.L), s.tabs i (v / St.L) with
    | some P, some k, some (tab, ent) =>
      match entAt ent v with
      | some (n, w1) =>
        match s.nonces (v / St.L) n with
        | some ⟨ny, ng, ncoins⟩ =>
          if i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none then do
            let dig ← hashG (.digest (List.ofFn tab ++ M))
            let ok ← passes s v M dig φ listed chks
            if ok then do
              let salt ← hashG (.salt dig φ)
              let mu ← digest hashH (PK.of a k.t) (Core.formatted salt (St.body M))
              let (_, c) ← challengeOf hashH mu w1
              let tags ← each St.N fun j => hashG (.tag dig true i j (P 3 (St.x j) (St.x i)))
              let check ← hashG (.key dig i (P 3 0 (St.x i)))
              let pad ← hashG (.pad dig i (P 3 0 (St.x i)))
              let share := rot ng (shareOf (modq ny.1) ncoins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i))
              pure (some ⟨fun b => P 3 (St.x i) b, tags, check, share + pad⟩,
                { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })
            else pure (none, s)
          else pure (none, s)
        | none => pure (none, s)
      | none => pure (none, s)
    | _, _, _ => pure (none, s)

/-! ## The game -/
/-- A finalization: a key, a block, a salt and a signature. -/
structure Forgery where (κ : ℕ) (M : Bytes) (salt : Core.Salt) (sig : Sig)
/-- The adversary gets the seed and the matrix. -/
abbrev Adversary (St : Setting) := Rho × Mat → Prog (Move St) Move.Reply Forgery
variable {St}
/-- The finalization passes: the view of the block lies in the key's terms, and the stock verifier accepts the
signature for `salt ‖ body M` under the key. -/
def valid (a : Rho × Mat) (s : State St) (out : Forgery) : O St Prop := match s.keys out.κ with
  | none => pure False
  | some k => do
    let ok ← accepts hashH 55 (PK.of a k.t) (Core.formatted out.salt (St.body out.M)) out.sig
    pure (out.κ < St.U ∧ St.view out.M / St.L = out.κ ∧ ok)
/-- Fewer than `D` honest parties sent a finalize vote on the block. -/
def fewFinal (s : State St) (M : Bytes) : Prop :=
  (univ.filter fun i => i ∉ St.C ∧ s.v3 i (St.view M) = some M).card < St.D
/-- Fewer than `D` honest parties sent a notarize vote on the block. -/
def fewNotarize (s : State St) (M : Bytes) : Prop :=
  (univ.filter fun i => i ∉ St.C ∧ ∃ d c, s.v1 i (St.view M) = some (M, d, c)).card < St.D
variable (St)
/-- The game for a rule of consent `few`: the adversary wins with a valid finalization on a block on which `few` holds. -/
def game (few : State St → Bytes → Prop) (𝒜 : Adversary St) : O St Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝒜 a).serve (step St a) .empty
  let ok ← valid a r.2 r.1
  pure (ok ∧ few r.2 r.1.M)
/-- The chance of a win, with the oracles drawn as they are called. -/
def chance (few : State St → Bytes → Prop) (𝒜 : Adversary St) : ℝ :=
  (lazy Point.law (game St few 𝒜) (fun _ => none) True).toReal
end Freshet.Views
