import Ml87.Glaze.Centred.Game.Statement.Protocol
-- A copy of `Glaze.Centred.Game.Statement.Pool` at the constants of ML-DSA-87.
/-! # Glaze with its pool: the check of scores from coins, tosses, links and proofs

Sections 7, 9 and 13 of specs/glaze.md. A pool has the members of one signer set and reads the row of its order, and fewer than `T` parties are corrupt. The
parties run the same `control` and `operate` as over the ideal check. Each call of the check is
now answered by the party itself (`adapt`), from the seven steps of a pool. Two ideal resources remain.

* **The coins** stand for the engine's functionality on the program of a pool (lemmas U and 6 (a) to (c) of proofs/glaze.md). For each attempt
  they deal the coin `E`, four masks `μ`, a key `Δ` and five MACs in shares. The adversary names every share but those of one honest
  member, and also a share for the coordinator. That member gets each value less the named shares. The values are drawn after that. The parties then add pads under their pair keys.
* **The board** stands for the argument, in the form that lemma P gives it. A root binds the values of all attempts of a pool. The board
  draws the root of an honest party, and a cheater may name its own. A root
  that binds nothing when a party accepts it binds nothing ever after. The board takes a proof from the caller that bound the root if
  the relation and the equation of the link hold, and tells anyone which statements were proved. On a root that the network bound in the name of an
  honest party it takes any statement, since lemma P says nothing of such roots. `Argues` in `Statement/Extract` replaces it.

A step is cut in two, so that a simulator can run the same code: `outer` holds the steps of the pool and passes the other inputs to `inner`,
which is a step over the check with `adapt` below it. The network names each pool, where the engine derives a new name. The cap `Qa` counts
the attempts of each pool that an honest party was asked to join, once for each name and order, refused requests too. The engine's own use of the pair keys, for its channels, and its
seed that hashes the public key are outside. Coins carry the order of their pool, and the seed of the toss hashes its steering name. The pads on coins read the name of the pool, which is made once, and not the engine's session.

An answer of `tossOut` is a whole twist: its words and coins are those that the stream of the specification keeps. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-! ## Values -/
/-- Four values modulo `P`: masks, links and the challenge of the links. -/
abbrev Four := Fin 4 → Score
/-- An element of `F_P[Y]/(Y³ - 7)`. -/
abbrev Ext := Fin 3 → Score
def Ext.mul (a b : Ext) : Ext :=
  ![a 0 * b 0 + 7 * (a 1 * b 2 + a 2 * b 1), a 0 * b 1 + a 1 * b 0 + 7 * (a 2 * b 2), a 0 * b 2 + a 1 * b 1 + a 2 * b 0]
/-- The 23 values of an attempt, or shares of them, in this order: `E`, `μ`, `Δ`, the MAC of `E` and the MACs of `μ`. -/
abbrev Coin := Score × Four × Ext × Ext × (Fin 4 → Ext)
def Row.values (ρ : Row) : PMF Coin := do
  let E : Score := (← ρ.coin).1; let μ ← Common.unif Four; let Δ ← Common.unif Ext
  pure (E, μ, Δ, E • Δ, fun j => μ j • Δ)
/-- `μ + λ' E`. -/
def Coin.link (x : Coin) (lam : Four) : Four := fun j => x.2.1 j + lam j * x.1
/-- The part of a check share that one attempt gives, for the coefficients `r` and the opened link `ℓ`: the sum over `j` of
`r_j (M(μ_j) + λ'_j M(E) - ℓ_j Δ)`. -/
def Coin.check (x : Coin) (lam ℓ : Four) (r : Fin 4 → Ext) : Ext :=
  ∑ j, (r j).mul (x.2.2.2.2 j + lam j • x.2.2.2.1 - ℓ j • x.2.2.1)
/-- A member's line in the list of a pool: root, commitment to the secret and commitment to the check secret. -/
abbrev Line := Dig × Dig × Dig
/-- What a root binds for an attempt: the entry, and the shares of `E` and `μ`. -/
abbrev Leaf := Entry × Score × Four
/-- The statement of a proof. Its last field is the number of the row that the relation reads. -/
structure FullClaim (Γ : Setting) where (n : ℕ) (ct : Dig) (c : Chal) (w : Twist Γ.R) (lam : Four) (o : Score) (link : Four) (size : ℕ)
/-- What a proof hashes of its statement: the rounded matrix and the shifts stand for the twist, and the number of the row stands for `b`, `B²/2` and `m₀`,
which the specification hashes. In the table two rows of one key differ in these numbers. -/
abbrev Shown := ℕ × Dig × Chal × (Fin 257 → Fin 257 → ℤ) × ZMod 32 × ZMod 32 × Four × Score × Four × ℕ
abbrev Shown.size (s : Shown) : ℕ := s.2.2.2.2.2.2.2.2.2
def FullClaim.shown (s : FullClaim Γ) : Shown := (s.n, s.ct, s.c, s.w.rounded, s.w.shift, s.w.shift', s.lam, s.o, s.link, s.size)
def Leaf.Proves (x : Leaf) (s : FullClaim Γ) (r : ℤ) : Prop :=
  x.1.Proves (Γ.row s.size) s.w s.c r (s.o - x.2.1) ∧ ∀ j, x.2.2 j + s.lam j * x.2.1 = s.link j

/-! ## Oracles of the pool -/
inductive Ora₂ (Γ : Setting)
  | tossCommit (id : B32) (i : Party Γ.ρ) (s : B32) | checkCommit (id : B32) (i : Party Γ.ρ) (s : B32)
  | toss (tr : Bytes) (sn : Option (ℕ × Dig)) (id : B32) (l : Party Γ.ρ → Option (Dig × Dig × B32)) | link (seed : Dig)
  | tossOut (seed : Dig) (i : Party Γ.ρ) (n : ℕ) | checkSeed (id : B32) (seed : Dig) (l : Party Γ.ρ → Option (Dig × B32))
  | weights (seed : Dig) (n : ℕ) | view (seed seed' : Dig) (links : List Four)
  | pads (key id : B32) (i l : Party Γ.ρ) (n : ℕ)
  | checkPad (key id : B32) (view : Dig) (i l : Party Γ.ρ) | shareCommit (id : B32) (i : Party Γ.ρ) (x : Ext) (salt : B32)
abbrev Ora₂.Ans : Ora₂ Γ → Type
  | tossCommit .. | checkCommit .. | toss .. | checkSeed .. | view .. | shareCommit .. => Dig
  | link _ => Four | tossOut .. => Twist Γ.R | weights .. => Fin 4 → Ext | checkPad .. => Ext | pads .. => Coin
def Ora₂.law : (z : Ora₂ Γ) → PMF z.Ans
  | tossCommit .. | checkCommit .. | toss .. | checkSeed .. | view .. | shareCommit .. => Common.unif Dig
  | link _ => Common.unif Four | tossOut .. => Γ.R.twist | weights .. => Common.unif (Fin 4 → Ext) | checkPad .. => Common.unif Ext
  | pads .. => Common.unif Coin
/-- All typed oracles. -/
abbrev Typed (Γ : Setting) : Ora Γ ⊕ Ora₂ Γ → Type := Two Ora.Ans Ora₂.Ans
abbrev world₂ (Γ : Setting) : World := .romWith (V := Typed Γ) fun | .inl z => z.law | .inr z => z.law
abbrev Hashes₂ (Γ : Setting) : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Type := Two (fun _ => Out) (Typed Γ)

/-- The steering name: the number of the row and a digest. -/
def Order.sn (B : Order Γ) : Option (ℕ × Dig) := B.name.map (B.row, ·)

/-! ## The coins and the board -/
/-- The coins of one pool, with the member `last` whose shares are not named. -/
structure Coins (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (last : Party Γ.ρ) (named : ℕ → Party Γ.ρ → Coin)
  (taken : Finset (Party Γ.ρ) := ∅) (shares : Option (ℕ → Party Γ.ρ → Coin) := none)
/-- A root under its name: pool and party. -/
abbrev Root (Γ : Setting) := B32 × Party Γ.ρ × Dig
structure Ideal (Γ : Setting) where
  coins : B32 → Option (Coins Γ) := fun _ => none
  /-- Who bound the root and to what, or `some none` if it binds nothing. -/
  bound : Root Γ → Option (Option (Option (Party Γ.ρ) × (ℕ → Option Leaf))) := fun _ => none
  proved : Root Γ × Shown → Option ℤ := fun _ => none
inductive Ask₂ (Γ : Setting)
  | make (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (last : Party Γ.ρ) (named : ℕ → Party Γ.ρ → Coin)
  | take (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ)
  | commit (id : B32) (e : ℕ → Option Leaf) | bind (r : Root Γ) (e : ℕ → Option Leaf) | accept (r : Root Γ) | prove (r : Root Γ) (s : FullClaim Γ) (radius : ℤ)
  | verify (r : Root Γ) (s : FullClaim Γ)
abbrev Ask₂.Ans : Ask₂ Γ → Type
  | make .. | bind .. | accept _ => Unit | commit .. => Dig | take .. => Option (ℕ → Coin) | prove .. | verify .. => Bool
/-- The shares of all attempts of a pool. The named entry at `last` is the share of the coordinator, which no member holds. -/
def Coins.deal (p : Coins Γ) : PMF (ℕ → Party Γ.ρ → Coin) := do
  let x ← each p.order.size fun _ => (Γ.row p.order.row).values
  pure fun n => if h : n < p.order.size then update (p.named n) p.last (x ⟨n, h⟩ - ∑ l ∈ p.set, p.named n l) else 0
/-- The two resources, where `bad` holds of the corrupt parties. The network makes a pool under a new name, for a set of the size of its row and fewer than
`2¹⁶` attempts. -/
def ideal₂ (bad : Party Γ.ρ → Prop) : Option (Party Γ.ρ) → (x : Ask₂ Γ) → Ideal Γ → PMF (x.Ans × Ideal Γ)
  | c, .make id S B last named, z => pure ((), if c = none ∧ z.coins id = none ∧ #S = (Γ.row B.row).T' ∧ B.size < 2 ^ 16 ∧ last ∈ S ∧ ¬ bad last
      then { z with coins := update z.coins id (some { set := S, order := B, last, named }) } else z)
  | c, .take id S B, z => match c, z.coins id with
    | some i, some p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken then do
        let u ← p.shares.elim p.deal pure
        pure (some (u · i), { z with coins := update z.coins id (some { p with taken := insert i p.taken, shares := some u }) })
      else pure (none, z)
    | _, _ => pure (none, z)
  | c, .commit id e, z => c.elim (pure (0, z)) fun i => (Common.unif Dig).map fun root =>
      (root, { z with bound := update z.bound (id, i, root) ((z.bound (id, i, root)).or (some (some (c, e)))) })
  | c, .bind r e, z => pure ((), { z with bound := update z.bound r ((z.bound r).or (some (some (c, e)))) })
  | _, .accept r, z => pure ((), { z with bound := update z.bound r ((z.bound r).or (some none)) })
  | c, .prove r s radius, z =>
    let ok := ∃ e, z.bound r = some (some (c, e)) ∧ ((∃ x ∈ e s.n, x.Proves s radius) ∨ c = none ∧ ¬ bad r.2.1)
    pure (ok, if ok then { z with proved := update z.proved (r, s.shown) (some radius) } else z)
  | _, .verify r s, z => pure (z.proved (r, s.shown) ≠ none, z)

/-! ## The steps of a pool -/
/-- A pool at a party. `step` is the number of the last step that it took, or 8 if step 7 found check shares that do not sum to zero. -/
structure Round (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (coins : ℕ → Coin) (step : ℕ := 0)
  (own : Line := 0) (secret checkSecret salt : B32 := 0) (lines : Party Γ.ρ → Line := 0) (seed : Dig := 0) (lam : Four := 0)
  (links : ℕ → Four := 0) (share : Ext := 0) (commit : Dig := 0) (commits : Party Γ.ρ → Dig := 0)
abbrev Round.size (p : Round Γ) : ℕ := p.order.size
inductive In₂ (Γ : Setting)
  | pool1 (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) | pool2 (id : B32) (lines : Party Γ.ρ → Line)
  | pool3 (id : B32) (secrets : Party Γ.ρ → B32) | pool4 (id : B32) (links : ℕ → Four) | pool5 (id : B32) (secrets : Party Γ.ρ → B32)
  | pool6 (id : B32) (commits : Party Γ.ρ → Dig) | pool7 (id : B32) (openings : Party Γ.ρ → Ext × B32)
  | commit (id : B32) (b : ℕ) | reveal (id : B32) (b : ℕ) (cms : Party Γ.ρ → Dig) (sums : Block Γ (Pad 11))
  | score (id : B32) (b : ℕ) (seeds : Party Γ.ρ → B32) | prove (id : B32) (b k : ℕ) (os : Party Γ.ρ → Score)
  /-- The replies hold each member's view and share of the link. A reply may also be marked as spoilt. -/
  | answer (id : B32) (b : ℕ) (replies : Party Γ.ρ → Option ((Dig × ℕ × Score) × Four))
inductive Said₂ (Γ : Setting)
  | inner (y : Said Γ) | line (x : Line) | secret (s : B32) | links (l : List Four) | commit (d : Dig) | opening (x : Ext) (salt : B32)
  | proved (y : Said Γ) (link : Four)
abbrev Calls₂ (Γ : Setting) := Prog ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) (Two (Hashes₂ Γ) Ask₂.Ans)
def ora₂ (z : Ora₂ Γ) : Calls₂ Γ z.Ans := call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inr (.inr z)))
def ask₂ (x : Ask₂ Γ) : Calls₂ Γ x.Ans := call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inr x)
abbrev Rounds (Γ : Setting) := B32 → Option (Round Γ)
/-- A value for each member, and `none` for the other parties. -/
def onSet {α : Type} (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → α) : Party Γ.ρ → Option α := fun l => if l ∈ S then some (f l) else none
/-- The signed sum of what `i` shares with the other members: plus toward a later member, and minus toward an earlier one. -/
def signed {α : Type} [AddCommGroup α] (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (r : Party Γ.ρ → α) : α :=
  ∑ l ∈ S.erase i, if i < l then r l else -r l
/-- How party `i` with the pair keys `pair` answers a call of the check. A check of member `l` reads the share of the link in `sent l`, and
fails if there is none. -/
def adapt (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) :
    (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Rounds Γ → Calls₂ Γ (Two (Hashes Γ) Ask.Ans x × Rounds Γ)
  | .inl (.inl x), s => (·, s) <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl x))
  | .inl (.inr z), s => (·, s) <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inr (.inl z)))
  | .inr (.join id S B), s => do
    let some u ← ask₂ (.take id S B) | pure (false, s)
    let r ← each B.size fun n => forMembers (S.erase i) 0 fun l => ora₂ (.pads (pair l) id (min i l) (max i l) n)
    let coins (n : ℕ) := if h : n < B.size then u n + signed S i (r ⟨n, h⟩) else 0
    pure (true, update s id (some { set := S, order := B, coins }))
  | .inr x, s => match x, s x.pool with
    | .enter id e, some p => do
      let root ← ask₂ (.commit id fun n => (e n).map (·, (p.coins n).1, (p.coins n).2.1))
      let secret ← sample (Common.unif B32); let checkSecret ← sample (Common.unif B32)
      let own := (root, ← ora₂ (.tossCommit id i secret), ← ora₂ (.checkCommit id i checkSecret))
      pure ((), update s id (some { p with step := 1, own, secret, checkSecret }))
    | .tag _, some p => pure (if p.step = 7 then some p.seed else none, s)
    | .twist _ n, some p => (fun w => (some fun _ => w, s)) <$> ora₂ (.tossOut p.seed i n)
    | .share _ n, some p => pure (some (p.coins n).1, s)
    | .prove id n ct c o r, some p => do
      (·, s) <$> ask₂ (.prove (id, i, p.own.1) ⟨n, ct, c, ← ora₂ (.tossOut p.seed i n), p.lam, o, (p.coins n).link p.lam, p.order.row⟩ r)
    | .check id (n, l, ct, c, o), some p => (sent l).elim (pure (false, s)) fun ℓ => do
      (·, s) <$> ask₂ (.verify (id, l, (p.lines l).1) ⟨n, ct, c, ← ora₂ (.tossOut p.seed l n), p.lam, o, ℓ, p.order.row⟩)
    | x, _ => pure (x.refuse, s)
/-- Steps 2 to 7 of a pool at party `i`, with the key hash `tr` and the pair keys. A refused step gives `none`. Step 7 ends the pool if the
check shares do not sum to zero. -/
def Round.next (tr : Bytes) (pair : Party Γ.ρ → B32) (i : Party Γ.ρ) (p : Round Γ) : In₂ Γ → Calls₂ Γ (Option (Said₂ Γ × Round Γ))
  | .pool2 id lines => if p.step = 1 ∧ lines i = p.own then do
      let _ ← forMembers p.set () fun l => ask₂ (.accept (id, l, (lines l).1))
      pure (some (.secret p.secret, { p with step := 2, lines }))
    else pure none
  | .pool3 id secrets => do
    let cms ← forMembers p.set 0 fun l => ora₂ (.tossCommit id l (secrets l))
    if p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.1 then
      let seed ← ora₂ (.toss tr p.order.sn id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, secrets l))); let lam ← ora₂ (.link seed)
      pure (some (.links ((List.range p.size).map fun n => (p.coins n).link lam), { p with step := 3, seed, lam }))
    else pure none
  | .pool4 _ links => pure (if p.step = 3 then some (.secret p.checkSecret, { p with step := 4, links }) else none)
  | .pool5 id secrets => do
    let cms ← forMembers p.set 0 fun l => ora₂ (.checkCommit id l (secrets l))
    if p.step = 4 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.2 then
      let seed' ← ora₂ (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, secrets l)))
      let r ← each p.size fun n => ora₂ (.weights seed' n)
      let view ← ora₂ (.view p.seed seed' ((List.range p.size).map p.links))
      let pads ← forMembers (p.set.erase i) 0 fun l => ora₂ (.checkPad (pair l) id view (min i l) (max i l))
      let share := ∑ n : Fin p.size, (p.coins n).check p.lam (p.links n) (r n) + signed p.set i pads
      let salt ← sample (Common.unif B32); let commit ← ora₂ (.shareCommit id i share salt)
      pure (some (.commit commit, { p with step := 5, share, salt, commit }))
    else pure none
  | .pool6 _ commits => pure (if p.step = 5 ∧ commits i = p.commit then some (.opening p.share p.salt, { p with step := 6, commits })
      else none)
  | .pool7 id openings => do
    let cms ← forMembers p.set 0 fun l => ora₂ (.shareCommit id l (openings l).1 (openings l).2)
    pure (if p.step = 6 ∧ ∀ l ∈ p.set, cms l = p.commits l then
      some (.inner .done, { p with step := if ∑ l ∈ p.set, (openings l).1 = 0 then 7 else 8 }) else none)
  | _ => pure none
abbrev State₂ (Γ : Setting) := (scheme Γ).State × Rounds Γ
/-- A step of the protocol over the check, with the party's own answers to the calls of the check. -/
def inner (i : Party Γ.ρ) (run : ℕ) (sent : Party Γ.ρ → Option Four) (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) :
    Calls₂ Γ (Said Γ × State₂ Γ) :=
  (fun r => (r.1.1.1, r.1.2, r.2)) <$> ((scheme Γ).step i run x () s.1).serve (adapt i s.1.2.2.pair sent) s.2
/-- The shares of the link that Answer takes from the replies. All are dropped unless each view is the party's own and the shares
sum to the opened link. -/
def received (i : Party Γ.ρ) (s : State₂ Γ) (id : B32) (b : ℕ) (replies : Party Γ.ρ → Option ((Dig × ℕ × Score) × Four))
    (l : Party Γ.ρ) : Option Four := do
  let p ← s.2 id
  let .proved ct k _ os := (← s.1.2.1.pools id).stage b | none
  if (∀ m ∈ p.set.erase i, ∃ r ∈ replies m, r.1 = (ct, k, os m)) ∧
      (p.coins (p.order.number b k)).link p.lam + ∑ m ∈ p.set.erase i, (replies m).elim 0 (·.2) = p.links (p.order.number b k) then
    (replies l).map (·.2) else none
/-- A call of a step over the check: the shares of the link that came, the input and the state. -/
abbrev Inner (Γ : Setting) := (Party Γ.ρ → Option Four) × (Command (types Γ) ⊕ In Γ) × State₂ Γ
abbrev Steps.Ans (Γ : Setting) : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → Type :=
  Two (Two (Hashes₂ Γ) Ask₂.Ans) fun _ => Said Γ × State₂ Γ
/-- The steps of party `i`, which call the steps over the check. -/
def outer (i : Party Γ.ρ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Prog _ (Steps.Ans Γ) (Said₂ Γ × State₂ Γ) :=
  let inner (sent x s) : Prog _ (Steps.Ans Γ) (Said Γ × State₂ Γ) := call (R := Steps.Ans Γ) (.inr (sent, x, s))
  let plain (x s) := (fun r => (Said₂.inner r.1, r.2)) <$> inner (fun _ => none) x s
  let pool (id : B32) (x : In₂ Γ) : Prog _ (Steps.Ans Γ) (Said₂ Γ × State₂ Γ) :=
    Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <| (s.2 id).elim (pure (.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x
  match x with
  | .inl t => plain (.inl t) s
  | .inr (.pool1 id S B) => (fun r => (if r.1 = .done then .line ((r.2.2 id).elim 0 (·.own)) else .inner .refused, r.2)) <$>
      inner (fun _ => none) (.inr (.join id S B)) s
  | .inr (.pool2 id x) => pool id (.pool2 id x) | .inr (.pool3 id x) => pool id (.pool3 id x) | .inr (.pool4 id x) => pool id (.pool4 id x)
  | .inr (.pool5 id x) => pool id (.pool5 id x) | .inr (.pool6 id x) => pool id (.pool6 id x)
  | .inr (.pool7 id x) => do plain (.inr (.ready id)) (← pool id (.pool7 id x)).2
  | .inr (.commit id b) => plain (.inr (.commit id b)) s
  | .inr (.reveal id b cms sums) => plain (.inr (.reveal id b cms sums)) s
  | .inr (.score id b seeds) => plain (.inr (.score id b seeds)) s
  | .inr (.prove id b k os) => (fun r => (if r.1 = .refused then .inner .refused else
        .proved r.1 ((s.2 id).elim 0 fun p => (p.coins (p.order.number b k)).link p.lam), r.2)) <$>
      inner (fun _ => none) (.inr (.prove id b k os)) s
  | .inr (.answer id b replies) => (fun r => (.inner r.1, r.2)) <$> inner (received i s id b replies) (.inr (.answer id b)) s
def step₂ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (outer i x s).via fun | .inl y => call y | .inr y => inner i run y.1 y.2.1 y.2.2

/-- Glaze over ideal coins and an ideal board. -/
abbrev scheme₂ (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ) where
  In := In₂ Γ
  Out := Said₂ Γ
  State := State₂ Γ
  Shared := Ideal Γ
  Ask := Ask₂ Γ
  Ans := Ask₂.Ans
  setup := do
    let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _)
    let k : Public := (a, image a.2 d.secret)
    pure ((k, d.estimate ∅), fun i => (dealt k d K i, fun _ => none), {})
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s := (fun r => ((r.1, []), r.2)) <$> step₂ i run x s
  ideal bad c x z := sample (ideal₂ bad c x z)
  verify _ key M σ := accepts (world₂ Γ).hash 75 key M σ
/-- The same caps as over the check, and at most `Qr` first steps of pools at honest parties. -/
def model₂ (Γ : Setting) (Qa Qs Qr : ℕ) : Model (scheme₂ Γ) :=
  let joins (w : Log (scheme₂ Γ)) := w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none
  let answers (w : Log (scheme₂ Γ)) :=
    w.events.filterMap fun | .step _ _ (.inr (.answer id b _)) (.inner (.response _)) _ => some (id, b) | _ => none
  { Model.static fun c => c.T - 1 with
    allows w _ _
      | .inr (.pool1 id _ B) => ∑ p ∈ insert (id, B) (joins w).toFinset, p.2.size ≤ Qa ∧ (joins w).length < Qr
      | .inr (.answer id b _) => #(insert (id, b) (answers w).toFinset) ≤ Qs
      | _ => True }

end Glaze.Game
