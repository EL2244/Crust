import Ml87.Glaze.Centred.Game.Statement.Argument
import Ml87.Glaze.Joined.Statement.Attempt
-- A copy of `Glaze.Joined.Statement.Protocol` at the constants of ML-DSA-87.
/-! # The joined form over an ideal check of scores: the protocol

Section 7 of specs/glaze-joined.md, as a scheme of `Common/Threshold`. The steps Commit, Reveal, Score, Prove and Answer have their pads, commitments, trees, contents, labels and masks from random oracles.
One ideal resource, the *check*, stands for the pool and the proofs.

* A member either *joins*, and then takes uniform shares of the coins, or it only enters values, shares of its own among them. Honest code joins first.
* The network asks for the toss once all members have entered. It names the part `due` of each coin and of each mask `μ` that the joined members do not hold.
  After the toss it names the shares of the links of the joined members, once.
* The check takes a proof if the relation holds on the entered values and the toss, and if score and share of the link fit the shares of the prover. It tells anyone which statements were proved.

The check reads no list of corrupt parties. It draws coins and rotations when they are first read. `Statement/Pool` replaces it by the steps of the specification.

A message is the string `M'` of FIPS 204, and one honest approval, for any set, excuses a string. Reveal takes an approval for another set too, which the specification refuses. Masks are uniform modulo `p'`, where it reduces 80 bits, and the tests on pair keys are left out. The name of a pool stands for the last digest of its session in the content. A list over the members is a
function on parties that is empty outside the set, and a path lists the siblings from the root down. A step is written in two parts: `control` holds the checks and the public state of a party, and
`operate` answers its *operations* on secrets. A reduction runs the same `control` and answers the operations in another way. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image

/-- All that is fixed before the key is made. -/
structure Setting where
  (ρ : Row) (R : Rotation) (Δ : Dealer ρ)
  /-- The further columns of the row with each number. -/
  extra : ℕ → Extra
  /-- The rules of steering, for the number of a row and a file. -/
  rules : ℕ → Bytes → Rules
  /-- The sampler for heavy draws of one attempt (`Statement/Terms`), for each row. The reductions run it, and no party reads it. -/
  heavy : ℕ → Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist R) × ℤ)
/-- The line with the number `r`. Of the row `ρ` the steps read the key alone. -/
abbrev Setting.line (Γ : Setting) (r : ℕ) : Line := ⟨Γ.Δ.row r, Γ.extra r⟩
/-- Each number names a line of the table. -/
def Setting.OnLines (Γ : Setting) : Prop := Γ.ρ ∈ keys ∧ ∀ r, Γ.line r ∈ lines
/-- In a deal that passes, each rest of a listed set passes the widened key check at each listed row of its size, and one deal passes with the chance `1/R`. -/
structure Setting.Sound (Γ : Setting) (R : ℝ) : Prop where
  check : ∀ d, Γ.Δ.pass d → ∀ S r, #S = (Γ.line r).T' → Γ.Δ.listed S r → ∀ i ∈ S, (Γ.line r).Passes (Γ.Δ.rest d S i) (Γ.Δ.shape r (Γ.Δ.rest d S i))
  rate : ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal * R = 1
variable {Γ : Setting}
/-- The name of a pool, and a response modulo the prime `p' = 2²⁰ - 3`. -/
abbrev Sid := Dig
abbrev Response := Common.Vec 7 (ZMod 1048573)
/-- One value for each attempt of a block. A step reads as many as a block of its row has. -/
abbrev Block (_ : Setting) (α : Type) := ℕ → α
/-- What a pool is asked for: a count of blocks, the number of a row, the digest in its steering name, and a file. In the layers below `Statement/Names` the adversary chooses all four for each pool, and
the members hold them alike. -/
structure Order (Γ : Setting) where (blocks row : ℕ) (name : Dig := 0) (file : Bytes := [])
instance : Zero (Order Γ) := ⟨⟨0, 0, 0, []⟩⟩
namespace Order
variable (B : Order Γ)
abbrev line : Line := Γ.line B.row
/-- The attempts in a block and in the pool, the quartets, the number of attempt `k` of block `b`, and the depth of the trees over a block. -/
abbrev K : ℕ := B.line.K
abbrev size : ℕ := B.blocks * B.K
def quartets : ℕ := (B.size + 3) / 4
def number (b k : ℕ) : ℕ := b * B.K + k
def depth : ℕ := Nat.clog 2 B.K
abbrev rules : Rules := Γ.rules B.row B.file
end Order
/-- A value for each member, and `none` for the other parties. -/
def onSet {α : Type} (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → α) : Party Γ.ρ → Option α := fun l => if l ∈ S then some (f l) else none
/-- The `T - 1` members before `i` in the cyclic order of `S`. -/
def before (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : Finset (Party Γ.ρ) :=
  {j ∈ S | (#{l ∈ S | l < i} + #S - #{l ∈ S | l < j}) % #S ∈ Icc 1 (Γ.ρ.T - 1)}

/-! ## Oracles -/
/-- The typed random oracles beside `H`. -/
inductive Ora (Γ : Setting)
  | padCommit (id : Sid) (i : Party Γ.ρ) (b : ℕ) (seed : B32) | cellPad (id : Sid) (i : Party Γ.ρ) (b : ℕ) (seed : B32) (k : ℕ)
  | padsListed (cms : Party Γ.ρ → Option Dig) | sumLeaf (id : Sid) (b k : ℕ) (sum : Pad 11) | sumTree (l r : Dig) | bound (list root : Dig)
  | content (id : Sid) (tag : Dig) (b : ℕ) (S : Finset (Party Γ.ρ)) (mu : Bytes) (e : Dig)
  | label (ct : Dig) (k : ℕ) (os : Party Γ.ρ → Option Score) (ls : Party Γ.ρ → Option Four) | mask (key : B32) (label : Dig)
abbrev Ora.Ans : Ora Γ → Type
  | padCommit .. | padsListed _ | sumLeaf .. | sumTree .. | bound .. | content .. | label .. => Dig | cellPad .. => Pad 11 | mask .. => Response
def Ora.law : (z : Ora Γ) → PMF z.Ans
  | padCommit .. | padsListed _ | sumLeaf .. | sumTree .. | bound .. | content .. | label .. => Common.unif Dig
  | cellPad .. => Common.unif (Pad 11) | mask .. => Common.unif Response
abbrev world (Γ : Setting) : World := .romWith (Ora.law (Γ := Γ))
/-- The answers of `H` and of the typed oracles. -/
abbrev Hashes (Γ : Setting) : Bytes ⊕ Ora Γ → Type := Two (fun _ => Out) Ora.Ans

/-! ## The ideal check -/
/-- The columns `λ'₀, …, λ'₃`, and `μ + ∑ λ'_p E_p`. -/
abbrev Columns := Fin 4 → Four
def linkOf (lam : Columns) (E μ : Four) : Four := μ + ∑ p, E p • lam p
/-- What a member enters for an attempt: the entry, and its shares of the four coins of the quartet and of `μ`. The shares are read only if it did not join. -/
structure Leaf where (entry : Entry) (E μ : Four)
/-- A statement: attempt, prover, content, commitment hash with its challenge, sent score and share of the link. -/
structure Claimed (Γ : Setting) where (n : ℕ) (who : Party Γ.ρ) (ct : Dig) (pick : Dig × Chal) (o : Score) (link : Four)
/-- What the toss fixes for the whole pool: a tag, the columns, and the parts of coins and masks that the network named. -/
structure Tossed where (tag : Dig) (lam : Columns) (due : ℕ → Score) (due' : ℕ → Four)
/-- One pool in the check. A proved statement is kept with its radius. -/
structure Pool (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ)
  joined : Finset (Party Γ.ρ) := ∅
  entries : Party Γ.ρ → Option (ℕ → Option Leaf) := fun _ => none
  tossed : Option Tossed := none
  spins : ℕ → Option (Party Γ.ρ → Spin Γ.R) := fun _ => none
  shares : ℕ → Option (Party Γ.ρ → Score) := fun _ => none
  links : Option (ℕ → Party Γ.ρ → Four) := none
  proved : Claimed Γ → Option ℤ := fun _ => none
inductive Ask (Γ : Setting)
  | join (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) | enter (id : Sid) (e : ℕ → Option Leaf) | toss (id : Sid) (due : ℕ → Score) (due' : ℕ → Four)
  | name (id : Sid) (u : ℕ → Party Γ.ρ → Four) | tag (id : Sid) | spin (id : Sid) (b : ℕ) | share (id : Sid) (n : ℕ) | link (id : Sid) (g : ℕ) | prove (id : Sid) (x : Claimed Γ) (r : ℤ) | check (id : Sid) (x : Claimed Γ)
abbrev Ask.Ans : Ask Γ → Type
  | join .. | prove .. | check .. => Bool | enter .. | toss .. | name .. => Unit | tag _ => Option (Dig × Columns)
  | spin .. => Option (Party Γ.ρ → Spin Γ.R) | share .. => Option Score | link .. => Option (Four × (Party Γ.ρ → Four))
def Ask.pool : Ask Γ → Sid | join id .. | enter id _ | toss id .. | name id _ | tag id | spin id _ | share id _ | link id _ | prove id .. | check id _ => id
def Ask.refuse : (x : Ask Γ) → x.Ans
  | join .. | prove .. | check .. => false | enter .. | toss .. | name .. => () | tag _ | spin .. | share .. | link .. => none
/-- Uniform shares of the coin of attempt `n` among the joined members. They sum to the coin less the part that the network named. -/
def Pool.sharing (p : Pool Γ) (τ : Tossed) (n : ℕ) : PMF (Party Γ.ρ → Score) := do
  let E ← p.order.line.coin
  given (Common.unif _) fun u => ∑ l ∈ p.joined, u l = E.1 - τ.due n
/-- The link of quartet `g`, for the shares `u` of the joined members. -/
def Pool.link (p : Pool Γ) (τ : Tossed) (g : ℕ) (u : Party Γ.ρ → Four) : Four := ∑ l ∈ p.joined, u l + linkOf τ.lam (fun q => τ.due (4 * g + q)) (τ.due' g)
/-- One call on a pool, where `tossing` and `dealing` draw the rotations of a block and the shares of a coin, and `draw` makes all other draws. -/
def Pool.serve {M : Type → Type 1} [Monad M] (draw : {α : Type} → PMF α → M α) (tossing : Pool Γ → ℕ → M (Party Γ.ρ → Spin Γ.R))
    (dealing : Pool Γ → Tossed → ℕ → M (Party Γ.ρ → Score)) (p : Pool Γ) : Option (Party Γ.ρ) → (x : Ask Γ) → M (x.Ans × Pool Γ)
  | some i, .join _ S B =>
    pure (if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined ∧ p.entries i = none then (true, { p with joined := insert i p.joined }) else (false, p))
  | some i, .enter _ e => pure ((), if i ∈ p.set ∧ p.entries i = none then { p with entries := update p.entries i (some e) } else p)
  | none, .toss _ due due' => if p.tossed = none ∧ ∀ l ∈ p.set, p.entries l ≠ none then
      (fun r : Dig × Columns => ((), { p with tossed := some ⟨r.1, r.2, due, due'⟩ })) <$> draw (Common.unif _) else pure ((), p)
  | none, .name _ u => pure ((), if p.tossed ≠ none then { p with links := p.links.or (some u) } else p)
  | _, .tag _ => pure (p.tossed.map fun τ => (τ.tag, τ.lam), p)
  | _, .spin _ b => if p.tossed ≠ none ∧ b < p.order.blocks then
      (fun r => (some r.1, { p with spins := r.2 })) <$> cell p.spins b (tossing p b) else pure (none, p)
  | some i, .share _ n => p.tossed.elim (pure (none, p)) fun τ => if i ∈ p.joined ∧ n < p.order.size then
      (fun r => (some (r.1 i), { p with shares := r.2 })) <$> cell p.shares n (dealing p τ n) else pure (none, p)
  | _, .link _ g => pure (do let τ ← p.tossed; let u ← p.links; if g < p.order.quartets then some (p.link τ g (u g), u g) else none, p)
  | some i, .prove _ x r => p.tossed.elim (pure (false, p)) fun τ => if x.who = i ∧ i ∈ p.set ∧ x.n < p.order.size then do
      let w ← cell p.spins (x.n / p.order.K) (tossing p (x.n / p.order.K)); let E ← cell p.shares x.n (dealing p τ x.n)
      let ok := ∃ u ∈ p.links, ∃ e ∈ (p.entries i).bind (· x.n),
        e.entry.Proves p.order.line ((w.1 i).at (x.n % p.order.K)) x.pick.2 r (x.o - if i ∈ p.joined then E.1 i else e.E (Fin.ofNat _ x.n)) ∧
        x.link = if i ∈ p.joined then u (x.n / 4) i else linkOf τ.lam e.E e.μ
      pure (ok, { p with spins := w.2, shares := E.2, proved := if ok then update p.proved x (some r) else p.proved })
    else pure (false, p)
  | _, .check _ x => pure (p.proved x ≠ none, p)
  | _, x => pure (x.refuse, p)
/-- The pool that a call names. The first call to join makes it, for a set of the size of its row and fewer than `2¹⁷` attempts. -/
def poolFor (z : Sid → Option (Pool Γ)) : Ask Γ → Option (Pool Γ)
  | .join id S B => (z id).or (if #S = B.line.T' ∧ B.size < 2 ^ 17 then some { set := S, order := B } else none)
  | x => z x.pool
/-- The check. -/
def check (caller : Option (Party Γ.ρ)) (x : Ask Γ) (z : Sid → Option (Pool Γ)) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (x.Ans × (Sid → Option (Pool Γ))) :=
  (poolFor z x).elim (pure (x.refuse, z)) fun p => (fun r => (r.1, update z x.pool (some r.2))) <$>
    p.serve sample (fun p _ => sample (indep fun _ => spinning Γ.R p.order.K)) (fun p τ n => sample (p.sharing τ n)) caller x

/-! ## The steps of a party -/
inductive In (Γ : Setting)
  | join (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) | ready (id : Sid) | commit (id : Sid) (b : ℕ) | reveal (id : Sid) (b : ℕ) (e : Dig)
  | score (id : Sid) (b : ℕ) (picks : Block Γ Dig)
  | prove (id : Sid) (b k : ℕ) (sum : Pad 11) (path : List Dig) (seeds : Party Γ.ρ → B32) (os : Party Γ.ρ → Score)
  | answer (id : Sid) (b : ℕ) (ls : Party Γ.ρ → Four)
inductive Said (Γ : Setting)
  | refused | done | commit (cm : Dig) (padded : Block Γ (Pad 11)) | seed (sd : B32) | scores (o : Block Γ Score) | proved (link : Four) | response (z : Response)
/-- What Reveal binds a block to: the message with its digest, the digest `e`, the content and the own seed. -/
structure View where (msg mu : Bytes) (e ct : Dig) (seed : B32)
/-- The state of a block. -/
inductive Stage (Γ : Setting)
  | fresh | committed | bound (v : View) | scored (v : View) (kept : Block Γ (Option (Dig × Chal))) (o : Block Γ Score)
  | proved (ct : Dig) (k : ℕ) (pick : Dig × Chal) (os : Party Γ.ρ → Score) (link : Four) | used
/-- A pool at a party. It is ready once it holds the tag of the toss. -/
structure Held (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (tag : Option Dig := none) (stage : ℕ → Stage Γ := fun _ => .fresh)
/-- The public state of a party: the message that each run approved, and the pools. -/
structure Ledger (Γ : Setting) where
  (approved : ℕ → Option Bytes := fun _ => none) (pools : Sid → Option (Held Γ) := fun _ => none)
def Ledger.staged (l : Ledger Γ) (id : Sid) (p : Held Γ) (b : ℕ) (s : Stage Γ) : Ledger Γ :=
  { l with pools := update l.pools id (some { p with stage := update p.stage b s }) }
/-- The operations of a step: calls of the oracles, and work on secrets or on the check. -/
inductive Op (Γ : Setting)
  | hash (x : Bytes) | ora (z : Ora Γ) | join (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) | tag (id : Sid)
  | commit (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) | «open» (id : Sid) (b : ℕ) (msg : Bytes) (e : Dig)
  | score (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : ℕ) (c : Chal)
  | prove (id : Sid) (n : ℕ) (ct : Dig) (pick : Dig × Chal) (o : Score) | link (id : Sid) (g : ℕ) | check (id : Sid) (x : Claimed Γ)
  | respond (id : Sid) (S : Finset (Party Γ.ρ)) (n : ℕ) (ct label : Dig) (pick : Dig × Chal) (os : Party Γ.ρ → Score) (ls : Party Γ.ρ → Four)
abbrev Op.Ans : Op Γ → Type
  | hash _ => Out | ora z => z.Ans | join .. | check .. => Bool | tag _ => Option Dig | commit .. => Dig × Block Γ (Pad 11) | «open» .. => B32
  | score .. => Score | prove .. | link .. => Option Four | respond .. => Response
abbrev Code (Γ : Setting) := Prog (Op Γ) Op.Ans
def op (x : Op Γ) : Code Γ x.Ans := call x
/-- One value for each member of `S`, in order, and `d` for the other parties. -/
def forMembers {M : Type → Type 1} [Monad M] {α : Type} (S : Finset (Party Γ.ρ)) (d : α) (f : Party Γ.ρ → M α) : M (Party Γ.ρ → α) :=
  each _ fun l => if l ∈ S then f l else pure d
/-- The commitment hash that the rules `R` pick for the opened sum `x`, or `none` for a void attempt. -/
def steer (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Code Γ (Option Dig) := do
  let y ← each 1024 fun j => op (.hash (mu ++ w1Encode (R.high k x j)))
  let c ← challenges (fun ct => op (.hash (List.ofFn ct))) y
  pure ((R.pick k x c).map fun j => seedOf (y j))
/-- The digest `e` that seeds, a padded sum at place `k` and a path give. -/
def rebound (id : Sid) (p : Held Γ) (b k : ℕ) (sum : Pad 11) (path : List Dig) (seeds : Party Γ.ρ → B32) : Code Γ (Option Dig) := do
  let cms ← forMembers p.set 0 fun j => op (.ora (.padCommit id j b (seeds j)))
  let list ← op (.ora (.padsListed (onSet p.set cms)))
  let root ← HashTree.climb (fun l r => op (.ora (.sumTree l r))) p.order.depth k (← op (.ora (.sumLeaf id b k sum))) path
  root.elim (pure none) fun root => some <$> op (.ora (.bound list root))

abbrev types (Γ : Setting) : Types := { Id := Party Γ.ρ, Card := Party Γ.ρ, Pub := Public × Pair, Key := PK, Msg := Bytes, Sig := Sig }
/-- The one key and its committee. -/
def holding (k : Public) : Holding (types Γ) := ⟨k.pk, Γ.ρ.T, univ, 0⟩
/-- The checks and the public state of party `i`. A request for a block in another state or a call past the block changes nothing. After these tests Prove and Answer use the block up if they fail. -/
def control (k : Public) (i : Party Γ.ρ) (run : ℕ) : Command (types Γ) ⊕ In Γ → Ledger Γ → Code Γ (Said Γ × Ledger Γ)
  | .inl (.sign r), l => pure (if r.share = holding k then (.done, { l with approved := update l.approved run (some r.msg) }) else (.refused, l))
  | .inl _, l => pure (.refused, l)
  | .inr (.join id S B), l => if l.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then do
      if ← op (.join id S B) then pure (.done, { l with pools := update l.pools id (some { set := S, order := B }) }) else pure (.refused, l)
    else pure (.refused, l)
  | .inr (.ready id), l => match l.pools id with
    | some p => do
      let t ← op (.tag id)
      pure (if p.tag = none ∧ t ≠ none then (.done, { l with pools := update l.pools id (some { p with tag := t }) }) else (.refused, l))
    | none => pure (.refused, l)
  | .inr (.commit id b), l => match l.pools id with
    | some p => if p.tag ≠ none ∧ b < p.order.blocks ∧ p.stage b = .fresh then do
        let (cm, padded) ← op (.commit id p.set p.order b); pure (.commit cm padded, l.staged id p b .committed)
      else pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.reveal id b e), l => match l.pools id, l.approved run with
    | some p, some M => if p.stage b = .committed then do
        let mu ← digest (fun x => op (.hash x)) k.pk M
        let ct ← op (.ora (.content id (p.tag.getD 0) b p.set mu e)); let sd ← op (.open id b M e)
        pure (.seed sd, l.staged id p b (.bound ⟨M, mu, e, ct, sd⟩))
      else pure (.refused, l)
    | _, _ => pure (.refused, l)
  | .inr (.score id b picks), l => match l.pools id with
    | some p => match p.stage b with
      | .bound v => do
        let r ← each p.order.K fun n => do
          let c := sampleInBall (← op (.hash (List.ofFn (picks n))))
          if Fit c then (some (picks n, c), ·) <$> op (.score id p.set p.order (p.order.number b n) c) else pure (none, 0)
        let o := padWith 0 fun n => (r n).2
        pure (.scores o, l.staged id p b (.scored v (padWith none fun n => (r n).1) o))
      | _ => pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.prove id b n sum path seeds os), l => match l.pools id with
    | some p => match p.stage b with
      | .scored v kept o => if n < p.order.K then do
          let e ← rebound id p b n sum path seeds
          let pads ← forMembers p.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))
          let pick ← steer p.order.rules k v.mu (sum - ∑ j ∈ p.set, pads j)
          (kept n).elim (pure (.refused, l.staged id p b .used)) fun x =>
            if e = some v.e ∧ seeds i = v.seed ∧ os i = o n ∧ p.order.line.InWindow (∑ j ∈ p.set, os j) ∧ pick = some x.1 then
              (·.elim (.refused, l.staged id p b .used) fun ℓ => (.proved ℓ, l.staged id p b (.proved v.ct n x os ℓ))) <$> op (.prove id (p.order.number b n) v.ct x (o n))
            else pure (.refused, l.staged id p b .used)
        else pure (.refused, l)
      | _ => pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.answer id b ls), l => match l.pools id with
    | some p => match p.stage b with
      | .proved ct n x os ℓ => do
        let link ← op (.link id (p.order.number b n / 4))
        let ok ← forMembers (before p.set i) true fun j => op (.check id ⟨p.order.number b n, j, ct, x, os j, ls j⟩)
        if ls i = ℓ ∧ link = some (∑ j ∈ p.set, ls j) ∧ ∀ j, ok j then do
          let label ← op (.ora (.label ct n (onSet p.set os) (onSet p.set ls)))
          pure (.response (← op (.respond id p.set (p.order.number b n) ct label x os ls)), l.staged id p b .used)
        else pure (.refused, l.staged id p b .used)
      | _ => pure (.refused, l)
    | none => pure (.refused, l)

/-- The secrets of a party: its part of the key, the keys that it shares with each other party, and its draws. -/
structure Vault (Γ : Setting) where
  (key : Deal Γ.ρ) (pair : Party Γ.ρ → B32)
  listed : Sid × ℕ → Option (Entry × Measure (Vec 257)) := fun _ => none
  drawn : Sid × ℕ → Option ((ℤ × Measure (Vec 257)) × Pair) := fun _ => none
  seed : Sid × ℕ → B32 := 0
abbrev Calls (Γ : Setting) := Prog ((Bytes ⊕ Ora Γ) ⊕ Ask Γ) (Two (Hashes Γ) Ask.Ans)
def ora (z : Ora Γ) : Calls Γ z.Ans := call (R := Two (Hashes Γ) Ask.Ans) (.inl (.inr z))
def ask (x : Ask Γ) : Calls Γ x.Ans := call (R := Two (Hashes Γ) Ask.Ans) (.inr x)
/-- The signed sum of what `i` shares with the other members: plus toward a later member, and minus toward an earlier one. -/
def signed {α : Type} [AddCommGroup α] (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (r : Party Γ.ρ → α) : α := ∑ l ∈ S.erase i, if i < l then r l else -r l
/-- The masks that party `i` adds for the members of `S`. -/
def masks {M : Type → Type 1} [Monad M] (mask : Party Γ.ρ → M Response) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : M Response :=
  signed S i <$> forMembers (S.erase i) 0 mask
/-- An integer vector modulo `p'`, and `c x/D` on the first part. The share `x` is held as an integer vector. -/
def modp (v : Common.Vec 7 ℤ) : Response := fun i => v i
def timesShare (c : Chal) (x : Pair) : Response := (Γ.ρ.D : ZMod 1048573)⁻¹ • scale c (modp x.1)
/-- How party `i` answers the operations. -/
def operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → Vault Γ → Calls Γ (x.Ans × Vault Γ)
  | .hash x, s => (·, s) <$> call (R := Two (Hashes Γ) Ask.Ans) (.inl (.inl x))
  | .ora z, s => (·, s) <$> ora z
  | .join id S B, s => do
    if ← ask (.join id S B) then
      let d ← sample (each B.size fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest s.key S i)))
      let d : ℕ → Option _ := padWith none fun n => some (d n)
      ask (.enter id fun n => (d n).map fun e => ⟨e.1, 0, 0⟩)
      pure (true, { s with listed := fun x => if x.1 = id then d x.2 else s.listed x })
    else pure (false, s)
  | .tag id, s => (·.map (·.1), s) <$> ask (.tag id)
  | .commit id S B b, s => do
    let sd ← sample (Common.unif B32); let cm ← ora (.padCommit id i b sd); let w ← ask (.spin id b)
    let r ← each B.K fun n => do
      match w, s.listed (id, B.number b n) with
      | some w, some p => do
        let d ← sample (committed B.line k.1.2 (Γ.Δ.rest s.key S i) p ((w i).at n))
        pure (some d, cells (image k.1.2 d.2) + (← ora (.cellPad id i b sd n)))
      | _, _ => pure (none, 0)
    pure ((cm, padWith 0 fun n => (r n).2), { s with
      seed := update s.seed (id, b) sd
      drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else s.drawn x })
  | .open id b .., s => pure (s.seed (id, b), s)
  | .score id S B n c, s => do
    match ← ask (.share id n), s.listed (id, n), s.drawn (id, n) with
    | some E, some p, some d => (fun x : ℤ => (E + x, s)) <$> sample (scored B.line (Γ.Δ.rest s.key S i) p.1.κ d.1.2 c)
    | _, _, _ => pure (0, s)
  | .prove id n ct x o, s => do
    let ℓ := (← ask (.link id (n / 4))).elim 0 (·.2 i)
    (fun ok : Bool => (if ok then some ℓ else none, s)) <$> ask (.prove id ⟨n, i, ct, x, o, ℓ⟩ ((s.drawn (id, n)).elim 0 (·.1.1)))
  | .link id g, s => (·.map (·.1), s) <$> ask (.link id g)
  | .check id x, s => (·, s) <$> ask (.check id x)
  | .respond id S n _ label x .., s => do
    let r ← masks (fun l => ora (.mask (s.pair l) label)) S i
    pure (modp ((s.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (s.key.share S i) + r, s)

/-! ## The scheme and the model -/
/-- The state of party `i` after the deal `d`, with the keys `K` for pairs. -/
def dealt (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : Public × Ledger Γ × Vault Γ :=
  (k, {}, { key := d.heldBy i, pair := fun l => K (min i l) (max i l) })
/-- The dealer deals until the check passes. The matrix is uniform and apart from its seed. -/
def dealing {Q : Type} {R : Q → Type} : Prog Q R ((types Γ).Pub × (Party Γ.ρ → Public × Ledger Γ × Vault Γ)) := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _)
  let k : Public := (a, image a.2 d.secret)
  pure ((k, d.estimate ∅), dealt k d K)
/-- The joined form over the ideal check. -/
abbrev scheme (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) where
  In := In Γ
  Out := Said Γ
  State := Public × Ledger Γ × Vault Γ
  Shared := Sid → Option (Pool Γ)
  Ask := Ask Γ
  Ans := Ask.Ans
  setup := (fun r => (r.1, r.2, fun _ => none)) <$> dealing
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s := (fun r => ((r.1.1, []), s.1, r.1.2, r.2)) <$> (control s.1 i run x s.2.1).serve (operate s.1 i) s.2.2
  ideal _ := check
  verify _ key M σ := accepts (world Γ).hash 75 key M σ
/-- The pools, with their orders, that honest parties were asked to join. -/
def joins (w : Log (scheme Γ)) : Finset (Sid × Order Γ) :=
  (w.events.filterMap fun | .step _ _ (.inr (.join id _ B)) _ _ => some (id, B) | _ => none).toFinset
/-- The blocks in which an honest party sent a response. -/
def answers (w : Log (scheme Γ)) : Finset (Sid × ℕ) :=
  (w.events.filterMap fun | .step _ _ (.inr (.answer id b _)) (.response _) _ => some (id, b) | _ => none).toFinset
/-- Static corruption of fewer than `T` parties, at most `Qa` attempts in pools, and at most `Qs` answered blocks. Sessions run side by side in any order. -/
def model (Γ : Setting) (Qa Qs : ℕ) : Model (scheme Γ) :=
  { Model.static fun c => c.T - 1 with
    allows w _ _
      | .inr (.join id _ B) => ∑ p ∈ insert (id, B) (joins w), p.2.size ≤ Qa
      | .inr (.answer id b _) => #(insert (id, b) (answers w)) ≤ Qs
      | _ => True }

end Glaze.Game.Joined
