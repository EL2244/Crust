import Ml87.Glaze.Centred.Game.Statement.Attempt
import Common.Threshold
-- A copy of `Glaze.Centred.Game.Statement.Protocol` at the constants of ML-DSA-87.
/-! # Glaze over an ideal check of scores: the protocol

Sections 9 and 10 of specs/glaze.md with the orders of section 7 of specs/glaze-centred.md, as a scheme of `Common/Threshold`. The steps Commit, Reveal, Score, Prove and Answer are those
of the specification, with pads, commitments, contents and masks from random oracles. One ideal resource, the *check*, stands for
the pool of section 7 and for the proofs.

* It deals each attempt of a pool a coin `E` in uniform shares, once to each member.
* It keeps the values that each member enters before the toss, and tosses once all members have entered and the network asks.
* It takes a proof of a score if the relation holds on the entered values, the toss and the true share, and tells anyone
  which statements were proved.

The check reads no list of corrupt parties. It draws the coin and the toss of an attempt when they are first read, as a random oracle
does. `Statement/Pool` replaces it by the steps of the specification.

A message is the string `M'` of FIPS 204. The specification signs `0 ‖ 0 ‖ M`, the pure mode with an empty context. Here a party signs each string
that it approved, for any listed set, and a forgery may name any other string. One honest approval, for any set, excuses a string. A party refuses a pool for a set and row that are not listed. Prove also
says the challenge, which is public. A pool
name is joined once.

A step is written in two parts. `control` holds the checks and the public state of a party. It reaches the secrets of the party
through *operations*, which `operate` answers. A reduction runs the same `control` and answers the operations in another way. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image

/-- All that is fixed before the key is made. -/
structure Setting where
  (ρ : Row) (R : Rotation) (Δ : Dealer ρ)
  /-- The rules of steering, for the number of a row and a file. -/
  rules : ℕ → Bytes → Rules
  /-- The sampler for heavy draws (`Statement/Terms`), for each row. The reductions run it, and no party reads it. -/
  heavy : ℕ → Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist R) × ℤ)
/-- The row with the number `r`. Of the row `ρ` the steps read the key alone. -/
abbrev Setting.row (Γ : Setting) (r : ℕ) : Row := Γ.Δ.row r
/-- The rules of the specifications: SteerC on the file at a centred row, and Steer at a plain row. -/
def Dealer.steering {ρ : Row} (Δ : Dealer ρ) (r : ℕ) (file : Bytes) : Rules :=
  let σ := Δ.row r; if σ.Centred then .centred σ.T' σ.dev₂ (.read file) else .plain σ.ten σ.T' σ.dev₂
variable {Γ : Setting}
abbrev B32 := Fin 32 → Fin 256
abbrev Response := Common.Vec 7 Fq
/-- One value for each attempt of a block. A step reads as many as a block of its row has. -/
abbrev Block (_ : Setting) (α : Type) := ℕ → α
/-- The values `f`, and `d` beyond them. -/
def padWith {α : Type} {n : ℕ} (d : α) (f : Fin n → α) (k : ℕ) : α := if h : k < n then f ⟨k, h⟩ else d
/-- What a pool is asked for: a count of blocks, the number of a row, the digest in its steering name if it has one, and a file. In the layers up to `Statement/Extract` the
adversary chooses all four for each pool, and the members hold them alike. `Centred/Statement/Names` has parties that install files and find them by their names. -/
structure Order (Γ : Setting) where (blocks row : ℕ) (name : Option Dig := none) (file : Bytes := [])
instance : Zero (Order Γ) := ⟨⟨0, 0, none, []⟩⟩
namespace Order
variable (B : Order Γ)
/-- The attempts in a block and in the pool, and the number of attempt `k` of block `b`. -/
abbrev K : ℕ := (Γ.row B.row).K
abbrev size : ℕ := B.blocks * B.K
def number (b k : ℕ) : ℕ := b * B.K + k
abbrev rules : Rules := Γ.rules B.row B.file
/-- The cells of a block, in the length and width of the row. -/
def read (x : Block Γ (Pad 11)) : Block Γ (Pad 11) := padWith 0 fun n : Fin B.K => trim B.rules.ten (x n)
end Order
/-- What Reveal binds a block to: the message, each member's commitment to its pad, and the sums of padded cells. -/
structure View (Γ : Setting) where (msg : Bytes) (cms : Party Γ.ρ → Dig) (sums : Block Γ (Pad 11))

/-! ## Oracles -/
/-- The typed random oracles beside `H`. A pool has a name of 32 bytes. -/
inductive Ora (Γ : Setting)
  | padCommit (id : B32) (i : Party Γ.ρ) (b : ℕ) (seed : B32)
  | cellPad (id : B32) (i : Party Γ.ρ) (b : ℕ) (seed : B32) (k : ℕ)
  | content (id : B32) (tag : Dig) (b : ℕ) (mu : Bytes) (cms : Party Γ.ρ → Option Dig) (sums : Block Γ (Pad 11))
  | mask (key : B32) (content : Dig) (n : ℕ)
abbrev Ora.Ans : Ora Γ → Type | padCommit .. | content .. => Dig | cellPad .. => Pad 11 | mask .. => Response
def Ora.law : (z : Ora Γ) → PMF z.Ans
  | padCommit .. | content .. => Common.unif Dig | cellPad .. => Common.unif (Pad 11) | mask .. => Common.unif Response
abbrev world (Γ : Setting) : World := .romWith (Ora.law (Γ := Γ))
/-- The answers of `H` and of the typed oracles. -/
abbrev Hashes (Γ : Setting) : Bytes ⊕ Ora Γ → Type := Two (fun _ => Out) Ora.Ans

/-! ## The ideal check -/
/-- A statement: attempt, prover, content, challenge and sent score. -/
abbrev Claimed (Γ : Setting) := ℕ × Party Γ.ρ × Dig × Chal × Score
/-- One pool in the check. A proved statement is kept with its radius. -/
structure Pool (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ)
  joined : Finset (Party Γ.ρ) := ∅
  entries : Party Γ.ρ → Option (ℕ → Option Entry) := fun _ => none
  tag : Option Dig := none
  twists : ℕ → Option (Party Γ.ρ → Twist Γ.R) := fun _ => none
  shares : ℕ → Option (Party Γ.ρ → Score) := fun _ => none
  proved : Claimed Γ → Option ℤ := fun _ => none
inductive Ask (Γ : Setting)
  | join (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) | enter (id : B32) (e : ℕ → Option Entry) | toss (id : B32) | tag (id : B32)
  | twist (id : B32) (n : ℕ) | share (id : B32) (n : ℕ) | prove (id : B32) (n : ℕ) (ct : Dig) (c : Chal) (o : Score) (r : ℤ)
  | check (id : B32) (x : Claimed Γ)
abbrev Ask.Ans : Ask Γ → Type
  | join .. | prove .. | check .. => Bool | enter .. | toss _ => Unit | tag _ => Option Dig
  | twist .. => Option (Party Γ.ρ → Twist Γ.R) | share .. => Option Score
def Ask.pool : Ask Γ → B32 | join id .. | enter id _ | toss id | tag id | twist id _ | share id _ | prove id .. | check id _ => id
def Ask.refuse : (x : Ask Γ) → x.Ans
  | join .. | prove .. | check .. => false | enter .. | toss _ => () | tag _ | twist .. | share .. => none
/-- The value in a cell of a table, drawn at the first read. -/
def cell {M : Type → Type 1} [Monad M] {ι α : Type} (t : ι → Option α) (n : ι) (draw : M α) : M (α × (ι → Option α)) :=
  (t n).elim ((fun a => (a, update t n (some a))) <$> draw) fun a => pure (a, t)
/-- Uniform shares of a coin of the row `r` among the members of `S`. -/
def sharing (S : Finset (Party Γ.ρ)) (r : ℕ) : PMF (Party Γ.ρ → Score) := do
  let E ← (Γ.row r).coin
  given (Common.unif _) fun u => ∑ l ∈ S, u l = E.1
/-- One call on a pool, where `tossing` and `dealing` draw the twists and the shares of an attempt. -/
def Pool.serve {M : Type → Type 1} [Monad M] (fresh : M Dig) (tossing : Pool Γ → ℕ → M (Party Γ.ρ → Twist Γ.R))
    (dealing : Pool Γ → M (Party Γ.ρ → Score)) (p : Pool Γ) : Option (Party Γ.ρ) → (x : Ask Γ) → M (x.Ans × Pool Γ)
  | some i, .join _ S B =>
    pure (if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined then (true, { p with joined := insert i p.joined }) else (false, p))
  | some i, .enter _ e => pure ((), if i ∈ p.joined ∧ p.entries i = none then { p with entries := update p.entries i (some e) } else p)
  | none, .toss _ => if p.tag = none ∧ ∀ l ∈ p.set, p.entries l ≠ none then (fun t => ((), { p with tag := some t })) <$> fresh
      else pure ((), p)
  | _, .tag _ => pure (p.tag, p)
  | _, .twist _ n => if p.tag ≠ none ∧ n < p.order.size then
      (fun r => (some r.1, { p with twists := r.2 })) <$> cell p.twists n (tossing p n) else pure (none, p)
  | some i, .share _ n => if i ∈ p.joined ∧ n < p.order.size then
      (fun r => (some (r.1 i), { p with shares := r.2 })) <$> cell p.shares n (dealing p) else pure (none, p)
  | some i, .prove _ n ct c o r => if p.tag ≠ none ∧ i ∈ p.set ∧ n < p.order.size then do
      let w ← cell p.twists n (tossing p n); let E ← cell p.shares n (dealing p)
      let ok := ∃ e ∈ (p.entries i).bind (· n), e.Proves (Γ.row p.order.row) (w.1 i) c r (o - E.1 i)
      pure (ok, { p with twists := w.2, shares := E.2, proved := if ok then update p.proved (n, i, ct, c, o) (some r) else p.proved })
    else pure (false, p)
  | _, .check _ x => pure (p.proved x ≠ none, p)
  | _, x => pure (x.refuse, p)
/-- The pool that a call names. The first call to join makes it, for a set of the size of its row and fewer than `2¹⁶` attempts. -/
def poolFor (z : B32 → Option (Pool Γ)) : Ask Γ → Option (Pool Γ)
  | .join id S B => (z id).or (if #S = (Γ.row B.row).T' ∧ B.size < 2 ^ 16 then some { set := S, order := B } else none)
  | x => z x.pool
/-- The check. -/
def check (caller : Option (Party Γ.ρ)) (x : Ask Γ) (z : B32 → Option (Pool Γ)) :
    Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (x.Ans × (B32 → Option (Pool Γ))) :=
  (poolFor z x).elim (pure (x.refuse, z)) fun p => (fun r => (r.1, update z x.pool (some r.2))) <$>
    p.serve (sample (Common.unif _)) (fun _ _ => sample (indep fun _ => Γ.R.twist)) (fun p => sample (sharing p.set p.order.row)) caller x

/-! ## The steps of a party -/
inductive In (Γ : Setting)
  | join (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) | ready (id : B32) | commit (id : B32) (b : ℕ)
  | reveal (id : B32) (b : ℕ) (cms : Party Γ.ρ → Dig) (sums : Block Γ (Pad 11)) | score (id : B32) (b : ℕ) (seeds : Party Γ.ρ → B32)
  | prove (id : B32) (b k : ℕ) (os : Party Γ.ρ → Score) | answer (id : B32) (b : ℕ)
inductive Said (Γ : Setting)
  | refused | done | commit (cm : Dig) (padded : Block Γ (Pad 11)) | seed (sd : B32) | scores (o : Block Γ Score)
  | proved (ct : Dig) (k : ℕ) (c : Chal) (o : Score) | response (z : Response)
/-- The state of a block. -/
inductive Stage (Γ : Setting)
  | fresh | committed (cm : Dig) | bound (v : View Γ) (ct : Dig) | scored (ct : Dig) (picks : Block Γ (Option Chal)) (o : Block Γ Score)
  | proved (ct : Dig) (k : ℕ) (c : Chal) (os : Party Γ.ρ → Score) | used
/-- A pool at a party. It is ready once it holds the tag of the toss. -/
structure Held (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (tag : Option Dig := none) (stage : ℕ → Stage Γ := fun _ => .fresh)
/-- The public state of a party: the message that each run approved, and the pools. -/
structure Ledger (Γ : Setting) where
  (approved : ℕ → Option Bytes := fun _ => none) (pools : B32 → Option (Held Γ) := fun _ => none)
def Ledger.staged (l : Ledger Γ) (id : B32) (p : Held Γ) (b : ℕ) (s : Stage Γ) : Ledger Γ :=
  { l with pools := update l.pools id (some { p with stage := update p.stage b s }) }
/-- The operations of a step: calls of the oracles, and work on secrets or on the check. -/
inductive Op (Γ : Setting)
  | hash (x : Bytes) | ora (z : Ora Γ) | join (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) | tag (id : B32)
  | commit (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) | «open» (id : B32) (b : ℕ) (v : View Γ)
  | score (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : ℕ) (c : Chal)
  | prove (id : B32) (n : ℕ) (ct : Dig) (c : Chal) (o : Score)
  | check (id : B32) (x : Claimed Γ)
  | respond (id : B32) (S : Finset (Party Γ.ρ)) (n : ℕ) (ct : Dig) (c : Chal) (os : Party Γ.ρ → Score)
abbrev Op.Ans : Op Γ → Type
  | hash _ => Out | ora z => z.Ans | join .. | prove .. | check .. => Bool | tag _ => Option Dig
  | commit .. => Dig × Block Γ (Pad 11) | «open» .. => B32 | score .. => Score | respond .. => Response
abbrev Code (Γ : Setting) := Prog (Op Γ) Op.Ans
def op (x : Op Γ) : Code Γ x.Ans := call x
/-- One value for each member of `S`, in order, and `d` for the other parties. -/
def forMembers {M : Type → Type 1} [Monad M] {α : Type} (S : Finset (Party Γ.ρ)) (d : α) (f : Party Γ.ρ → M α) : M (Party Γ.ρ → α) :=
  each _ fun l => if l ∈ S then f l else pure d
/-- The challenge that the rules `R` pick for the opened sum `x`, or `none` for a void attempt. -/
def steer (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Code Γ (Option Chal) := do
  let y ← each 64 fun j => op (.hash (mu ++ w1Encode (R.high k x j)))
  let c ← challenges (fun ct => op (.hash (List.ofFn ct))) y
  pure ((R.pick k x c).map c)

abbrev types (Γ : Setting) : Types :=
  { Id := Party Γ.ρ, Card := Party Γ.ρ, Pub := Public × Pair, Key := PK, Msg := Bytes, Sig := Sig }
/-- The one key and its committee. -/
def holding (k : Public) : Holding (types Γ) := ⟨k.pk, Γ.ρ.T, univ, 0⟩
/-- The checks and the public state of party `i`. A refused step leaves the party's state as it was, but a refused Prove on a scored block or Answer on a proved block uses the block up. A Join that is refused for a long entry has already joined the pool in the check, so the party cannot join it again. -/
def control (k : Public) (i : Party Γ.ρ) (run : ℕ) : Command (types Γ) ⊕ In Γ → Ledger Γ → Code Γ (Said Γ × Ledger Γ)
  | .inl (.sign r), l => pure (if r.share = holding k then (.done, { l with approved := update l.approved run (some r.msg) })
      else (.refused, l))
  | .inl _, l => pure (.refused, l)
  | .inr (.join id S B), l => if l.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then do
      if ← op (.join id S B) then pure (.done, { l with pools := update l.pools id (some { set := S, order := B }) })
      else pure (.refused, l)
    else pure (.refused, l)
  | .inr (.ready id), l => match l.pools id with
    | some p => do
      let t ← op (.tag id)
      pure (if p.tag = none ∧ t ≠ none then (.done, { l with pools := update l.pools id (some { p with tag := t }) }) else (.refused, l))
    | none => pure (.refused, l)
  | .inr (.commit id b), l => match l.pools id with
    | some p => if p.tag ≠ none ∧ b < p.order.blocks ∧ p.stage b = .fresh then do
        let (cm, padded) ← op (.commit id p.set p.order b); pure (.commit cm (p.order.read padded), l.staged id p b (.committed cm))
      else pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.reveal id b cms sums), l => match l.pools id, l.approved run with
    | some p, some M => if p.stage b = .committed (cms i) then do
        let mu ← digest (fun x => op (.hash x)) k.pk M; let sums := p.order.read sums
        let ct ← op (.ora (.content id (p.tag.getD 0) b mu (fun j => if j ∈ p.set then some (cms j) else none) sums))
        let v : View Γ := ⟨M, cms, sums⟩
        pure (.seed (← op (.open id b v)), l.staged id p b (.bound v ct))
      else pure (.refused, l)
    | _, _ => pure (.refused, l)
  | .inr (.score id b seeds), l => match l.pools id with
    | some p => match p.stage b with
      | .bound v ct => do
        let cms ← forMembers p.set 0 fun j => op (.ora (.padCommit id j b (seeds j)))
        if ∀ j ∈ p.set, cms j = v.cms j then do
          let mu ← digest (fun x => op (.hash x)) k.pk v.msg
          let r ← each p.order.K fun n => do
            let pads ← forMembers p.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))
            let c ← steer p.order.rules k mu (v.sums n - ∑ j ∈ p.set, trim p.order.rules.ten (pads j))
            (c, ·) <$> c.elim (pure 0) fun c => op (.score id p.set p.order (p.order.number b n) c)
          let o := padWith 0 fun n => (r n).2
          pure (.scores o, l.staged id p b (.scored ct (padWith none fun n => (r n).1) o))
        else pure (.refused, l)
      | _ => pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.prove id b n os), l => match l.pools id with
    | some p => match p.stage b with
      | .scored ct picks o => match picks n with
        | some c => if os i = o n ∧ (Γ.row p.order.row).InWindow (∑ j ∈ p.set, os j) then do
            if ← op (.prove id (p.order.number b n) ct c (o n)) then pure (.proved ct n c (o n), l.staged id p b (.proved ct n c os))
            else pure (.refused, l.staged id p b .used)
          else pure (.refused, l.staged id p b .used)
        | none => pure (.refused, l.staged id p b .used)
      | _ => pure (.refused, l)
    | none => pure (.refused, l)
  | .inr (.answer id b), l => match l.pools id with
    | some p => match p.stage b with
      | .proved ct n c os => do
        let ok ← forMembers (p.set.erase i) true fun j => op (.check id (p.order.number b n, j, ct, c, os j))
        if ∀ j, ok j then pure (.response (← op (.respond id p.set (p.order.number b n) ct c os)), l.staged id p b .used)
        else pure (.refused, l.staged id p b .used)
      | _ => pure (.refused, l)
    | none => pure (.refused, l)

/-- The secrets of a party: its part of the key, the keys that it shares with each other party, and its draws. -/
structure Vault (Γ : Setting) where
  (key : Deal Γ.ρ) (pair : Party Γ.ρ → B32)
  listed : B32 × ℕ → Option (Entry × Measure (Vec 257)) := fun _ => none
  drawn : B32 × ℕ → Option ((ℤ × Measure (Vec 257)) × Pair) := fun _ => none
  seed : B32 × ℕ → B32 := 0
abbrev Calls (Γ : Setting) := Prog ((Bytes ⊕ Ora Γ) ⊕ Ask Γ) (Two (Hashes Γ) Ask.Ans)
def ora (z : Ora Γ) : Calls Γ z.Ans := call (R := Two (Hashes Γ) Ask.Ans) (.inl (.inr z))
def ask (x : Ask Γ) : Calls Γ x.Ans := call (R := Two (Hashes Γ) Ask.Ans) (.inr x)
/-- The masks that party `i` adds for the members of `S`: plus for a later member, and minus for an earlier one. -/
def masks {M : Type → Type 1} [Monad M] (mask : Party Γ.ρ → M Response) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : M Response := do
  let r ← forMembers (S.erase i) 0 mask
  pure (∑ l ∈ S.erase i, if i < l then r l else -r l)
/-- `c x/D` on the first part, modulo `q`. -/
def timesShare (c : Chal) (x : Pair) : Response := (Γ.ρ.D : Fq)⁻¹ • scale c (modq x.1)
/-- How party `i` answers the operations. -/
def operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → Vault Γ → Calls Γ (x.Ans × Vault Γ)
  | .hash x, s => (·, s) <$> call (R := Two (Hashes Γ) Ask.Ans) (.inl (.inl x))
  | .ora z, s => (·, s) <$> ora z
  | .join id S B, s => do
    if ← ask (.join id S B) then
      let d ← sample (each B.size fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest s.key S i)))
      let d (n : ℕ) := if h : n < B.size then some (d ⟨n, h⟩) else none
      if ∀ n, ∀ e ∈ d n, e.1.Fits then
        ask (.enter id fun n => (d n).map (·.1))
        pure (true, { s with listed := fun x => if x.1 = id then d x.2 else s.listed x })
      else pure (false, s)
    else pure (false, s)
  | .tag id, s => (·, s) <$> ask (.tag id)
  | .commit id S B b, s => do
    let sd ← sample (Common.unif B32); let cm ← ora (.padCommit id i b sd)
    let r ← each B.K fun n => do
      match ← ask (.twist id (B.number b n)), s.listed (id, B.number b n) with
      | some w, some p => do
        let d ← sample (committed (Γ.row B.row) k.1.2 (Γ.Δ.rest s.key S i) p (w i))
        pure (some d, cellsAt B.rules.ten (image k.1.2 d.2) + (← ora (.cellPad id i b sd n)))
      | _, _ => pure (none, 0)
    pure ((cm, padWith 0 fun n => (r n).2), { s with
      seed := update s.seed (id, b) sd
      drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else s.drawn x })
  | .open id b _, s => pure (s.seed (id, b), s)
  | .score id S B n c, s => do
    match ← ask (.share id n), s.listed (id, n), s.drawn (id, n) with
    | some E, some p, some d => (fun x : ℤ => (E + x, s)) <$> sample (scored (Γ.row B.row) (Γ.Δ.rest s.key S i) p.1.κ d.1.2 c)
    | _, _, _ => pure (0, s)
  | .prove id n ct c o, s => (·, s) <$> ask (.prove id n ct c o ((s.drawn (id, n)).elim 0 (·.1.1)))
  | .check id x, s => (·, s) <$> ask (.check id x)
  | .respond id S n ct c _, s => do
    let r ← masks (fun l => ora (.mask (s.pair l) ct n)) S i
    pure (modq ((s.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (s.key.share S i) + r, s)

/-! ## The scheme and the model -/
/-- The state of party `i` after the deal `d`, with the keys `K` for pairs. -/
def dealt (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : Public × Ledger Γ × Vault Γ :=
  (k, {}, { key := d.heldBy i, pair := fun l => K (min i l) (max i l) })
/-- Glaze over the ideal check. The dealer deals until the check passes. The matrix is uniform and apart from its seed. -/
abbrev scheme (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) where
  In := In Γ
  Out := Said Γ
  State := Public × Ledger Γ × Vault Γ
  Shared := B32 → Option (Pool Γ)
  Ask := Ask Γ
  Ans := Ask.Ans
  setup := do
    let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _)
    let k : Public := (a, image a.2 d.secret)
    pure ((k, d.estimate ∅), dealt k d K, fun _ => none)
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s := (fun r => ((r.1.1, []), s.1, r.1.2, r.2)) <$> (control s.1 i run x s.2.1).serve (operate s.1 i) s.2.2
  ideal _ := check
  verify _ key M σ := accepts (world Γ).hash 75 key M σ
/-- The pools, with their orders, that honest parties were asked to join. -/
def joins (w : Log (scheme Γ)) : Finset (B32 × Order Γ) :=
  (w.events.filterMap fun | .step _ _ (.inr (.join id _ B)) _ _ => some (id, B) | _ => none).toFinset
/-- The blocks in which an honest party sent a response. -/
def answers (w : Log (scheme Γ)) : Finset (B32 × ℕ) :=
  (w.events.filterMap fun | .step _ _ (.inr (.answer id b)) (.response _) _ => some (id, b) | _ => none).toFinset
/-- Static corruption of fewer than `T` parties, at most `Qa` attempts in pools, and at most `Qs` answered blocks. Sessions run
side by side in any order. -/
def model (Γ : Setting) (Qa Qs : ℕ) : Model (scheme Γ) :=
  { Model.static fun c => c.T - 1 with
    allows w _ _
      | .inr (.join id _ B) => ∑ p ∈ insert (id, B) (joins w), p.2.size ≤ Qa
      | .inr (.answer id b) => #(insert (id, b) (answers w)) ≤ Qs
      | _ => True }

end Glaze.Game
