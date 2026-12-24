import Ml87.Glaze.Joined.Statement.Numbers
-- A copy of `Glaze.Joined.Statement.Reductions` at the constants of ML-DSA-87.
/-! # The joined form over the ideal check: the reductions

Fix a set `U` of `T - 1` parties that holds the corrupt ones. No party of `U` holds the piece of `U`. The parties outside `U` are *hidden*.

1. `fill` (of `Centred/Game/Statement/Reductions`) runs the adversary and the honest parties of `U`, so that all of `U` may count as corrupt.
2. `simulate` runs the whole protocol against the game on blocks (`Statement/Core`) for the test `Setting.test`. It sends uniform values in place of pad commitments, padded cells, scores and responses. It
   draws the seed of a pad when it opens, and writes the oracles there. It follows the digest `e` to which one hidden member bound a block, and reads list, seeds and padded sums from the table of its
   oracles when the last hidden pad of this list opens. It asks for a release at the last hidden answer under one label.
3. `Test.forger` of the core runs the result beside the simulator of blocks.

Each step runs the adversary once. Each search for a preimage is a look-up in the simulator's own table. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-! ## The test -/
/-- A signer set and an order at a listed row, with one party whose view of each block the simulator follows if it can. -/
structure Team (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (served : #set = order.line.T' ∧ Γ.Δ.listed set order.row) (named : Party Γ.ρ)
/-- The hidden member of `S` whose view is followed: `j` if it is one, and else the first. -/
def lead (U : PieceSet Γ.ρ) (S : Finset (Party Γ.ρ)) (j : Party Γ.ρ) : Party Γ.ρ := if j ∈ S \ U.1 then j else (S \ U.1).min.untopD j
/-- A rest on the real scale. -/
def realRest (Γ : Setting) (d : Deal Γ.ρ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : RealPair := (Γ.ρ.D : ℝ)⁻¹ • real (Γ.Δ.rest d S i)
/-- The joined form as a test of the core. The adversary is handed all pieces but that of `U`, and all estimates. -/
abbrev Setting.test (Γ : Setting) (U : PieceSet Γ.ρ) (Z : ℝ) : Test where
  Known := Deal Γ.ρ
  Open := Deal Γ.ρ
  Team := Team Γ
  Member := Party Γ.ρ
  Twist := Twist Γ.R
  Latent := Entry × Twist Γ.R × ℤ × Measure (Vec 257)
  Entries := ℕ → Party Γ.ρ → Option Entry
  Toss := Party Γ.ρ → Spin Γ.R
  Proof := Party Γ.ρ → Score × ℤ
  seen := seen U
  crew A := A.set \ U.1
  size A := A.order.K
  rules A := A.order.rules
  dev A := A.order.line.dev
  dev₀ A := A.order.line.devZero
  rest d _ A := realRest Γ d A.set
  off o A := ∑ i ∈ A.set \ U.1, realRest Γ o A.set i - real o.secret
  draw d k A i w := do
    let x := Γ.Δ.rest d A.set i; let p ← listed (Γ.Δ.shape A.order.row x); let r ← committed A.order.line k.1.2 x p w
    pure ((p.1, w, r.1), r.2)
  score d _ A i l c := (scored A.order.line (Γ.Δ.rest d A.set i) l.1.κ l.2.2.2 c).map fun n => (n, ¬ l.1.Proves A.order.line l.2.1 c l.2.2.1 n)
  coin A := A.order.line.coin
  toss A := spun (Party Γ.ρ) Γ.R A.order.K
  passes A e ω k := Passes A.order.line (A.set ∩ U.1) (e k) fun l => (ω l).at k
  total A := total A.order.line #(A.set \ U.1)
  tilted A e := tilted A.order.line Z #(A.set \ U.1) A.order.K fun k c => Γ.heavy A.order.row (A.set ∩ U.1) (e k) c #(A.set \ U.1)
  top A := top A.order.line #(A.set \ U.1)
  safe A e ω k := Safe A.order.line (A.set ∩ U.1) (e k) fun l => (ω l).at k
  watched A := lead U A.set A.named
  twist A ω := (ω (lead U A.set A.named)).at

/-! ## The simulator of sessions -/
abbrev Table (Γ : Setting) := (z : Ora Γ) → Option z.Ans
/-- Pool, block and party. -/
abbrev Place (Γ : Setting) := Sid × ℕ × Party Γ.ρ
/-- What the simulator keeps. The shares of coins in its pools are uniform, and only those of `U` are read. -/
structure Sim (Γ : Setting) where
  table : Table Γ := fun _ => none
  pools : Sid → Option (Pool Γ) := fun _ => none
  /-- For a hidden party: the commitment with the padded cells, and the message and digest to which it bound the block. -/
  (made : Place Γ → Option (Dig × Block Γ (Pad 11)) := fun _ => none) (view : Place Γ → Option (Bytes × Dig) := fun _ => none)
  /-- The blocks whose attempts were steered. -/
  closed : Set (Sid × ℕ) := ∅
  /-- The scores that were sent, and for each label the responses short of the masks shared with `U`. -/
  (sent : Sid × ℕ → Party Γ.ρ → Option Score := fun _ _ => none) (bare : Dig → Party Γ.ρ → Option Response := fun _ _ => none)
/-- The number of block `b` of a pool in the core. -/
def place (id : Sid) (b : ℕ) : ℕ := Nat.pair (finFunctionFinEquiv id) b
/-- The entries of the parties of `U` for block `b`. -/
def Pool.cheating (U : PieceSet Γ.ρ) (p : Pool Γ) (b k : ℕ) (l : Party Γ.ρ) : Option Entry :=
  if l ∈ U.1 then ((p.entries l).bind (· (p.order.number b k))).map (·.entry) else none
/-- The share of the coin of attempt `n` on which a proof of `l` is read. -/
def Pool.part (p : Pool Γ) (n : ℕ) (l : Party Γ.ρ) : Score :=
  if l ∈ p.joined then (p.shares n).elim 0 (· l) else ((p.entries l).bind (· n)).elim 0 (·.E (Fin.ofNat _ n))
/-- The padded sum at place `n` of the tree with this root, if the table holds the way to it. -/
def sumAt (t : Table Γ) (id : Sid) (B : Order Γ) (b : ℕ) (root : Dig) (n : ℕ) : Option (Pad 11) := do
  let leaf ← HashTree.walk (fun x => anyOf fun y => t (.sumTree y.1 y.2) = some x) B.depth n root
  anyOf fun x => t (.sumLeaf id b n x) = some leaf
/-- The root and the seeds behind the digest `e`, if its list holds `cm` at the place of `i` and the table holds a seed for each other member. -/
def behind (t : Table Γ) (id : Sid) (b : ℕ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (cm e : Dig) : Option (Dig × (Party Γ.ρ → B32)) := do
  let y ← anyOf fun y : Dig × Dig => t (.bound y.1 y.2) = some e
  let cms ← anyOf fun cms => t (.padsListed cms) = some y.1
  (y.2, ·) <$> anyOf fun sd : Party Γ.ρ → B32 => cms i = some cm ∧ ∀ l ∈ S.erase i, cms l ≠ none ∧ t (.padCommit id l b (sd l)) = cms l
/-- What an opening steers on: the message, the padded sums that the table gives, and the seeds of the other members. -/
abbrev Closing (Γ : Setting) := Bytes × (ℕ → Option (Pad 11)) × (Party Γ.ρ → B32)
variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)
/-- It exists if the block was not steered before, and the pad of `i` is the last one to open in the list of the member that is followed. -/
def closing (t : Table Γ) (view : Place Γ → Option (Bytes × Dig)) (closed : Set (Sid × ℕ)) (id : Sid) (b : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ)
    (i : Party Γ.ρ) (cm : Dig) : Option (Closing Γ) :=
  (view (id, b, lead U S j)).bind fun v => if (id, b) ∉ closed then (behind t id b S i cm v.2).map fun y => (v.1, sumAt t id B b y.1, y.2) else none
/-- A program that calls the hash and the game on blocks. -/
abbrev OnCore := Prog (Bytes ⊕ (Γ.test U Z).Call) (Two (fun _ => Out) Test.Call.Reply)
variable {U Z} in
def core (x : (Γ.test U Z).Call) : OnCore U Z x.Reply := call (R := Two (fun _ => Out) Test.Call.Reply) (.inr x)
namespace Sim
/-- A typed oracle, from the simulator's table. -/
def ora {Q : Type} {R : Q → Type} (z : Ora Γ) (s : Sim Γ) : Prog Q R (z.Ans × Sim Γ) :=
  (s.table z).elim ((fun v => (v, { s with table := update s.table z (some v) })) <$> sample z.law) fun v => pure (v, s)
/-- The check. The first read of the toss of a block starts this block in the core, on the entries of `U`. -/
def check (s : Sim Γ) (caller : Option (Party Γ.ρ)) (x : Ask Γ) : OnCore U Z (x.Ans × Sim Γ) :=
  (poolFor s.pools x).elim (pure (x.refuse, s)) fun p => (fun r => (r.1, { s with pools := update s.pools x.pool (some r.2) })) <$>
    p.serve sample (fun p b => do
      let ω ← if h : #p.set = p.order.line.T' ∧ Γ.Δ.listed p.set p.order.row then core (.start (place x.pool b) ⟨p.set, p.order, h, j⟩ (p.cheating U b)) else pure none
      ω.elim (sample (spun _ Γ.R p.order.K)) pure) (fun _ _ _ => sample (Common.unif _)) caller x
end Sim
/-- Opens the nonce of the hidden party `i` in attempt `n` of block `b`, and writes its pad. It steers if there is a padded sum to steer on. -/
def opening (i : Party Γ.ρ) (id : Sid) (b : ℕ) (p : Pool Γ) (ω : Party Γ.ρ → Spin Γ.R) (sd : B32) (padded : Block Γ (Pad 11)) (last : Option (Closing Γ))
    (s : Sim Γ) (n : Fin p.order.K) : OnCore U Z (Sim Γ) := do
  let (w, s) ← (last.bind fun x => (x.2.1 n).map (x.1, ·, x.2.2)).elim ((·, s) <$> core (.act (place id b) n (.draw i ((ω i).at n)))) fun (msg, sum, seeds) => do
    let (pads, s) ← (forMembers (M := Prog (Ora Γ) Ora.Ans) (p.set.erase i) 0 fun l => call (Ora.cellPad id l b (seeds l) n)).serve Sim.ora s
    (·, s) <$> core (.act (place id b) n (.last i ((ω i).at n) msg (sum - ∑ l ∈ p.set.erase i, pads l - padded n)))
  pure { s with table := update s.table (.cellPad id i b sd n) (some (padded n - cells (w.getD 0))) }
/-- How the simulator answers the operations of the hidden party `i`, from the open part `o` of the deal and the keys `K` for pairs. -/
def pretend (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : (x : Op Γ) → Sim Γ → OnCore U Z (x.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> call (R := Two (fun _ => Out) Test.Call.Reply) (.inl x)
  | .ora z, s => Sim.ora z s
  | .join id S B, s => do
    let (ok, s) ← s.check U Z j (some i) (.join id S B)
    if ok then (fun r => (true, r.2)) <$> s.check U Z j (some i) (.enter id fun _ => none) else pure (false, s)
  | .tag id, s => (fun r => (r.1.map (·.1), r.2)) <$> s.check U Z j (some i) (.tag id)
  | .commit id _ B b, s => do
    let (_, s) ← s.check U Z j (some i) (.spin id b)
    let r ← Prod.map (·) (padWith 0) <$> sample (Common.unif (Dig × (Fin B.K → Pad 11)))
    pure (r, { s with made := update s.made (id, b, i) (some r) })
  | .open id b msg e, s => do
    let sd ← sample (Common.unif B32)
    let some p := s.pools id | pure (sd, s)
    let some ω := p.spins b | pure (sd, s)
    let some (cm, padded) := s.made (id, b, i) | pure (sd, s)
    let s := { s with view := update s.view (id, b, i) (some (msg, e)) }
    let last := closing U j s.table s.view s.closed id b p.set p.order i cm
    let s ← (List.finRange p.order.K).foldlM (opening U Z i id b p ω sd padded last) s
    pure (sd, { s with table := update s.table (.padCommit id i b sd) (some cm), closed := if last.isSome then insert (id, b) s.closed else s.closed })
  | .score id S B n c, s => do
    let (_, s) ← s.check U Z j (some i) (.share id n)
    let known := (s.pools id).elim 0 fun p => p.tossed.elim 0 (·.due n) + ∑ l ∈ p.joined ∩ U.1, p.part n l
    let x ← (← core (.act (place id (n / B.K)) (n % B.K) (.score i c))).elim (sample (Common.unif Score)) fun v =>
      pure (v - known - ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0)
    pure (x, { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some x)) })
  | .prove id n ct x o, s => do
    let (u, s) ← s.check U Z j (some i) (.link id (n / 4))
    pure (u.elim (none, s) fun u => (some (u.2 i), { s with pools := update s.pools id ((s.pools id).map fun p => { p with proved := update p.proved ⟨n, i, ct, x, o, u.2 i⟩ (some 0) }) }))
  | .link id g, s => (fun r => (r.1.map (·.1), r.2)) <$> s.check U Z j (some i) (.link id g)
  | .check id x, s => s.check U Z j (some i) (.check id x)
  | .respond id S n ct label x os ls, s => do
    let (r, s) ← (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask (K (min i l) (max i l)) label)) (S ∩ U.1) i).serve Sim.ora s
    let others := (S \ U.1).erase i
    let z ← (s.pools id).elim (pure 0) fun p =>
      if ∀ l ∈ others, s.bare label l ≠ none then
        (fun y => modp (y.getD 0).1 + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) x.2 (o.share S l) - scale x.2 (modp o.secret.1) - ∑ l ∈ others, (s.bare label l).getD 0) <$>
          core (.act (place id (n / p.order.K)) (n % p.order.K) (.release fun l => (os l - p.part n l, (p.proved ⟨n, l, ct, x, os l, ls l⟩).getD 0)))
      else sample (Common.unif Response)
    pure (z + r, { s with bare := update s.bare label (update (s.bare label) i (some z)) })
/-- How the simulator answers the moves of an adversary that has corrupted `U`. It keeps the log and the public states. -/
def simulating (Qa Qs : ℕ) (k : Public) (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    (x : Move (scheme Γ)) → Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ → OnCore U Z (x.Reply × Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ)
  | .oracle (.inl x), g => (·, g) <$> call (R := Two (fun _ => Out) Test.Call.Reply) (.inl x)
  | .oracle (.inr z), g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> Sim.ora z g.2.2
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ U.1 then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> g.2.2.check U Z j c x else pure (none, g)
  | .step i run x, g => if i ∉ U.1 ∧ (model Γ Qa Qs).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then
      (fun r => (some (r.1.1, []), g.1.add (.step i run x r.1.1 []), update g.2.1 i r.1.2, r.2)) <$> (control k i run x (g.2.1 i)).serve (pretend U Z j o K i) g.2.2
    else pure (none, g)
/-- The adversary of the game on blocks. It follows the views of `j` where `j` is a hidden member. -/
def simulate (Qa Qs : ℕ) (A : Adversary (scheme Γ) (Forgery (types Γ))) : (Γ.test U Z).Player (Bytes × Sig) := fun o => do
  let k ← core .key; let K ← sample (Common.unif _)
  let pub := (k, o.estimate ∅)
  let (f, _) ← (A (pub, fun i => if i ∈ U.1 then some (dealt k o K i) else none)).serve (simulating U Z j Qa Qs k o K) (⟨pub, U.1.toList.map .corrupt⟩, fun _ => {}, {})
  pure (f.msg, f.sig)

end Glaze.Game.Joined
