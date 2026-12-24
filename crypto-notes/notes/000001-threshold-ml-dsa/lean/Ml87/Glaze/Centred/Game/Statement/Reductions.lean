import Ml87.Glaze.Centred.Game.Statement.Terms
import Ml87.Glaze.Centred.JointTest.Statement.Core
import Common.Threshold.Rounds
-- A copy of `Glaze.Centred.Game.Statement.Reductions` at the constants of ML-DSA-87.
/-! # Glaze over an ideal check: the reductions

Fix a set `U` of `T - 1` parties that holds the corrupt ones. No party of `U` holds the piece of `U`. The parties outside `U` are *hidden*.

1. `fill` runs the adversary and the honest parties of `U`, so that all of `U` may count as corrupt.
2. `simulate` runs the whole protocol against the game on attempts (`JointTest/Statement/Core`) for the test `Setting.test`. It sends uniform
   values in place of pad commitments, padded cells, scores and responses. It draws the seed of a pad when it opens, and writes
   the oracles there. It reads the pads of cheaters from the table of its oracle.
3. `Test.forger` of the core runs the result beside the simulator of attempts.

Each step runs the adversary once. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image

/-! ## More corrupt parties -/
section Fill
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C : Finset τ.Id)
/-- Answers the adversary from its own log and the states of the machines that it runs, and passes all other moves on. -/
def filling : (x : Move S) → Log S × (τ.Id → Option S.State) →
    Prog (Move S) Move.Reply (x.Reply × Log S × (τ.Id → Option S.State))
  | .oracle x, g => (·, g) <$> call (R := Move.Reply) (Move.oracle x)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (·, g) <$> call (R := Move.Reply) (Move.ideal c x) else pure (none, g)
  | .step i run x, g => if i ∉ C ∧ M.allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then do
      let r ← (g.2 i).elim ((·.map (·, none)) <$> call (R := Move.Reply) (Move.step i run x)) fun s => do
        (·.map fun y => (y.1, some y.2)) <$> Rounds.obey i (S.step i run x (← sample S.coins) s)
      pure (r.elim (none, g) fun y => (some y.1, g.1.add (.step i run x y.1.1 y.1.2), update g.2 i y.2))
    else pure (none, g)
/-- The adversary that is given more states than those of `C`, and runs the further machines by their code. -/
def fill (A : Adversary S α) : Adversary S α := fun (pub, st) => Prod.fst <$>
  (A (pub, fun i => if i ∈ C then st i else none)).serve (filling M C) (⟨pub, C.toList.map .corrupt⟩, st)
end Fill

variable {Γ : Setting}
/-! ## The test -/
/-- A signer set and an order at a listed row, with one party whose view of each block the simulator follows if it can. -/
structure Team (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (served : #set = (Γ.row order.row).T' ∧ Γ.Δ.listed set order.row) (named : Party Γ.ρ)
/-- The hidden member of `S` whose view is followed: `j` if it is one, and else the first. -/
def lead (U : PieceSet Γ.ρ) (S : Finset (Party Γ.ρ)) (j : Party Γ.ρ) : Party Γ.ρ :=
  if j ∈ S \ U.1 then j else (S \ U.1).min.untopD j
/-- A rest on the real scale. -/
def realRest (Γ : Setting) (d : Deal Γ.ρ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : RealPair := (Γ.ρ.D : ℝ)⁻¹ • real (Γ.Δ.rest d S i)
/-- Glaze as a test of the core. The adversary is handed all pieces but that of `U`, and all estimates. -/
abbrev Setting.test (Γ : Setting) (U : PieceSet Γ.ρ) (Z : ℝ) : Test where
  Known := Deal Γ.ρ
  Open := Deal Γ.ρ
  Team := Team Γ
  Member := Party Γ.ρ
  Twist := Twist Γ.R
  Latent := Entry × Twist Γ.R × ℤ × Measure (Vec 257)
  Entries := Party Γ.ρ → Option Entry
  Toss := Party Γ.ρ → Twist Γ.R
  Proof := Party Γ.ρ → Score × ℤ
  seen d := ⟨update d.piece U 0, d.estimate⟩
  crew A := A.set \ U.1
  rules A := A.order.rules
  dev A := (Γ.row A.order.row).dev
  dev₀ A := (Γ.row A.order.row).devZero
  rest d _ A := realRest Γ d A.set
  off o A := ∑ i ∈ A.set \ U.1, realRest Γ o A.set i - real o.secret
  draw d k A i w := do
    let x := Γ.Δ.rest d A.set i; let p ← listed (Γ.Δ.shape A.order.row x); let r ← committed (Γ.row A.order.row) k.1.2 x p w
    pure ((p.1, w, r.1), r.2)
  score d _ A i l c := (scored (Γ.row A.order.row) (Γ.Δ.rest d A.set i) l.1.κ l.2.2.2 c).map fun n =>
    (n, ¬ l.1.Proves (Γ.row A.order.row) l.2.1 c l.2.2.1 n)
  coin A := (Γ.row A.order.row).coin
  toss _ := tossed Γ.ρ Γ.R
  passes A := Passes (ρ := Γ.row A.order.row) (A.set ∩ U.1)
  total A := total (Γ.row A.order.row) #(A.set \ U.1)
  tilted A e c := tilted (ρ := Γ.row A.order.row) Z #(A.set \ U.1) (Γ.heavy A.order.row (A.set ∩ U.1) e c #(A.set \ U.1))
  top A := top (Γ.row A.order.row) #(A.set \ U.1)
  safe A := Safe (ρ := Γ.row A.order.row) (A.set ∩ U.1)
  watched A := lead U A.set A.named
  twist A ω := ω (lead U A.set A.named)
/-- One deal, with its key. -/
def keyed (ρ : Row) : PMF (Deal ρ × Pair) := (deal ρ).map fun d => (d, d.secret)

/-! ## The simulator of sessions -/
/-- What the simulator keeps. The shares in its pools are uniform, and only those of `U` are read. -/
structure Sim (Γ : Setting) where
  table : (z : Ora Γ) → Option z.Ans := fun _ => none
  pools : B32 → Option (Pool Γ) := fun _ => none
  /-- The attempts of a pool are numbered in the core from `base` on, and `next` is the first free number. -/
  (base : B32 → Option ℕ := fun _ => none) (next : ℕ := 0)
  /-- For pool, block and hidden party: the commitment with the padded cells, and the view that the block was bound to. -/
  (made : B32 × ℕ × Party Γ.ρ → Option (Dig × Block Γ (Pad 11)) := fun _ => none)
  (view : B32 × ℕ × Party Γ.ρ → Option (View Γ) := fun _ => none)
  /-- The blocks whose attempts were steered. -/
  closed : Set (B32 × ℕ) := ∅
  /-- The scores that were sent, and the responses short of the masks shared with `U`. -/
  (sent : B32 × ℕ → Party Γ.ρ → Option Score := fun _ _ => none) (bare : Dig × ℕ → Party Γ.ρ → Option Response := fun _ _ => none)
variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)
/-- A program that calls the hash and the game on attempts. -/
abbrev OnCore := Prog (Bytes ⊕ (Γ.test U Z).Call) (Two (fun _ => Out) (Γ.test U Z).Reply)
variable {U Z} in
def core (a : ℕ) (x : (Γ.test U Z).Act) : OnCore U Z x.Reply :=
  call (R := Two (fun _ => Out) (Γ.test U Z).Reply) (.inr (.inr (a, x)))
namespace Sim
variable (s : Sim Γ)
/-- The number of attempt `n` of a pool in the core. -/
def place (id : B32) (n : ℕ) : ℕ := (s.base id).getD 0 + n
/-- A typed oracle, from the simulator's table. -/
def ora {Q : Type} {R : Q → Type} (z : Ora Γ) (s : Sim Γ) : Prog Q R (z.Ans × Sim Γ) :=
  (s.table z).elim ((fun v => (v, { s with table := update s.table z (some v) })) <$> sample z.law) fun v => pure (v, s)
/-- The check. The first read of a toss starts the attempt in the core, and names the entries of `U`. -/
def check (caller : Option (Party Γ.ρ)) (x : Ask Γ) : OnCore U Z (x.Ans × Sim Γ) :=
  (poolFor s.pools x).elim (pure (x.refuse, s)) fun p => (fun r => (r.1, { s with pools := update s.pools x.pool (some r.2) })) <$>
    p.serve (sample (Common.unif _)) (fun p n => do
      if h : #p.set = (Γ.row p.order.row).T' ∧ Γ.Δ.listed p.set p.order.row then core (s.place x.pool n) (.start ⟨p.set, p.order, h, j⟩)
      let ω ← core (s.place x.pool n) (.toss fun l => if l ∈ U.1 then (p.entries l).bind (· n) else none)
      ω.elim (sample (tossed Γ.ρ Γ.R)) pure) (fun _ => sample (Common.unif _)) caller x
/-- The seeds behind the commitments of all members but `i` in the view `v`, if the table holds them all. -/
def seeds (id : B32) (b : ℕ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (v : View Γ) : Option (Party Γ.ρ → B32) :=
  if h : ∃ sd : Party Γ.ρ → B32, ∀ l ∈ S.erase i, s.table (.padCommit id l b (sd l)) = some (v.cms l) then some h.choose else none
end Sim
/-- Opens the nonce of the hidden party `i` in attempt `n` of block `b`, and writes its pad. With a view and seeds, it steers. -/
def opening (i : Party Γ.ρ) (id : B32) (b : ℕ) (p : Pool Γ) (sd : B32) (padded : Block Γ (Pad 11))
    (last : Option (View Γ × (Party Γ.ρ → B32))) (s : Sim Γ) (n : Fin p.order.K) : OnCore U Z (Sim Γ) := do
  let some ω := p.twists (p.order.number b n) | pure s
  let (w, s) ← last.elim ((·, s) <$> core (s.place id (p.order.number b n)) (.draw i (ω i))) fun (v, seeds) => do
    let (pads, s) ← (forMembers (M := Code Γ) (p.set.erase i) 0 fun l => op (.ora (.cellPad id l b (seeds l) n))).serve
      (fun | .ora z, s => Sim.ora z s | .hash _, s => pure (0, s) | .join .., s | .prove .., s | .check .., s => pure (false, s)
           | .tag _, s => pure (none, s) | .commit .., s | .open .., s | .score .., s | .respond .., s => pure (0, s)) s
    (·, s) <$> core (s.place id (p.order.number b n)) (.last i (ω i) v.msg
      (v.sums n - ∑ l ∈ p.set.erase i, trim p.order.rules.ten (pads l) - trim p.order.rules.ten (padded n)))
  pure { s with table := update s.table (.cellPad id i b sd n) (some (padded n - cellsAt p.order.rules.ten (w.getD 0))) }
/-- How the simulator answers the operations of the hidden party `i`, from the open part `o` of the deal and the keys `K` for pairs. -/
def pretend (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : (x : Op Γ) → Sim Γ → OnCore U Z (x.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> call (R := Two (fun _ => Out) (Γ.test U Z).Reply) (.inl x)
  | .ora z, s => Sim.ora z s
  | .join id S B, s => do
    let (ok, s) ← s.check U Z j (some i) (.join id S B)
    if ok then
      let (_, s) ← s.check U Z j (some i) (.enter id fun _ => none)
      pure (true, if s.base id = none then { s with base := update s.base id (some s.next), next := s.next + B.size } else s)
    else pure (false, s)
  | .tag id, s => s.check U Z j (some i) (.tag id)
  | .commit id _ B b, s => do
    let s ← (List.finRange B.K).foldlM (fun s n => (·.2) <$> s.check U Z j (some i) (.twist id (B.number b n))) s
    let r ← Prod.map (·) (padWith 0) <$> sample (Common.unif (Dig × (Fin B.K → Pad 11)))
    pure (r, { s with made := update s.made (id, b, i) (some r) })
  | .open id b v, s => do
    let sd ← sample (Common.unif B32)
    let some p := s.pools id | pure (sd, s)
    let some (cm, padded) := s.made (id, b, i) | pure (sd, s)
    let s := { s with view := update s.view (id, b, i) (some v) }
    let last := (s.view (id, b, lead U p.set j)).bind fun v =>
      if (id, b) ∉ s.closed ∧ v.cms i = cm then (s.seeds id b p.set i v).map (v, ·) else none
    let s ← (List.finRange p.order.K).foldlM (opening U Z i id b p sd padded last) s
    pure (sd, { s with table := update s.table (.padCommit id i b sd) (some cm)
                       closed := if last.isSome then insert (id, b) s.closed else s.closed })
  | .score id S _ n c, s => do
    let (_, s) ← s.check U Z j (some i) (.share id n)
    let E := ((s.pools id).bind (·.shares n)).getD 0
    let x ← (← core (s.place id n) (.score i c)).elim (sample (Common.unif Score)) fun v =>
      pure (v - ∑ l ∈ S ∩ U.1, E l - ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0)
    pure (x, { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some x)) })
  | .prove id n ct c x, s => pure (true,
      { s with pools := update s.pools id ((s.pools id).map fun p => { p with proved := update p.proved (n, i, ct, c, x) (some 0) }) })
  | .check id x, s => s.check U Z j (some i) (.check id x)
  | .respond id S n ct c os, s => do
    let (r, s) ← (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask (K (min i l) (max i l)) ct n)) (S ∩ U.1) i).serve Sim.ora s
    let others := (S \ U.1).erase i
    let z ← if ∀ l ∈ others, s.bare (ct, n) l ≠ none then do
        let proof (l : Party Γ.ρ) : Score × ℤ :=
          ((s.pools id).map fun p => (os l - (p.shares n).elim 0 (· l), (p.proved (n, l, ct, c, os l)).getD 0)).getD 0
        let y ← core (s.place id n) (.release proof)
        pure (modq (y.getD 0).1 + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) c (o.share S l) - scale c (modq o.secret.1) -
          ∑ l ∈ others, (s.bare (ct, n) l).getD 0)
      else sample (Common.unif Response)
    pure (z + r, { s with bare := update s.bare (ct, n) (update (s.bare (ct, n)) i (some z)) })
/-- How the simulator answers the moves of an adversary that has corrupted `U`. It keeps the log and the public states. -/
def simulating (Qa Qs : ℕ) (k : Public) (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    (x : Move (scheme Γ)) → Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ →
      OnCore U Z (x.Reply × Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ)
  | .oracle (.inl x), g => (·, g) <$> call (R := Two (fun _ => Out) (Γ.test U Z).Reply) (.inl x)
  | .oracle (.inr z), g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> Sim.ora z g.2.2
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ U.1 then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> g.2.2.check U Z j c x else pure (none, g)
  | .step i run x, g => if i ∉ U.1 ∧ (model Γ Qa Qs).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then
      (fun r => (some (r.1.1, []), g.1.add (.step i run x r.1.1 []), update g.2.1 i r.1.2, r.2)) <$>
        (control k i run x (g.2.1 i)).serve (pretend U Z j o K i) g.2.2
    else pure (none, g)
/-- The adversary of the game on attempts. It follows the views of `j` where `j` is a hidden member. -/
def simulate (Qa Qs : ℕ) (A : Adversary (scheme Γ) (Forgery (types Γ))) : (Γ.test U Z).Player (Bytes × Sig) := fun o => do
  let k ← call (R := Two (fun _ => Out) (Γ.test U Z).Reply) (.inr (.inl ())); let K ← sample (Common.unif _)
  let pub := (k, o.estimate ∅)
  let (f, _) ← (A (pub, fun i => if i ∈ U.1 then some (dealt k o K i) else none)).serve (simulating U Z j Qa Qs k o K)
    (⟨pub, U.1.toList.map .corrupt⟩, fun _ => {}, {})
  pure (f.msg, f.sig)

end Glaze.Game
