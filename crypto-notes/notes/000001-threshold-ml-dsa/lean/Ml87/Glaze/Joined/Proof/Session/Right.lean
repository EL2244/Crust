import Ml87.Glaze.Common.KeyOnly.Proof.Fixed
import Ml87.Glaze.Joined.Proof.Session.Left
import Ml87.Glaze.JointTest.Proof.Store
-- A copy of `Glaze.Joined.Proof.Session.Right` at the constants of ML-DSA-87.
/-! # Sessions: the simulator over hidden cells -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)

abbrev Latent (Γ : Setting) := Entry × Twist Γ.R × ℤ × Measure (Vec 257)
/-- The state of the game on blocks, with the steered messages. -/
abbrev Core := (Γ.test U Z).Desk (Γ.test U Z).Slot × List Bytes
/-- What the middle layer asks: a call of the core, which reads the cells of attempt `n` of a pool, and work on hidden cells. -/
inductive Low
  | hash (x : Bytes) | core (id : Sid) (n : ℕ) (x : (Γ.test U Z).Call)
  | list (id : Sid) (n : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ)
  | grow (id : Sid) (n : ℕ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (i : Party Γ.ρ) (w : Twist Γ.R)
  | arm (x : Place Γ) | seed (x : Place Γ) | deal (id : Sid) (n : ℕ) (J : Finset (Party Γ.ρ)) (due : Score) (B : Order Γ)
  | hide (id : Sid) (n : ℕ) (B : Order Γ) (i : Party Γ.ρ)
variable {U Z} in
abbrev Low.Ans : Low U Z → Type
  | hash _ => Out | core _ _ x => x.Reply | list .. | grow .. | arm _ => Unit | seed _ => B32 | deal .. => Party Γ.ρ → Score | hide .. => Score
abbrev OnLow := Prog (Low U Z) Low.Ans
variable {U Z} in
def low (x : Low U Z) : OnLow U Z x.Ans := call x

/-! ## The middle layer: `pretend` with hooks -/
def midCheck (s : Sim Γ) (caller : Option (Party Γ.ρ)) (x : Ask Γ) : OnLow U Z (x.Ans × Sim Γ) :=
  (poolFor s.pools x).elim (pure (x.refuse, s)) fun p => (fun r => (r.1, { s with pools := update s.pools x.pool (some r.2) })) <$>
    p.serve sample (fun p b => do
      let ω ← if h : #p.set = p.order.line.T' ∧ Γ.Δ.listed p.set p.order.row then
        low (.core x.pool 0 (.start (place x.pool b) ⟨p.set, p.order, h, j⟩ (p.cheating U b))) else pure none
      ω.elim (sample (spun _ Γ.R p.order.K)) pure) (fun p τ n => low (.deal x.pool n p.joined (τ.due n) p.order)) caller x
def midOpening (i : Party Γ.ρ) (id : Sid) (b : ℕ) (p : Pool Γ) (ω : Party Γ.ρ → Spin Γ.R) (sd : B32) (padded : Block Γ (Pad 11)) (last : Option (Closing Γ))
    (s : Sim Γ) (n : Fin p.order.K) : OnLow U Z (Sim Γ) := do
  let (w, s) ← (last.bind fun x => (x.2.1 n).map (x.1, ·, x.2.2)).elim
    ((·, s) <$> low (.core id (p.order.number b n) (.act (place id b) n (.draw i ((ω i).at n))))) fun (msg, sum, seeds) => do
    let (pads, s) ← (forMembers (M := Prog (Ora Γ) Ora.Ans) (p.set.erase i) 0 fun l => call (Ora.cellPad id l b (seeds l) n)).serve Sim.ora s
    (·, s) <$> low (.core id (p.order.number b n) (.act (place id b) n (.last i ((ω i).at n) msg (sum - ∑ l ∈ p.set.erase i, pads l - padded n))))
  pure { s with table := update s.table (.cellPad id i b sd n) (some (padded n - cells (w.getD 0))) }
/-- The proof that a release shows to the core. -/
def proofOf (p : Pool Γ) (n : ℕ) (ct : Dig) (x : Dig × Chal) (os : Party Γ.ρ → Score) (ls : Party Γ.ρ → Four) (l : Party Γ.ρ) : Score × ℤ :=
  (os l - p.part n l, (p.proved ⟨n, l, ct, x, os l, ls l⟩).getD 0)
/-- The part of the coin of attempt `n` that no hidden party holds. -/
def knownPart (p : Pool Γ) (n : ℕ) : Score := p.tossed.elim 0 (·.due n) + ∑ l ∈ p.joined ∩ U.1, p.part n l
def midOp (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) : (x : Op Γ) → Sim Γ → OnLow U Z (x.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> low (.hash x)
  | .ora z, s => Sim.ora z s
  | .join id S B, s => do
    let (ok, s) ← midCheck U Z j s (some i) (.join id S B)
    if ok then
      (List.range B.size).forM fun n => low (.list id n S B i)
      (fun r => (true, r.2)) <$> midCheck U Z j s (some i) (.enter id fun _ => none)
    else pure (false, s)
  | .tag id, s => (fun r => (r.1.map (·.1), r.2)) <$> midCheck U Z j s (some i) (.tag id)
  | .commit id S B b, s => do
    if s.made (id, b, i) = none then low (.arm (id, b, i))
    let cm ← sample (Common.unif Dig)
    let (ω, s) ← midCheck U Z j s (some i) (.spin id b)
    let padded ← each B.K fun n => do
      ω.elim (pure ()) fun ω => low (.grow id (B.number b n) S B i ((ω i).at n))
      sample (Common.unif (Pad 11))
    pure ((cm, padWith 0 padded), { s with made := update s.made (id, b, i) (some (cm, padWith 0 padded)) })
  | .open id b msg e, s => do
    let sd ← low (.seed (id, b, i))
    let some p := s.pools id | pure (sd, s)
    let some ω := p.spins b | pure (sd, s)
    let some (cm, padded) := s.made (id, b, i) | pure (sd, s)
    let s := { s with view := update s.view (id, b, i) (some (msg, e)) }
    let last := closing U j s.table s.view s.closed id b p.set p.order i cm
    let s ← (List.finRange p.order.K).foldlM (midOpening U Z i id b p ω sd padded last) s
    pure (sd, { s with table := update s.table (.padCommit id i b sd) (some cm), closed := if last.isSome then insert (id, b) s.closed else s.closed })
  | .score id S B n c, s => do
    let (_, s) ← midCheck U Z j s (some i) (.share id n)
    let x ← (← low (.core id n (.act (place id (n / B.K)) (n % B.K) (.score i c)))).elim (low (.hide id n B i)) fun v =>
      pure (v - (s.pools id).elim 0 (knownPart U · n) - ∑ l ∈ S \ U.1, (s.sent (id, n) l).getD 0)
    pure (x, { s with sent := update s.sent (id, n) (update (s.sent (id, n)) i (some x)) })
  | .prove id n ct x o, s => do
    let (u, s) ← midCheck U Z j s (some i) (.link id (n / 4))
    pure (u.elim (none, s) fun u => (some (u.2 i), { s with pools := update s.pools id ((s.pools id).map fun p => { p with proved := update p.proved ⟨n, i, ct, x, o, u.2 i⟩ (some 0) }) }))
  | .link id g, s => (fun r => (r.1.map (·.1), r.2)) <$> midCheck U Z j s (some i) (.link id g)
  | .check id x, s => midCheck U Z j s (some i) (.check id x)
  | .respond id S n ct label x os ls, s => do
    let (r, s) ← (masks (M := Prog (Ora Γ) Ora.Ans) (fun l => call (Ora.mask (K (min i l) (max i l)) label)) (S ∩ U.1) i).serve Sim.ora s
    let others := (S \ U.1).erase i
    let z ← (s.pools id).elim (pure 0) fun p =>
      if ∀ l ∈ others, s.bare label l ≠ none then
        (fun y => modp (y.getD 0).1 + ∑ l ∈ S \ U.1, timesShare (Γ := Γ) x.2 (o.share S l) - scale x.2 (modp o.secret.1) - ∑ l ∈ others, (s.bare label l).getD 0) <$>
          low (.core id n (.act (place id (n / p.order.K)) (n % p.order.K) (.release (proofOf p n ct x os ls))))
      else sample (Common.unif Response)
    pure (z + r, { s with bare := update s.bare label (update (s.bare label) i (some z)) })
/-- Three sticky marks: a new answer collided, a seed was in the table when it opened, and a false total fits a link. -/
structure Marks where (clash : Prop := False) (late : Prop := False) (off : Prop := False)
def Marks.Set (m : Marks) : Prop := m.clash ∨ m.late ∨ m.off
/-- The commitments of the hidden parties. -/
abbrev commits (s : Sim Γ) : Place Γ → Option Dig := fun x => (s.made x).map (·.1)
/-- The marks after a call with the states `s` before and `s'` after it. -/
def Marks.note (m : Marks) (s s' : Sim Γ) : (y : Inner Γ) → y.Ans → Marks
  | .ora z, v | .act _ (.ora z), v => { m with clash := m.clash ∨ s.table z = none ∧ Clash s.table (commits s) z v }
  | .ask _ (.toss id ..), _ => { m with off := m.off ∨ ∃ p ∈ s'.pools id, Off p }
  | .act _ (.commit ..), r => { m with clash := m.clash ∨ Known s.table (commits s) r.1 }
  | .act i (.open id b ..), sd => { m with late := m.late ∨ Touched s.table id i b sd }
  | _, _ => m
/-- The simulator's answers to the control layer. -/
def midBare (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : (y : Inner Γ) → Sim Γ → OnLow U Z (y.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> low (.hash x)
  | .ora z, s => Sim.ora z s
  | .ask c x, s => midCheck U Z j s c x
  | .act i x, s => midOp U Z j o K i x s
def mid (o : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (y : Inner Γ) (s : Sim Γ × Marks) : OnLow U Z (y.Ans × Sim Γ × Marks) :=
  (fun r => (r.1, r.2, s.2.note s.1 r.2 y r.1)) <$> midBare U Z j o K y s.1

/-! ## The low layer, with the hash as a function -/
variable (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
/-- The key of the deal. -/
abbrev keyOf : Key := (a, d.secret)
/-- The challenge of a commitment hash, and steering, under the function `g`. -/
def ballOf (ct : Dig) : Chal := sampleInBall (g (List.ofFn ct))
def pickAt (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Option Dig :=
  let y j := seedOf (g (mu ++ w1Encode (R.high k x j)))
  (R.pick k x fun j => ballOf g (y j)).map y
/-- One call on an attempt, where `nonce` and `coin` give the draws. -/
def actBy {M : Type → Type 1} [Monad M] (draw : {β : Type} → PMF β → M β)
    (nonce : Team Γ → Party Γ.ρ → Twist Γ.R → M (Latent Γ × Pair)) (coin : Team Γ → M (ℤ × Bool)) (room : Prop) (A : Team Γ) :
    (x : (Γ.test U Z).Act) → (Γ.test U Z).Slot → M (Option x.Ans × (Γ.test U Z).Slot)
  | .draw i tw, z => do let y ← nonce A i tw; pure (some (image a.2 y.2), z.opened a.2 i tw y)
  | .last i tw msg shift, z => if room then do
      let y ← nonce A i tw; let k := (keyOf d a).pub
      pure (some (image a.2 y.2), { z.opened a.2 i tw y with
        closed := some ((pickAt g A.order.rules k (muOf g k.pk msg) (cells (image a.2 y.2) + shift)).map (ballOf g), (Γ.test U Z).Others A i (z.images · ≠ none)) })
    else pure (none, z)
  | .score i c, z => match z.drawn i with
    | none => pure (none, z)
    | some y => do
      let n ← draw ((Γ.test U Z).score d (keyOf d a) A i y.2.1 c)
      let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some n) }
      if (Γ.test U Z).Others A i (z.scored · ≠ none) then do
        let E ← coin A; let v := E.1 + ∑ l ∈ A.set \ U.1, (z'.scores l).elim 0 (·.1)
        pure (some v, { z' with shown := some v, plain := E.2 })
      else pure (none, z')
  | .release _, z => pure (some (∑ l ∈ A.set \ U.1, (z.drawn l).elim 0 (·.2.2) + shifted ((z.closed.bind (·.1)).getD 0) d.secret), z)
/-- The steered messages after a call. -/
def logged : (x : (Γ.test U Z).Call) → x.Reply → List Bytes → List Bytes
  | .act _ _ (.last _ _ msg _), some _, l => msg :: l
  | _, _, l => l
def coreBy {Q : Type} {R : Q → Type} (nonce : Team Γ → Party Γ.ρ → Twist Γ.R → Prog Q R (Latent Γ × Pair))
    (coin : Team Γ → Prog Q R (ℤ × Bool)) (x : (Γ.test U Z).Call) (c : Core U Z) : Prog Q R (x.Reply × Core U Z) :=
  (fun r => (r.1, r.2, logged U Z x r.1 c.2)) <$> (Γ.test U Z).route (F := id) N (keyOf d a).pub (·.toShot) id
    (fun A _ => (·, fun _ => {}) <$> sample ((Γ.test U Z).toss A)) (actBy U Z g d a sample nonce coin (c.2.length < N.a)) x c.1
/-- Each draw is made when it is needed. -/
def plain : (x : Low U Z) → Core U Z → Prog Empty (fun e => e.elim) (x.Ans × Core U Z)
  | .hash x, c => pure (g x, c)
  | .core _ _ x, c => coreBy U Z g N d a (fun A i w => sample ((Γ.test U Z).draw d (keyOf d a) A i w)) (fun A => sample A.order.line.coin) x c
  | .list .., c | .grow .., c | .arm _, c => pure ((), c)
  | .seed _, c => (·, c) <$> sample (Common.unif B32)
  | .deal .., c => (·, c) <$> sample (Common.unif _)
  | .hide .., c => (·, c) <$> sample (Common.unif Score)

end Glaze.Game.Joined.Sess
