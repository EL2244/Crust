import Stateless.Steps.Proof.Realizes.Ideal
/-! # The steps of the proof of `Realizes`

Fix the key, the pieces, the values that the forger names and the tag keys (`Fix`). The real game and the simulator's game are runs
of one code over operations (`realRun`, `simRun`). Each passes from the answers `std` to `ahead` (`Ahead`) and on to `ideal`
(`Idealizes`), and under `ideal` the two run in step (`Lockstep`) until a run is marked bad. The chance of the shared events
(`St.Lost`) is bounded by `BadBound`, `HitBound` and `PassedBound`, on the counts `Counted` and `FewTests`. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Index Item Session Poly Tag TagKey KeyPiece Claims Finals Pieces Values Named Book label maskAt
  itemPart itemTags applyChi send6 send7 send8 send9 Takes6 Takes7 Takes8 Sound9 trueValues respond)

/-- What both games fix before the forger's second stage. `κ` holds the tag keys of the real game, `κ'` those of the game of
sessions, and `G` the simulator's uniform tags. -/
structure Fix (P : Setup) where
  (H : Bytes → Out) (A : Mat) (pk : PK) (s : Pair) (J : Party) (held : Held P) (n : Named) (key : Party → KeyPiece) (F : Pieces)
  (κ κ' : Party → Party → TagKey) (G : TagAt → Poly → Tag)
variable {P : Setup}
namespace Fix
variable (X : Fix P)
/-- The value `(ξ_W, ξ'_W)` of an item. -/
def xi (l : Dig) (W : Party) (i : Item) : Sessions.Polys := itemPart X.A ((X.F l i.1).1 W) ((X.F l i.1).2 i.2 W)
/-- The pieces and keys are the named ones but for those of `J`, the key pieces add up to the key, and the real masks of the
tags of `J` give the simulator's tags. -/
structure Ok : Prop where
  nonce : ∀ l ν j, j ≠ X.J → (X.F l ν).1 j = (X.n.pieces l ν).1 j
  attempt : ∀ l ν a j, j ≠ X.J → (X.F l ν).2 a j = (X.n.pieces l ν).2 a j
  sum : ∑ j, X.key j = (modq X.s.1, modq X.s.2)
  named : ∀ p, p ≠ X.J → X.κ p = X.n.tagKey p ∧ X.κ' p = X.n.tagKey p
  lasting : ∀ W, (X.κ X.J W).1 = (X.κ' X.J W).1 ∧ (X.κ X.J W).2.1 = (X.κ' X.J W).2.1
  masks : ∀ W l i p, (X.κ X.J W).2.2 l i p = X.G (l, W, i) p - applyChi (X.κ X.J W) p (X.xi l W i p)
/-- The public `t`. -/
def t : Vec 6 Fq := image X.A X.s
/-- The true rounding of each nonce. -/
def g (l : Dig) : Index → Vec 5 (ZMod 8) := fun ν => gOf (X.F l ν).1
/-- The true values of the game of sessions. -/
def values (mu : Bytes) : Values := trueValues X.H X.A X.s X.key X.F X.κ' mu

/-! ## The real parties -/
/-- The real hook, as a function. -/
def real : (x : Ext P Unit) → Ext.Reply P x
  | .tags l p W i => itemTags (X.κ p W) l i (X.xi l W i)
  | .unmask _ _ η t => some (η, t, ())
  | .step6 x _ o => some (send6 (ownValues X.H X.A X.pk X.key X.F X.κ x o) x.sess.S)
  | .step7 x _ o m6 => let v := ownValues X.H X.A X.pk X.key X.F X.κ x o
    if Takes6 v x.sess.S m6 then some (send7 X.H X.pk X.t v x.sess.S m6) else none
  | .step8 x _ o m7 => let v := ownValues X.H X.A X.pk X.key X.F X.κ x o
    if Takes7 X.H X.pk X.t v x.sess.S m7 then some (send8 v x.sess.S m7) else none
  | .step9 x _ o m6 m8 => let v := ownValues X.H X.A X.pk X.key X.F X.κ x o
    if Takes8 X.H X.pk X.t v x.sess.S m6 m8 ∧ Sound9 X.H X.A X.pk X.t v x.sess.S m6 m8 then
      some (send9 X.H X.A X.pk X.t v x.sess.S m6 m8) else none

/-! ## The simulator over the game of sessions -/
/-- An ask to the game of sessions. -/
def ask (x : Sessions.Ask) : StateM Book x.Reply :=
  respond X.H X.A X.pk X.t X.J X.values (fun mu W i => itemTags (X.κ' X.J W) (label mu) i (X.xi (label mu) W i)) x
/-- The simulator's tags for `J`. -/
def gave (l : Dig) (W : Party) (i : Item) : Poly → Tag := fun p => if p.isLeft then X.G (l, W, (i.1, 0)) p else X.G (l, W, i) p
/-- Refuses unless `p` holds. -/
def want (p : Prop) : OptionT (StateM Book) Unit := if p then pure () else failure
/-- What the game of sessions shows at step 5. -/
def pass (x : Ctx) : OptionT (StateM Book) Shown := match x.sess.kind with
  | .nonces => do
    let g ← OptionT.mk (X.ask (.nonces x.sess.S))
    pure (fun i k => if hk : (k : ℕ) < 5 * 256 then (g i.1).elim 0 fun v => (v ⟨k, hk⟩).val else 0, 0)
  | .attempts => do
    let w ← OptionT.mk (X.ask (.attempts x.sess.S))
    pure (fun i k => (w i).elim 0 fun v => (v.1 k).val, fun i => (w i).elim 0 Prod.snd)
/-- The difference between the tags of `J` in the game of sessions and those that the simulator gave it. -/
def shift (x : Ctx) (m : Shown) : Item → Poly → Tag :=
  fun i => m.2 i - X.gave x.l (x.sess.party x.me) (x.sess.item (Fin.ofNat 64 (x.sess.list.idxOf i)))
/-- The simulator's hook, as a function on the book of the game of sessions. -/
def sim : (x : Ext P Shown) → StateM Book (Ext.Reply P x)
  | .tags l p W i => pure (if p = X.J then X.gave l W i else 0)
  | .unmask x V η t => OptionT.run do
    let m ← X.pass x
    if x.sess.party (across x.me) = X.J then
      let η' := η + shiftTo X.A X.J X.n x m.1
      pure (η', P.mac (X.held (.etaKey (x.sess.party x.me) V)) η', m)
    else pure (η, t, m)
  | .step6 x _ _ => OptionT.run (moveClaims (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step6 x.sess.S)))
  | .step7 x m _ m6 => OptionT.run do
    let m6 ← if x.sess.S.E₂ = X.J then pure (moveClaims (X.shift x m) m6) else do
      want (m6 = (← OptionT.mk (X.ask (.step6 x.sess.S)))); pure m6
    moveClaims (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step7 x.sess.S m6))
  | .step8 x m _ m7 => OptionT.run do
    let m7 ← if x.sess.S.E₁ = X.J then pure (moveClaims (X.shift x m) m7) else do
      want (m7 = (← OptionT.mk (X.ask (.step7 x.sess.S fun _ => none)))); pure m7
    moveFinals (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step8 x.sess.S m7))
  | .step9 x m _ m6 m8 => OptionT.run
    (if x.sess.S.E₂ = X.J then
      OptionT.mk (X.ask (.step9 x.sess.S (moveClaims (X.shift x m) m6) (moveFinals (X.shift x m) m8)))
    else do
      want (m8 = (← OptionT.mk (X.ask (.step8 x.sess.S fun _ => none))))
      OptionT.mk (X.ask (.step9 x.sess.S m6 m8)))
/-- The two hooks as hosts. -/
def realHost (x : Ext P Unit) (_ : Unit) : PMF (Ext.Reply P x × Unit) := .pure (X.real x, ())
def simHost (x : Ext P Shown) (b : Book) : PMF (Ext.Reply P x × Book) := .pure (X.sim x b)
/-- The code of the two games. -/
def realCode {α : Type} (p : Prog (Asks P) (Asks.Reply P) α) : Code P Unit (α × Notes) :=
  play X.F (fun _ o => o) X.A X.H X.pk X.J p
def simCode {α : Type} (p : Prog (Asks P) (Asks.Reply P) α) : Code P Shown (α × Notes) :=
  play (blank X.J X.n) (fun m _ => m.1) X.A X.H X.pk X.J p
/-- The runs of the two games, under the answers `k` from the state `σ₀`. -/
def realRun {α σ : Type} (k : (x : Core P) → σ → PMF (Core.Reply P x × σ)) (σ₀ : σ) (p : Prog (Asks P) (Asks.Reply P) α) :
    PMF ((α × Notes) × (σ × Unit)) := lawWith (world k X.realHost) (X.realCode p) (σ₀, ())
def simRun {α σ : Type} (k : (x : Core P) → σ → PMF (Core.Reply P x × σ)) (σ₀ : σ) (p : Prog (Asks P) (Asks.Reply P) α) :
    PMF ((α × Notes) × (σ × Book)) := lawWith (world k X.simHost) (X.simCode p) (σ₀, ⟨∅, ∅, ∅⟩)
/-- Each message that the game of sessions approved is approved in the real game, each session that passed there was started,
an honest party took part on each approved message, and each started session follows the rules on lists and has an honest
evaluator whose facts hold in the book. -/
def End (z : Notes) (b : Book) : Prop :=
  (∀ m ∈ b.approved, z.Approved (label (muOf X.H X.pk m))) ∧ b.passed ⊆ z.started ∧ (∀ m ∈ b.approved, m ∈ z.asked) ∧
    ∀ S ∈ z.started, (Sess.mk .attempts false S).Valid ∧
      ∃ e, (e = S.E₁ ∨ e = S.E₂) ∧ e ≠ X.J ∧ Sessions.FactsHold X.J b.cookies (S.label X.H X.pk) S e
end Fix

/-! ## What a view says -/
/-- The six slots of a round. -/
abbrev Slots := Place → Place → Option B64
/-- The table holds the views 0 to `n` of the session `s` on the label `l`, with the slots of its rounds. -/
def Hist (T : Table P) (s : Sess) (l : Dig) (views : ℕ → B64) (slots : ℕ → Slots) (n : ℕ) : Prop :=
  T (.pub (.first l s.header)) = some (views 0) ∧ ∀ m < n, T (.pub (.next (views m) (slots m))) = some (views (m + 1))
/-- The slot from place `x` to place `y` of round `m` is the hash of a ciphertext that opens to `b` under the pad that `J` names. -/
def Wired (held : Held P) (T : Table P) (s : Sess) (views : ℕ → B64) (slots : ℕ → Slots) (m : ℕ) (x y : Place) (b : Body P) : Prop :=
  ∃ c t h, slots m x y = some h ∧ T (.pub (.slot (.sealed c, t))) = some h ∧
    b = shape s m x y (c - held (.pad (s.party x) (s.party y) (views m)))
/-- The values of rounds up to `n`, and 0 after. -/
def upTo (n : ℕ) (f : ℕ → Planes) : ℕ → Planes := fun m => if m ≤ n then f m else 0
/-- The statement of a proof of `J` from the view `VP`, read from the table and the values that `J` holds. -/
def Fix.stated (X : Fix P) (T : Table P) (VP : B64) (x : Inst P) : Prop :=
  ∃ (s : Sess) (l : Dig) (views : ℕ → B64) (slots : ℕ → Slots) (msg : ℕ → Place → Place → Body P),
    let E := s.C.E
    let h₁ := half₁ X.F X.A s l (upTo (E + 1) fun m => X.held (.adder s.S.E₂ (views m)))
    let h₂ := half₂ X.F X.A s l (upTo (E + 1) fun m => X.held (.adder s.S.E₁ (views m))) (∑ m ∈ range (E + 1), (msg m 0 2).1)
    let wired (m : ℕ) (x y : Place) := Wired X.held T s views slots m x y (msg m x y)
    s.Valid ∧ s.blank = s ∧ Hist T s l views slots (E + 1) ∧
    ((s.S.D = X.J ∧ T (.pub (.prover 0 (views (E + 1)) none)) = some VP ∧ (∀ m ≤ E, wired m 0 2) ∧
        x = ⟨dealerSide s true h₁, dealerSide s false h₂, X.held (.proofOne (.seed s.S.E₂) VP),
          X.held (.proofTwo (.seed s.S.E₁) VP)⟩) ∨
      ∃ y sh, y ≠ 0 ∧ s.party y = X.J ∧
        T (.pub (.prover y (views (E + 1)) (some (X.held (.salt (pairKey s) (views 0)), sh)))) = some VP ∧
        (∀ m ∈ Icc 1 E, wired m 1 2 ∧ wired m 2 1) ∧ (y = 2 → ∀ m ≤ E, wired m 0 2) ∧
        x = ⟨openerSide₁ s (if y = 1 then h₁ else h₂),
          openerSide₂ s y (publicPart X.A s l X.F (X.g l)) (∑ m ∈ Icc 1 E, ((msg m 1 2).1 + (msg m 2 1).1))
            (∑ m ∈ Icc 1 E, (msg m y (across y)).1 + sh),
          X.held (.proofOne (.seed (s.party (across y))) VP), X.held (.proofTwo (pairKey s) VP)⟩)

/-! ## The steps -/
/-- **Coins drawn along with their hashes** change nothing. -/
def Ahead : Prop := ∀ (P : Setup) (J : Party) (held : Held P) {Memo τ α : Type}
    (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (t : τ) (φ : α × τ → ℝ≥0∞),
  mean (lawWith (world (std J held) e) p (fun _ => none, t)) (fun r => φ (r.1, r.2.2)) =
    mean (lawWith (world (ahead J held) e) p (fun _ => none, t)) fun r => φ (r.1, r.2.2)
/-- **The ideal answers** are those of `ahead` until the run is dead. -/
def Idealizes : Prop := ∀ (P : Setup) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop) {Memo τ α : Type}
    (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (t : τ),
  Coupled (fun r r' => r'.2.1.Dead ∨ (r.1 = r'.1 ∧ r.2.2 = r'.2.2)) 1 0
    (lawWith (world (ahead J held) e) p (fun _ => none, t)) (lawWith (world (ideal J held Cl) e) p (St.init, t))
/-- **The statements of the proofs of `J`** can be read from the table. -/
def Reads : Prop := ∀ (P : Setup) (X : Fix P), Decodes X.stated
/-- **In step.** Under the ideal answers the two games show the forger the same, with no clash, until a run is marked bad. -/
def Lockstep : Prop := ∀ (P : Setup) (X : Fix P), X.Ok → ∀ {α : Type} (p : Prog (Asks P) (Asks.Reply P) α),
  Coupled (fun r r' => r'.2.1.2.bad ∨ (r.1 = r'.1 ∧ X.End r.1.2 r'.2.2 ∧ ¬ r.2.1.1.2.clash ∧ ¬ r'.2.1.1.2.clash ∧
      r.2.1.1.1 = r'.2.1.1.1 ∧ r.2.1.2.T = r'.2.1.2.T ∧ r.2.1.2.C = r'.2.1.2.C ∧ ¬ r.2.1.2.bad)) 1 0
    (X.realRun (ideal X.J X.held X.stated) St.init p) (X.simRun (ideal X.J X.held X.stated) St.init p)
/-- The calls of the oracles that an operation makes at most. -/
def Op.cost {Memo : Type} : Op P Memo → ℕ
  | .inl (.ro ..) | .inl (.first ..) => 1
  | .inl (.proveD ..) | .inl (.secondD ..) => 12
  | .inl (.proveE ..) | .inl (.secondE ..) => 13
  | _ => 0
/-- **The count of calls**: one for a call of the forger, and at most 128 for a request. -/
def Counted : Prop := ∀ (P : Setup) {Memo α : Type} (F : Pieces) (settle : Memo → Rounded → Rounded) (A : Mat) (H : Bytes → Out)
    (pk : PK) (J : Party) (p : Prog (Asks P) (Asks.Reply P) α) (c n : ℕ), p.Calls Sum.isLeft c → p.Calls Sum.isRight n →
  (play F settle A H pk J p).Spent Op.cost (c + 128 * n)
/-- **A request ends at its first refused test**, so it adds at most one test of each kind. -/
def FewTests : Prop := ∀ (P : Setup) {Memo τ α : Type} (F : Pieces) (settle : Memo → Rounded → Rounded) (A : Mat) (H : Bytes → Out)
    (pk : PK) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop) (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ))
    (t : τ) (p : Prog (Asks P) (Asks.Reply P) α) (n : ℕ), p.Calls Sum.isRight n →
  ∀ r ∈ (lawWith (world (ideal J held Cl) e) (play F settle A H pk J p) (St.init, t)).support,
    r.2.1.1.1.tests.length ≤ n ∧ r.2.1.1.1.etaTests.length ≤ n
/-- **Old values and false proofs.** -/
def BadBound : Prop := ∀ (P : Setup) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop), Decodes Cl →
  ∀ {Memo τ α : Type} (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (t : τ) (Q : ℕ), p.Spent Op.cost Q →
  mean (lawWith (world (ideal J held Cl) e) p (St.init, t)) (fun r => ind r.2.1.2.bad) ≤
    Q * (1 / Fintype.card P.F.E + 64 / (Fintype.card P.F.E - 2 ^ 16 : ℕ)) + 8 * Q ^ 2 / 2 ^ 512
/-- **Hidden salts.** -/
def HitBound : Prop := ∀ (P : Setup) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop)
    {Memo τ α : Type} (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (t : τ) (Q : ℕ), p.Spent Op.cost Q →
  mean (lawWith (world (ideal J held Cl) e) p (St.init, t))
    (fun r => ind (¬ r.2.1.2.bad ∧ Hit r.2.1.1.1 r.2.1.2.T r.2.1.2.C)) ≤ Q / 2 ^ 256
/-- **False MACs.** -/
def PassedBound : Prop := ∀ (P : Setup) (J : Party) (held : Held P) (Cl : Table P → B64 → Inst P → Prop)
    {Memo τ α : Type} (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) (t : τ) (n : ℕ),
  mean (lawWith (world (ideal J held Cl) e) p (St.init, t))
    (fun r => ind (r.2.1.1.1.tests.length ≤ n ∧ r.2.1.1.1.etaTests.length ≤ n ∧ Passed r.2.1.1.1 r.2.1.2.T r.2.1.2.C)) ≤
    n / 2 ^ 256 + n * P.blocks / Fintype.card P.F.E
/-- **On fixed values**, the real run is below the simulator's up to `loss`. -/
def OnFixed : Prop := ∀ (P : Setup) (X : Fix P), X.Ok → ∀ {α : Type} (p : Prog (Asks P) (Asks.Reply P) α) (c n : ℕ),
  p.Calls Sum.isLeft c → p.Calls Sum.isRight n →
  Coupled (fun r r' => r.1.1 = r'.1.1 ∧ X.End r.1.2 r'.2.2) 1 (ENNReal.ofReal (loss P c n))
    (X.realRun (std X.J X.held) (fun _ => none) p) (X.simRun (std X.J X.held) (fun _ => none) p)
end Stateless.Steps.Ops
