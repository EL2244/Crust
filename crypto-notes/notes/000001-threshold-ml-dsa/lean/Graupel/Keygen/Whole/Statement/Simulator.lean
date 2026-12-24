import Graupel.Keygen.Whole.Statement.Game
import Graupel.Keygen.Whole.Statement.Sampler
import Common.Layer
/-! # Graupel's key generation: the reduction to the ideal key generation

The reduction draws the coins, the streams on them and the vectors of Sampler, and makes its choice before it starts the
adversary. From the halves c₀ that the ideal game returns, it forms stand-ins for the secrets and for the draws of the least
honest party, which give the same messages as the true values while the returned coins are true. It then runs the parties'
own code on these. At the first store it names its change, and from there on it passes the moves of signing to the game. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Checks (P')
open Tamper (Change Near away)

/-- The values that the engine holds before the bare masks, and the draws of the least honest party. -/
structure Lead where (value : Place → ℤ) (bit : Fin 2 → Moulin.Fp) (draw : Draw)
/-- Stand-ins that give the vectors x, the rows y and the vector t. All secrets are 0 but s₂, and both bits are 1. -/
def standIn (P : Public) (x : Seen) (y : Halves) (t : Vec 6 Fq) : Lead :=
  let value : Place → ℤ := fun | .s2 i => (t i).val | _ => 0
  let f : Draw := ⟨value - x.opened, 0, 0, 0, 0, 0, 0⟩
  let Γ := f.gamma + nearGamma (autoOf x.opened)
  let e : Errors := Group.read (y - phi value P.table Γ 0)
  let m (i : Fin 28672) : ℤ := if h : i.val / 512 < 55 then x.shown ⟨_, h⟩ (.ofNat _ i) -
    Projection.image P.bits ((group (i / 512)).elim (tie Γ 0) fun g => flat (e g)) 0 (.ofNat _ i) else 0
  ⟨value, 1, { f with
    e, m
    second := fun r => x.second r - ∑ i : Fin 28672, entry P.bits r i * m i
    third := fun r => x.third r - (∑ k : Fin 128, entry P.bits r k * Γ k - 116906 * entry P.bits r 0)
    n := fun d => x.sums d - (∑ p, P.digits d (.secret p) * value p + ∑ k, P.digits d (.bare (.gamma k)) * Γ k +
      ∑ i, P.digits d (.bare (.mask i)) * m i) }⟩
/-- All other draws: those of the other parties, uniform streams, stored keys and bare masks, and the 17 keys. -/
structure Others where
  (draws : Party → Draw) (streams : Party → Party → Point) (keys : Party × Party → Key) (bare : Bare → Moulin.Fp)
  (key : Moulin.F) (small : Fin 4 → Fin 4 → Moulin.F)
def Others.law : PMF Others := do pure ⟨← indep fun _ => Draw.law, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
/-- The sum of all shares and the first state. The bare masks and the streams of the least honest party are uniform values
plus what it takes from them. -/
def Lead.whole (L : Lead) (coin : Fin 4 → Coin) (R : Others) : Held :=
  let z : Cell → Moulin.Fp := fun | .secret p => L.value p | .bit b => L.bit b | .bare x => R.bare x + L.draw.own (.bare x)
  (z, (R.key, fun c => z c • R.key), coin, fun k r => (R.small k r, fun a => coin k r a • R.small k r))
def Lead.start (L : Lead) (R : Others) : Run :=
  ⟨update R.draws (lead N C) L.draw, update R.streams (lead N C) fun j => R.streams (lead N C) j + away C j • L.draw.dealt,
    R.keys, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩
/-- The move of Γ from the value on the draws of the least honest party to the value that the view names. -/
def drift (x : Seen) (R : Others) (v : View) : Gamma :=
  fun k => (R.bare (.gamma k) + v.shift (.bare (.gamma k)) - nearGamma (autoOf x.opened) k : Moulin.Fp).valMinAbs
/-- The move of the seed values from the rows y to the table of the view. -/
def seedMove (y : Halves) (v : View) (b : Fin 3) : Parts := (group (51 + b)).elim 0 fun g a k =>
  (g.read ((v.table.bodiesSk, v.table.bodiesOk) - y) a k : ZMod g.primes.prod).valMinAbs

/-- What the reduction keeps: the public values, its draws, the halves c₀ of the ideal game, and the stand-ins. -/
structure Kit where (pub : Public) (prepared : Prepared) (bodies : Halves) (others : Others) (lead : Lead)
/-- The change at the first store, on the view v. -/
def Kit.change (K : Kit) (s : Run) (v : View) : Change :=
  let d := K.prepared.move + drift K.prepared.toSeen K.others v
  { sk := v.table.bodiesSk - K.bodies.1, ok := v.table.bodiesOk - K.bodies.2, seed := seedMove K.bodies v
    gamma := if h : ∑ k, d k ^ 2 ≤ 11900 ^ 2 then ⟨d, h⟩ else ⟨0, by simp⟩
    whole := true, shares := fun j => (s.secrets T N C j v).share, keys := (s.stored.getD 0).2, handle := (s.stored.getD 0).1 }
/-- The calls of the reduction: those of the ideal game, and private oracles for the streams. -/
abbrev Below := Prog (IdealKeygen.Call F T N ⊕ Stream) (Two (IdealKeygen.Reply F T N) Stream.Ans)
/-- An oracle is passed on. A stream is the drawn one at the drawn coin, and else private. -/
def relay (P : Public) : (z : Oracle ⊕ Stream) → Below T N F (Two Oracle.Ans Stream.Ans z)
  | .inl z => call (Sum.inl (Sum.inl (Sum.inl (Move.oracle z))))
  | .inr (.projection ω) => if ω = P.coin 1 then pure P.bits else call (Sum.inr (Stream.projection ω))
  | .inr (.claims ω) => if ω = P.coin 2 then pure P.weights else call (Sum.inr (Stream.claims ω))
  | .inr (.forms ω) => if ω = P.coin 3 then pure P.factors else call (Sum.inr (Stream.forms ω))
/-- The reduction. -/
def toIdeal : Layer Unit (Tamper.Named (Call.Ans T N F) Names) (Forgery types) (Given E) (IdealKeygen.Reply F T N) (Forgery types) where
  σ := Kit × Bool × Run
  Z := Stream
  V := Stream.Ans
  ν := Stream.dist
  first y := do
    let t := y.1
    let ω ← sample (given (unif Coin) fun ω => ω.bytes 10 = t.ρ ∧ ω.bytes 12 = t.seed)
    let P : Public := ⟨update (← sample (unif _)) 0 ω, t.A, (t.halvesSk, t.halvesOk), ← sample (unif _), ← sample (unif _),
      ← sample (unif _)⟩
    let x ← sample (prepare P)
    let b ← if h : (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
      call (Sum.inl (Sum.inr ⟨⟨x.centre, h.1⟩, x.seeds, h.2⟩)) else pure none
    let b : Halves := b.getD 0
    let L := standIn P x.toSeen (b + x.rests.rows + phi 0 P.table x.move 0) t.t
    let R ← sample Others.law
    pure ((), ⟨P, x, b, R, L⟩, false, L.start N C R)
  host
    | .inr σ, (K, named, s) => pure ((), K, true, if named then s else
        { s with held := handed N C σ (K.lead.whole K.pub.coin K.others), round := fun _ => 22 })
    | .inl (.inl x), (K, named, s) => (·, K, named, s) <$>
        if Open T N F s x then call (Sum.inl (Sum.inl (Sum.inl x))) else pure (Tamper.refusal F T N x)
    | .inl (.inr (.inl z)), (K, named, s) => (·, K, named, s) <$> relay T N F K.pub (.inr z)
    | .inl (.inr (.inr (i, r))), (K, named, s) => if i ∉ honest N C then pure (none, K, named, s) else do
        let y ← (s.step T N C loads i r).via (relay T N F K.pub)
        if s.stored.isNone ∧ y.2.stored.isSome then
          let _ ← call (Sum.inl (Sum.inl (Sum.inr (K.change T N C y.2 (s.view i)))))
        pure (y.1.bind Sum.getLeft?, K, named, y.2)
  last f _ := pure f
end Graupel.Keygen.Whole
