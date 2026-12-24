import Graupel.Adaptive.Keygen.Statement.Solo
import Graupel.Keygen.Whole.Statement.Claim
/-! # Key generation under adaptive corruption: the reduction to the ideal key generation

The reduction toIdeal starts as the static one (Keygen.Whole.Statement.Simulator). It draws the coins, the streams on them
and the vectors of Sampler, makes its choice, and runs the code of h on stand-ins. The ideal game keeps a polynomial f with
the opening key at 0. The point of h for party i is a point that the reduction knows, plus f i in a form on which each list
is 0. So the reduction can list for each party, and it reads f i only when i falls. At the change it names the known part
of each share. It gives up its forgery if h ends on false coins, a false t or a long move of Γ. The layer exchange then takes the table's seed, which comes from the same coin as ρ, to a seed drawn apart. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names View Stream Point Halves Coin Public Kit Others handed prepare standIn phi seedMove seeds)
open IdealKeygen (seeded)
variable (T N : ℕ) (h : Party) {E : Evaluator} (F : Primitives E)

/-- The point with the share y whose list on the drawn weights is 0. -/
def unlisted (P : Public) (y : RQ) : Point :=
  (coefficients y, fun l c => -∑ k, ((P.weights.2.2 l c k).val : ZQ) * coefficients y k)
/-- The move of Γ from the value of the ideal game to the value that the view v names. -/
def shift (K : Kit) (v : View) : Gamma := K.prepared.move + Graupel.Keygen.Whole.drift K.prepared.toSeen K.others v
/-- The change, on the state s of h. -/
def change (K : Kit) (s : Solo) (d : Rest) : Tamper.Change :=
  let v := s.view; let γ := shift K v
  { sk := v.table.bodiesSk - K.bodies.1, ok := v.table.bodiesOk - K.bodies.2, seed := seedMove K.bodies v
    gamma := if e : ∑ k, γ k ^ 2 ≤ 11900 ^ 2 then ⟨γ, e⟩ else ⟨0, by simp⟩
    whole := false, shares := fun j => coefficientElement (s.given j).1 + d.shares j, keys := d.keys, handle := d.handle }
/-- The calls of the reduction: those of the ideal game, and private oracles for the streams. -/
abbrev Below := Prog (After.Call After.ideal F T N ⊕ Stream) (Two (After.Reply After.ideal F T N) Stream.Ans)
def pass (x : Move (scheme F T N)) : Below T N F x.Reply := call (Sum.inl (Sum.inl (Sum.inl x)))
/-- An oracle is passed on. A stream is the drawn one at the drawn coin, and else private. -/
def relay (P : Public) : (z : Ask) → Below T N F z.Ans
  | .inl z => pass T N F (.oracle z)
  | .inr (.projection ω) => if ω = P.coin 1 then pure P.bits else call (Sum.inr (Stream.projection ω))
  | .inr (.claims ω) => if ω = P.coin 2 then pure P.weights else call (Sum.inr (Stream.claims ω))
  | .inr (.forms ω) => if ω = P.coin 3 then pure P.factors else call (Sum.inr (Stream.forms ω))
/-- The draws, whether the shares are named, the state of h on stand-ins, the fallen parties and what the change added. -/
structure Bench where (kit : Kit) (named : Bool) (s : Solo) (fallen : Finset Party) (added : Party → RQ)
def answering : (x : Solo.Call T N F ⊕ Names) → Bench → Below T N F (Tamper.Named (Solo.Call.Ans T N F) Names x × Bench)
  | .inr σ, k => pure ((), if k.named then k else { k with
      named := true, s := { k.s with held := handed N (others N h) σ (k.kit.lead.whole k.kit.pub.coin k.kit.others) h, round := 22 } })
  | .inl (.move (.corrupt i)), k => if i = h then pure (none, k) else (·.elim (none, k) fun u =>
      (some (if k.s.changed then u else blank T N i), { k with
        fallen := insert i k.fallen
        s.lift := update k.s.lift i (unlisted k.kit.pub (u.1.secrets.share - k.added i)) })) <$> pass T N F (.corrupt i)
  | .inl (.move x), k => (·, k) <$> pass T N F x
  | .inl (.stream z), k => (·, k) <$> relay T N F k.kit.pub (.inr z)
  | .inl (.reply r), k => (fun y => (y.1, { k with s := y.2 })) <$> (k.s.step T N h k.fallen r).via (relay T N F k.kit.pub)
  | .inl (.list i), k => pure (k.s.list i, k)
  | .inl (.point i), k => pure (if i ∈ k.fallen then some (k.s.point i) else none, k)
  | .inl (.change d), k => if k.s.Ready N h then let c := change k.kit k.s d
      (fun _ => ((), { k with s.changed := true, added := c.shares })) <$> call (Sum.inl (Sum.inl (Sum.inr c))) else pure ((), k)
/-- The last view of h has the drawn coins and the vector t of the ideal game, which the stand-in holds at the places of s₂, and
the move of Γ is short. -/
def Bench.Sound (k : Bench) : Prop := let v := k.s.view
  v.coin = k.kit.pub.coin ∧ (∀ i, v.table.t i = k.kit.lead.value (.s2 i)) ∧ ∑ i, shift k.kit v i ^ 2 ≤ 11650 ^ 2
/-- The forgery goes on only from such a state. -/
def Bench.kept (k : Bench) (f : Forgery types) : Forgery types := if k.Sound then f else { f with sig := ⟨[], 0, fun _ => false⟩ }
/-- **The reduction.** -/
def toIdeal : Layer Unit (Tamper.Named (Solo.Call.Ans T N F) Names) (Forgery types) (After.Given E)
    (After.Reply After.ideal F T N) (Forgery types) where
  σ := Bench
  Z := Stream
  V := Stream.Ans
  ν := Stream.dist
  first y := do
    let t := y.1
    let ω ← sample (given (unif Coin) fun ω => ω.bytes 10 = t.ρ ∧ ω.bytes 12 = t.seed)
    let P : Public := ⟨update (← sample (unif _)) 0 ω, t.A, (t.halvesSk, t.halvesOk), ← sample (unif _), ← sample (unif _),
      ← sample (unif _)⟩
    let x ← sample (prepare P)
    let b ← if e : (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
      call (Sum.inl (Sum.inr ⟨⟨x.centre, e.1⟩, x.seeds, e.2⟩)) else pure none
    let b : Halves := b.getD 0
    let L := standIn P x.toSeen (b + x.rests.rows + phi 0 P.table x.move 0) t.t
    let R ← sample Others.law
    pure ((), ⟨⟨P, x, b, R, L⟩, false, .start L.draw (R.streams h) 0, ∅, 0⟩)
  host := answering T N h F
  last f k := pure (k.kept f)

/-! ## The seed of the table -/
def reseat (s : Key) (u : State E) : State E := { u with secrets.table := seeded s u.secrets.table }
/-- Answers a call for an adversary that is shown the seed s in place of that of the table t, as IdealKeygen.exchange does.
The states that a fall shows get the seed s. The state of the layer is the halves c0. -/
def exchange (s : Key) (t : Table) : (x : After.Call After.ideal F T N) → After.Bodies →
    Prog (After.Call After.ideal F T N) (After.Reply After.ideal F T N) (After.Reply After.ideal F T N x × After.Bodies) :=
  let ask (x) := call (R := After.Reply After.ideal F T N) x
  fun
  | .inl (.inl (.oracle (.inl (.halvesSk y)))), b => (·, b) <$> ask (.inl (.inl (.oracle (.inl (.halvesSk (Equiv.swap s t.seed y))))))
  | .inl (.inl (.oracle (.inl (.halvesOk y)))), b => (·, b) <$> ask (.inl (.inl (.oracle (.inl (.halvesOk (Equiv.swap s t.seed y))))))
  | .inl (.inl (.corrupt i)), b => (fun r => (r.map fun u => (reseat s u.1, u.2.map (reseat s)), b)) <$> ask (.inl (.inl (.corrupt i)))
  | .inl (.inl x), b => (·, b) <$> ask (.inl (.inl x))
  | .inl (.inr d), b => (·, b) <$> ask (.inl (.inr { d with handle := some (After.handle F T N d (d.table (After.fill b (seeded s t)))) }))
  | .inr c, b => (fun r => (r, r.getD b)) <$> ask (.inr c)
def reseeded (A : After.Adversary After.ideal F T N) : After.Adversary After.ideal F T N := fun y => do
  let s ← sample (seeds y.1.ρ)
  Prod.fst <$> (A (seeded s y.1, fun _ => none)).serve (exchange T N F s y.1) 0
end Graupel.Adaptive.Keygen
