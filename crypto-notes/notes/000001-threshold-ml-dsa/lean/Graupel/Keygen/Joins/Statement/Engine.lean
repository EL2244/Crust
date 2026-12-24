import Graupel.Keygen.Joins.Statement.Ideal
import Graupel.Keygen.Whole.Statement.Claim
/-! # Rounds 23 to 32 over the ideal engine and ideal channels, followed by any later game

The rounds, the ideal parts and the limits are those of Graupel.Keygen.Whole.Statement.Game, and the bound is that of Claim in the same
folder, with its constants. The adversary names the origin of the handle at the first store, as it names the handle. The reduction is
that of Whole.Statement.Simulator. It also tells the ideal game of each store, and it passes each move of the later game on. This is
Games 4 to 8 of proofs/graupel-keygen.md for later code of any kind, in a coarser form. It is for one key generation, one committee, static corruption of fewer than T parties and a
classical adversary, and Later says for which goals it has content. The work of the reduction is that which
Whole.Costs lists, and no claim counts it. -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Joins
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α)

/-! ## The game -/
/-- A move of the later game, a call of an oracle or a stream, and a reply to a party in key generation with an origin. -/
abbrev Call := F.Q ⊕ (Oracle ⊕ Stream) ⊕ Party × Reply × D
abbrev Call.Ans : Call F → Type
  | .inl x => F.R x | .inr (.inl z) => Two Oracle.Ans Stream.Ans z | .inr (.inr _) => Option Message
/-- The record of formed shares, the origin of the first store and the state of the later game. -/
abbrev Rest := Formed × Option D × F.S
/-- These after the step y of party i on a reply to round ι. A party forms its share when it sends in round 29. -/
def noted (i : Party) (ι : ℕ) (d : D) (y : Option (Message ⊕ Secrets) × Run) (u : Rest F) : Rest F := match y.1 with
  | some (.inl _) => if ι = 28 then (update u.1 i (y.2.secrets T N C i (y.2.view i)).share, u.2) else u
  | some (.inr p) => (u.1, u.2.1.getD d, F.store ⟨inside N p, u.1, u.2.1.getD d⟩ u.2.2)
  | none => u
/-- Key generation followed by F, as a protocol over the engine. -/
def host : Host α where
  S := Run × Rest F
  Z := Oracle ⊕ Stream
  Q := Call F
  I := Unit
  V := Two Oracle.Ans Stream.Ans
  R := Call.Ans F
  ν | .inl z => z.dist | .inr z => z.dist
  init := do
    let f ← sample (indep fun _ => Draw.law); let x ← sample (unif _); let K ← sample (unif _)
    pure ((), ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩, fun _ => none, none, F.init)
  enter h s := pure ({ s.1 with held := h, round := fun _ => 22 }, s.2)
  answer
    | .inl x, (s, f, o, g) => (fun r => (r.1, s, f, o, r.2)) <$> onOracle (F.answer x g)
    | .inr (.inl z), s => (·, s) <$> call z
    | .inr (.inr (i, r, d)), (s, u) => if i ∉ honest N C then pure (none, s, u) else
        (fun y => (y.1.bind Sum.getLeft?, y.2, noted T N C F i (s.round i) d y u)) <$> s.step T N C loads i r
  last a s := (s.1.stored.isSome ∧ ·) <$> onOracle (F.last a s.2.2.2)
abbrev Adversary := (host T N C loads F).Adversary
/-- **The chance that an honest party stores and A wins the later game.** -/
def forge (A : Adversary T N C loads F) : ℝ := (host T N C loads F).chance N C A

/-! ## The reduction -/
/-- The change at the first store, on the view v. -/
def naming (K : Kit) (s : Run) (v : View) (d : D) : Naming D := let c := K.change T N C s v
  ⟨c.sk, c.ok, c.seed, c.gamma, c.shares, c.keys, (s.stored.getD 0).1, d⟩
abbrev Below := Prog (Ideal.Call F ⊕ Stream) (Two (Ideal.Call.Ans F) Stream.Ans)
def tell (x : Ideal.Call F) : Below F x.Ans := call (Sum.inl x)
/-- An oracle is passed on. A stream is the drawn one at the drawn coin, and else private. -/
def relay (P : Public) : (z : Oracle ⊕ Stream) → Below F (Two Oracle.Ans Stream.Ans z)
  | .inl z => tell F (.oracle z)
  | .inr (.projection ω) => if ω = P.coin 1 then pure P.bits else call (Sum.inr (Stream.projection ω))
  | .inr (.claims ω) => if ω = P.coin 2 then pure P.weights else call (Sum.inr (Stream.claims ω))
  | .inr (.forms ω) => if ω = P.coin 3 then pure P.factors else call (Sum.inr (Stream.forms ω))
def toIdeal : Layer Unit (Tamper.Named (Call.Ans F) Names) α Table (Ideal.Call.Ans F) α where
  σ := Kit × Bool × Run
  Z := Stream
  V := Stream.Ans
  ν := Stream.dist
  first t := do
    let ω ← sample (given (unif Coin) fun ω => ω.bytes 10 = t.ρ ∧ ω.bytes 12 = t.seed)
    let P : Public := ⟨update (← sample (unif _)) 0 ω, t.A, (t.halvesSk, t.halvesOk), ← sample (unif _), ← sample (unif _),
      ← sample (unif _)⟩
    let x ← sample (prepare P)
    let b ← if h : (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
      tell F (.choose ⟨⟨x.centre, h.1⟩, x.seeds, h.2⟩) else pure none
    let b : Halves := b.getD 0
    let L := standIn P x.toSeen (b + x.rests.rows + phi 0 P.table x.move 0) t.t
    let R ← sample Others.law
    pure ((), ⟨P, x, b, R, L⟩, false, L.start N C R)
  host
    | .inr σ, (K, named, s) => pure ((), K, true, if named then s else
        { s with held := handed N C σ (K.lead.whole K.pub.coin K.others), round := fun _ => 22 })
    | .inl (.inl x), u => (·, u) <$> tell F (.later x)
    | .inl (.inr (.inl z)), (K, named, s) => (·, K, named, s) <$> relay F K.pub z
    | .inl (.inr (.inr (i, r, d))), (K, named, s) => if i ∉ honest N C then pure (none, K, named, s) else do
        let y ← (s.step T N C loads i r).via (relay F K.pub)
        if s.stored.isNone ∧ y.2.stored.isSome then tell F (.name (naming T N C K y.2 (s.view i) d))
        if (y.1.bind Sum.getRight?).isSome then tell F (.store i)
        pure (y.1.bind Sum.getLeft?, K, named, y.2)
  last a _ := pure a
/-- The adversary after the ideal key generation. -/
def tied (A : Adversary T N C loads F) : Ideal.Adversary F := (toIdeal T N C loads F).run A

/-! ## The claims -/
/-- Marks the calls of oracles and of streams. -/
def isOracle : Call F ⊕ Names → Bool | .inl (.inl x) => F.isOracle x | .inl (.inr (.inl _)) => true | _ => false
/-- A makes at most qH such calls and sends at most M messages. -/
def Counted (A : Adversary T N C loads F) (qH M : ℕ) : Prop := Law.Calls (isOracle F) (A ()) qH ∧ Law.Calls (!isOracle F ·) (A ()) M
/-- **A win after key generation gives a win after the ideal key generation**, for each later game. -/
def ToIdeal : Prop := ∀ T N C loads (D α : Type) (F : After D α) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → Counted T N C loads F A qH M →
  forge T N C loads F A ≤ checks (qH + M) + price (Ideal.chance T N C F (tied T N C loads F A))
/-- The calls and messages of the reduction. -/
def Costs : Prop := ∀ T N C loads (D α : Type) (F : After D α) (A : Adversary T N C loads F) (qH M : ℕ),
  Counted T N C loads F A qH M → Ideal.Counted (tied T N C loads F A) (qH + 3 * M) (M + 1)
end Graupel.Keygen.Whole.Joins
