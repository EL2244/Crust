import Common.Threshold
/-! # An ideal board for protocols with one coordinator

Many threshold protocols run in rounds through an untrusted coordinator that sums the parties' messages, and they test
the sums by one-time MACs. The board is the ideal form of their channels. A *place* names a round of a session together
with all that the coordinator has returned so far. It is the protocol's duty to fold these replies into its places. The adversary learns the kind and place of
each honest act other than a refused release or pass.
Of the values it sees only their sum, and only once all honest parties of the set `S` have sent at one place. For a check, the adversary names the corrupt parties' part `σ`
for each honest party before that party's share counts, and it sees the honest sum only after all have counted.

The board is close to `Resource.compute` for sums. Honest callers learn nothing of who is corrupt, a corrupt caller gets
nothing that the adversary does not get in its own name, and each answer to an honest party waits for the adversary. Any
honest party may learn that a check passed, which allows more than the real channels do. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold

/-- The vocabulary of a board: places, with the context of a commitment (session and step) and the parties outside `S`
that watch a check; padded values `V`; check shares `D`; and a cap `N` on the parties of one round. -/
structure Rounds (Id : Type) : Type 1 where
  (Pl Cx V D : Type) [addV : AddCommGroup V] [addD : AddCommGroup D] [finV : Fintype V] [finD : Fintype D]
  (ctx : Pl → Cx) (watchers : Pl → Finset Id) (N : ℕ)
attribute [instance] Rounds.addV Rounds.addD Rounds.finV Rounds.finD
variable {Id : Type} (ρ : Rounds Id)
/-- A place with its set `S`. -/
abbrev Rounds.At := ρ.Pl × Finset Id
/-- Party `i` may take part at `a`. -/
def Rounds.Member (i : Id) (a : ρ.At) : Prop := i ∈ a.2 ∧ #(a.2 ∪ ρ.watchers a.1) ≤ ρ.N

/-- What an honest party asks: send a padded value, commit to a check share, let the share count once the adversary says that the commitments
are in, learn whether the check passed, and take over the history of an earlier run of its own. -/
inductive Act (V D : Type) | send (a : ρ.At) (x : V) | commit (a : ρ.At) (δ : D) | release (a : ρ.At) | passes (a : ρ.At)
  | follow (run : ℕ)
abbrev Act.Ans {V D : Type} : Act ρ V D → Type | .release _ | .passes _ => Prop | _ => Unit
/-- An act without its secret value. -/
def Act.head {V D : Type} : Act ρ V D → Act ρ Unit Unit
  | .send a _ => .send a () | .commit a _ => .commit a () | .release a => .release a | .passes a => .passes a
  | .follow n => .follow n
/-- What the adversary asks: the honest sum of values or of check shares, the kind and place of each honest act other than a refused release or pass since it
last asked, and to set for party `i` the part `σ` for a release and the place at which its check may pass. -/
inductive Look | sum (a : ρ.At) | check (a : ρ.At) | heads | offer (i : Id) (σ : Option (ρ.At × ρ.D)) (pass : Option ρ.At)
abbrev Look.Ans : Look ρ → Type
  | .sum _ => Option ρ.V | .check _ => Option ρ.D | .heads => List (Act ρ Unit Unit) | .offer .. => Unit

structure Board where
  (sent : ρ.At → Id → Option ρ.V) (vowed : ρ.At → Id → Option ρ.D) (counted : ρ.At → Id → Option ρ.D)
  (used : Id → ρ.Cx → Prop) (offer : Id → Option (ρ.At × ρ.D)) (leave : Id → Option ρ.At) (heads : List (Act ρ Unit Unit))
def Board.init : Board ρ := ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => False, fun _ => none, fun _ => none, []⟩
variable {ρ} (bad : Id → Prop)
/-- The honest parties of a set. -/
def honest (S : Finset Id) : Finset Id := S.filter (¬ bad ·)
/-- The sum over the honest parties of `S`, once `ready` holds for each. -/
def total {M : Type} [AddCommMonoid M] (S : Finset Id) (ready : Id → Prop) (x : Id → Option M) : Option M :=
  if ∀ j ∈ honest bad S, ready j then some (∑ j ∈ honest bad S, (x j).getD 0) else none
def Board.check (b : Board ρ) (a : ρ.At) : Option ρ.D := total bad a.2 (fun j => (b.counted a j).isSome) (b.vowed a)
/-- All honest parties of `S` let their shares count, and each one's `σ` cancels the honest sum. -/
def Board.Passes (b : Board ρ) (a : ρ.At) : Prop :=
  ∃ δ ∈ b.check bad a, ∀ j ∈ honest bad a.2, ∃ σ ∈ b.counted a j, σ + δ = 0
def put {A M : Type} (f : A → Id → Option M) (a : A) (i : Id) (x : M) : A → Id → Option M :=
  update f a (update (f a) i (some x))
/-- The act of the honest party `i`. A party sends once at a place, and commits once in a context. -/
def Board.act (i : Id) : (x : Act ρ ρ.V ρ.D) → Board ρ → x.Ans × Board ρ
  | .send a x, b => ((), { b with
      sent := if ρ.Member i a ∧ b.sent a i = none then put b.sent a i x else b.sent, heads := b.heads ++ [.send a ()] })
  | .commit a δ, b => let ok := ρ.Member i a ∧ ¬ b.used i (ρ.ctx a.1)
    ((), { b with vowed := if ok then put b.vowed a i δ else b.vowed, heads := b.heads ++ [.commit a ()]
                  used := fun j c => b.used j c ∨ ok ∧ j = i ∧ c = ρ.ctx a.1 })
  | .release a, b => match b.offer i with
    | some (a', σ) => if a' = a ∧ (b.vowed a i).isSome ∧ b.counted a i = none then
        (True, { b with counted := put b.counted a i σ, heads := b.heads ++ [.release a] }) else (False, b)
    | none => (False, b)
  | .passes a, b => if b.leave i = some a ∧ b.Passes bad a then (True, { b with heads := b.heads ++ [.passes a] }) else (False, b)
  | .follow n, b => ((), { b with heads := b.heads ++ [.follow n] })
def Board.look : (x : Look ρ) → Board ρ → x.Ans × Board ρ
  | .sum a, b => (total bad a.2 (fun j => (b.sent a j).isSome) (b.sent a), b)
  | .check a, b => (b.check bad a, b)
  | .heads, b => (b.heads, { b with heads := [] })
  | .offer i σ p, b => ((), { b with offer := update b.offer i σ, leave := update b.leave i p })

/-! ## Protocols over the board -/
variable {τ : Types} {O : Type} {RO : O → Type}
/-- A scheme whose steps may also act on channels. The other fields are those of `Scheme`, and `Ask` names its other
ideal resources. -/
structure Protocol (τ : Types) (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) where
  (In Out State : Type) (Coins Shared : Type := Unit) (Ask : Type := Empty) (Ans : Ask → Type := fun _ => Unit)
  setup : Prog O RO (τ.Pub × (τ.Id → State) × Shared)
  card : τ.Pub → τ.Id → τ.Card
  given : τ.Pub → Holding τ → Prop := fun _ _ => False
  coins : PMF Coins
  step : τ.Id → ℕ → Command τ ⊕ In → Coins → State →
    Prog ((O ⊕ Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO Ans) (Act.Ans ρ)) ((Out × List (Note τ)) × State)
  ideal : (τ.Id → Prop) → Option τ.Id → (x : Ask) → Shared → Prog O RO (Ans x × Shared)
  verify : τ.Pub → τ.Key → τ.Msg → τ.Sig → Prog O RO Prop
  echo : τ.Aux → τ.Card → Option τ.Token := fun _ _ => none
variable {ρ : Rounds τ.Id} (P : Protocol τ O RO ρ)
/-- An answer that says nothing. -/
def Act.idle {V D : Type} : (x : Act ρ V D) → x.Ans
  | .send .. | .commit .. | .follow _ => () | .release _ | .passes _ => False
/-- Where the calls of a step go: to the oracles, to the other resources or to the board. -/
def Protocol.route : (y : (O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) → Prog (O ⊕ P.Ask ⊕ Act ρ ρ.V ρ.D ⊕ Look ρ)
    (Two RO (Two P.Ans (Two (Act.Ans ρ) (Look.Ans ρ)))) (Two (Two RO P.Ans) (Act.Ans ρ) y)
  | .inl (.inl y) => .ask (.inl y) .ret | .inl (.inr y) => .ask (.inr (.inl y)) .ret
  | .inr y => .ask (.inr (.inr (.inl y))) .ret
/-- **The protocol over the ideal board.** Only honest parties act. The adversary asks as itself or as any corrupt party. -/
@[reducible] def Protocol.onBoard : Scheme τ O RO where
  In := P.In
  Out := P.Out
  State := P.State
  Coins := P.Coins
  Shared := P.Shared × Board ρ
  Ask := P.Ask ⊕ Act ρ ρ.V ρ.D ⊕ Look ρ
  Ans := Two P.Ans (Two (Act.Ans ρ) (Look.Ans ρ))
  setup := (fun r => (r.1, r.2.1, r.2.2, .init ρ)) <$> P.setup
  card := P.card
  given := P.given
  coins := P.coins
  step i n x c s := (P.step i n x c s).via P.route
  ideal bad c
    | .inl y, z => (fun r => (r.1, r.2, z.2)) <$> P.ideal bad c y z.1
    | .inr (.inl y), z => pure <| match c with
      | some i => if bad i then (y.idle, z) else ((z.2.act bad i y).1, z.1, (z.2.act bad i y).2)
      | none => (y.idle, z)
    | .inr (.inr y), z => pure ((z.2.look bad y).1, z.1, (z.2.look bad y).2)
  verify := P.verify
  echo := P.echo
end Common.Channels
