import Nunatak.Engine.Proof.Bound.Game
/-! # The dealer's proof on the table of the engine's oracles

When the dealer of a batch is corrupt, the coins of its proof come from the oracles under Fiat-Shamir, and nothing that the
two honest signers use in that proof is hidden from it. So whether a false proof passes is a property of the table of the
engine's random oracles. This file fixes that property and states the claims that bound its chance.

**Traces.** A *setting* says which requests count, and what a request, its name and the dealt halves fix: the salt of the
digests and the tables, stream and value `pv` of the proof. A *trace* lists a request, a name, dealt halves, five levels, six
digests, the weights and five points. Its *point of level `j`* is the call of the coin oracle on its first `j + 1` digests and
its first `j` coins (the first weight, then the points). The trace is *rooted* at level `j` if the table holds its name,
the digests of its dealt halves and of its first `j` levels, and its points of the levels below `j` with its own coins as
answers.

**Bad tables.** A table is *bad* if two calls of the name or digest oracles have one answer, or if it holds a trace with a
false relation up to a level at which the proof is no longer doomed. A point in the table is *open* if the table lacks one of
the earlier points of its chain and holds none with another coin than the point read. An open point may still join a rooted
trace, but only if the next answer at a missing point is the coin that it read. The *potential* of a table is 1 if it is bad,
and else the count of its open points times the largest chance of one coin.

**The claims.** A new entry raises the potential by little in the mean (`OneEntry`): a name or a digest may meet an earlier one
or one that an earlier point read, and a point may be open itself or take a rooted trace out of doom. If the first slip of a
run is a delivery with a false relation of a corrupt dealer, the table is bad (`SlipIsBad`). An ask makes at
most 36 calls of the coin and digest oracles and one of the name oracle (`AskCalls`). -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

/-- The halves that the dealer deals to the second signer, on both sides. -/
abbrev Dealt := Halves .nonce × Halves .commit
/-- What fixes one proof: the products of each relation, the tables of both verifiers, the first verifier's stream and the
second verifier's value `pv`. -/
structure Inst (F : Field₂) where
  (pr : List ℕ) (u v l₁ l₂ : ℕ → ZMod 2) (st₁ : Stream F) (pv : F.E)
/-- The requests that count, and what a request, its name and the dealt halves fix. -/
structure Setting (F : Field₂) where
  good : Request → Prop
  salt : Request → Sid → B32
  inst : Request → Sid → Dealt → Inst F
/-- Each proof of a request that counts fits the nodes, has a weight for each relation, and has levels of degree at most `D`. -/
def Setting.Small (S : Setting F) (D : ℕ) : Prop := ∀ rq s h, S.good rq →
  Check.Fits (S.inst rq s h).pr.sum ∧ (S.inst rq s h).pr.length ≤ relCap ∧ ∀ k < 5, Check.deg (S.inst rq s h).pr.sum k ≤ D
/-- The first weight, which starts the chain of coins. -/
def firstWeight (w : Weights F) : F.E := w ⟨0, by norm_num⟩
/-- A trace of the dealer's proof: a request, a name, dealt halves, five levels, six digests, the weights and five points. -/
structure Trace (F : Field₂) where
  (rq : Request) (s : Sid) (h : Dealt) (lv : Fin 5 → LevelVals F) (gs : Fin 6 → B64) (w : Weights F) (pts : Fin 5 → F.E)

namespace Trace
variable (S : Setting F) (T : Tab (Call.Reply F M)) (t : Trace F)
/-- The digests that the point of level `j` reads. -/
def gsTo (j : ℕ) : List B64 := (List.ofFn t.gs).take (j + 1)
/-- The coins that the point of level `j` reads: the first weight, then the points. -/
def csTo (j : ℕ) : List F.E := (firstWeight t.w :: List.ofFn t.pts).take j
/-- An answer at the point of level `j` gives the trace's coin: its weights at level 0, and its point `j - 1` after. -/
def Gets (j : ℕ) (a : Weights F × F.Point) : Prop := (j = 0 → a.1 = t.w) ∧ ∀ k : Fin 5, j = k.val + 1 → a.2.1 = t.pts k
/-- The trace is rooted at level `j`: its request counts, and the table holds its name, the digests of its dealt halves and of
its first `j` levels, and its points of the levels below `j` with its coins. -/
def Rooted (j : ℕ) : Prop :=
  S.good t.rq ∧ T (.sid t.rq) = some t.s ∧ T (.digest (S.salt t.rq t.s) t.s (.dealt t.h)) = some (t.gs 0) ∧
  (∀ i : Fin 5, i.val < j → T (.digest (S.salt t.rq t.s) t.s (.level i (t.lv i))) = some (t.gs i.succ)) ∧
  ∀ i < j, ∃ a, T (.coin t.s (t.gsTo i) (t.csTo i)) = some a ∧ t.Gets i a
/-- The table holds the trace up to level `j`: it is rooted there, and the table holds its point of level `j` with its coin. -/
def In (j : ℕ) : Prop := t.Rooted S T j ∧ ∃ a, T (.coin t.s (t.gsTo j) (t.csTo j)) = some a ∧ t.Gets j a
/-- Some relation of the trace's proof is false. -/
def Wrong : Prop :=
  let I := S.inst t.rq t.s t.h
  ¬ Check.Holds I.pr I.u I.v I.l₁ I.l₂
/-- The trace's proof is doomed after its first `j` points. -/
def Doomed (j : ℕ) : Prop :=
  let I := S.inst t.rq t.s t.h
  Check.Doomed (Check.Field.ofBit F) (Check.Field.nodes F) I.pr I.u I.v I.l₁ I.l₂ (Check.weights t.w)
    (Check.Field.stream F I.st₁) I.pv (fun i => Check.Field.vals F (t.lv i)) t.pts j
end Trace

/-- The calls that count: those of the name, coin and digest oracles. -/
def counted : Call F M → Bool | .sid _ | .coin .. | .digest .. => true | _ => false
/-- The value of an answer that a later call may read: a name, a digest, the first weight at a point that reads no coin, and
the point at another. -/
def value : (x : Call F M) → Call.Reply F M x → B64 ⊕ F.E
  | .sid _, s => .inl s
  | .digest .., g => .inl g
  | .coin _ _ cs, a => .inr (if cs = [] then firstWeight a.1 else a.2.1)
  | .weights _, _ => .inl 0
  | .mac .., _ => .inl 0
/-- The value that the point `z` read in the place of the call `x`. -/
def place : Call F M → Call F M → Option (B64 ⊕ F.E)
  | .sid _, .coin s _ _ => some (.inl s)
  | .digest _ _ (.dealt _), .coin _ gs _ => gs[0]?.map .inl
  | .digest _ _ (.level i _), .coin _ gs _ => gs[i.val + 1]?.map .inl
  | .coin _ _ cs₀, .coin _ _ cs => cs[cs₀.length]?.map .inr
  | _, _ => none
/-- The calls of the name and digest oracles. -/
def hashed : Call F M → Bool | .sid _ | .digest .. => true | _ => false
/-- Two calls of the name or digest oracles have one answer. -/
def Meet (T : Tab (Call.Reply F M)) : Prop :=
  ∃ x x' a a', x ≠ x' ∧ hashed x = true ∧ hashed x' = true ∧ T x = some a ∧ T x' = some a' ∧ value x a = value x' a'
/-- **A bad table**: two answers meet, or the table holds a trace with a false relation up to a level at which it is not doomed. -/
def BadTable (S : Setting F) (T : Tab (Call.Reply F M)) : Prop :=
  Meet T ∨ ∃ (t : Trace F) (j : ℕ), j ≤ 5 ∧ t.In S T j ∧ t.Wrong S ∧ ¬ t.Doomed S j
/-- The call `x` is an earlier point of the chain of the point `z`. -/
def Below (x z : Call F M) : Prop :=
  ∃ s gs cs i, z = .coin s gs cs ∧ i < cs.length ∧ x = .coin s (gs.take (i + 1)) (cs.take i)
/-- An open point: the table holds it, lacks an earlier point of its chain, and holds each other with the coin that it read. -/
def Open (T : Tab (Call.Reply F M)) (z : Call F M) : Prop :=
  T z ≠ none ∧ (∃ x, Below x z ∧ T x = none) ∧ ∀ x a, Below x z → T x = some a → place x z = some (value x a)
/-- The largest chance that a new coin is a given one. -/
def coinChance (F : Field₂) : ℝ≥0∞ := 1 / (Fintype.card F.E - 2 ^ 16 : ℕ)
/-- **The potential** of a table: 1 if it is bad, and else the count of its open points times the largest chance of a coin. -/
def potential (S : Setting F) (T : Tab (Call.Reply F M)) : ℝ≥0∞ :=
  if BadTable S T then 1 else ∑' z, coinChance F * ind (Open T z)
/-- The entries of a table at calls that count. -/
def entries (T : Tab (Call.Reply F M)) : Set (Call F M) := {x | counted x = true ∧ T x ≠ none}
/-- The chance that one coin takes a proof with levels of degree at most `D` out of doom. -/
def escapeChance (F : Field₂) (D : ℕ) : ℝ≥0∞ := 1 / Fintype.card F.E + D / (Fintype.card F.E - 2 ^ 16 : ℕ)

/-- **One entry.** In a setting whose proofs are small, a call of the engine's oracles on a table with at most `n` entries that
count raises the potential in the mean by at most `escapeChance + coinChance + 2 n / 2^512`, and a call that does not count
does not raise it. -/
def OneEntry : Prop := ∀ (F : Field₂) (M : EtaMac) (S : Setting F) (D : ℕ), S.Small D →
  ∀ (x : Call F M) (T : Tab (Call.Reply F M)) (n : ℕ), (entries T).encard ≤ n →
    mean (ro (ν F M) x T) (fun r => potential S r.2) ≤
      potential S T + (counted x).toNat * (escapeChance F D + coinChance F + 2 * n * (1 / 2 ^ 512))

/-! ## The setting of the engine -/
section Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
/-- The seeds that a party reads for a request under a key whose seed at each name is `f`: those at the request's name and at
its old names. It is irreducible, since unfolding it compares names bit by bit. -/
@[irreducible] def fetched (f : Sid → Seed F M) (rq : Request) (sd : Sid) : Sid → Seed F M := fun s' =>
  if s' = sd then f sd else (((rq.plan.old.map fun x => (x.1, f x.1)).find? (·.1 = s')).map (·.2)).getD (f sd)
variable (c : Corruption) (A : Mat) (seedAt : Party → Sid → Seed F M)
/-- The inputs of signer `i` that its part of the dealer's proof reads, when `seedAt p` gives the seeds of the key that party
`p` lacks: the matrix, the request, its name and the seeds that the signer shares with the dealer. -/
def inputsOf (rq : Request) (sd : Sid) (i : Signer) : Inputs F M :=
  let f := fetched (seedAt (rq.plan.roles (lacking (pieceOf i)))) rq sd
  ⟨A, rq, sd, i, f, f, fun _ => 0⟩
/-- A state of the exchange before any message. -/
def blank : RunState F M := ⟨none, [], [], false⟩
/-- **The setting of the engine**: the well-formed requests whose dealer is corrupt, with the salt, tables, stream and `pv`
that the two signers take from their seeds with the dealer and from the dealt halves. -/
def setting : Setting F where
  good rq := rq.plan.Ok ∧ c.At rq.plan.roles 0
  salt rq s := ((inputsOf A seedAt rq s 1).seedD s).salt
  inst rq s h :=
    let t₁ := (inputsOf A seedAt rq s 0).dealerTables (.inl 0) blank
    let t₂ := (inputsOf A seedAt rq s 1).dealerTables (.inr (h, 0)) blank
    ⟨t₁.1, t₁.2.1, t₂.2.1, t₁.2.2, t₂.2.2, ((inputsOf A seedAt rq s 0).seedD s).proofDealer,
      ((inputsOf A seedAt rq s 1).seedD s).proofDealer 0⟩
end Engine

/-- **The slip leaves a bad table.** On every run of the engine with random seeds whose first slip is a delivery with a false
relation of a corrupt dealer's proof, the last table of the engine's oracles is bad in the setting of the engine. -/
def SlipIsBad : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (c : Corruption)
    (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) (α : Type)
    (p : Prog (FAsk F M (Bound.Wp H expandA)) (Two (Two (Bound.Wp H expandA).R (Call.Reply F M)) (RAsk.Reply F M)) α),
  ∀ r ∈ (lawWith (Bound.engHost H expandA c Fpr a s piece keys) p Bound.runStart).support,
    r.2.1.1.slips.head? = some .dealerRel → BadTable (setting c a.2 fun q => Fpr (keys q)) r.2.2

/-- The calls that count, among those of the world and of the engine's oracles. -/
def countedW {W : World} : W.Q ⊕ Call F M → Bool | .inl _ => false | .inr x => counted x
/-- **The calls of an ask.** On every path, the engine with random seeds answers a call or an ask of the forger with at most
one call that counts for a call of the coin or digest oracle, 36 for an ask that reads seeds, and one for a call or ask that
names a request. -/
def AskCalls : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (c : Corruption)
    (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
    (x : FAsk F M W) (u : RState F M × RandState F M),
  (engine (Hook.random W c a s piece Fpr keys) a.2 c piece x u).Calls countedW
    (x.isChain.toNat + 36 * x.isRead.toNat + x.isName.toNat)
end Nunatak.Engine.Slips.Dealer
