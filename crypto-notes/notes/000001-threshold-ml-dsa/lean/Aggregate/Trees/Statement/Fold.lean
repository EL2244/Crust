import Aggregate.Trees.Statement.Form
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fields

/-!
# Folds in a tree, on a record of calls of the inner hash

A fold takes up to eight claims on the tables of a middle system to one claim. This file reads a transcript as a fold,
shows that a false fold in the tree game gives a bad record of calls, and bounds the bad event where the inner hash is
ideal. The circuits evaluate a fixed hash, which an adversary computes with no counted call. So that bound is evidence
for the premise on folds, and no theorem joins it to the bound on forgers.
On the built hash two free calls give a collision, since the permutation can be inverted. So the event has content only
on the calls of a node, whose transcript starts at the salt.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.ClaimFold Aggregate.Tree.Rec Aggregate.Descent Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fidelity.Shown (sorts)
open Aggregate.Iop.Fidelity.Built (asked chainOf)
open Aggregate.Iop.Fields (K E4)

/-- The claims that enter a fold, with their size class. -/
structure Folding where
  size : Size
  J : ℕ
  P : Fin J → Fin 45 → E4
  v : Fin J → E4

variable (keys : Size → List K) (tables : Size → List (Entry E4))
/-- The first message holds the count, the outer system's key under the tag 65,534, the middle system's key and the claims. -/
def Folding.Opens (f : Folding) (st : Start sorts) : Prop :=
  f.size ∈ sizes ∧ f.J ≤ 8 ∧ ∃ own : List K, own.length = (if st.tag = word 65534 then 7 else 0) ∧
    ∃ ls, Fold.Spelled limbs embAlg f.P f.v ls ∧
      st.msg.1.reverse = ((word f.J :: (own ++ keys f.size)) :: Fold.pieces ls).map Shown.fill
/-- The table of the claims, the coordinates in the order of their rounds, and the reading of messages and coins. -/
def Folding.table (f : Folding) : (Fin 45 → E4) → E4 := entrySum 20 19 (tables f.size)
@[inherit_doc Folding.table] def order : List (Fin 45) := (Core.folding 0).order
@[inherit_doc Folding.table] def reader : OneMessageFold.Reader sorts E4 := foldReader ([] : List (OneMessage.System Unit))
/-- The state after the coin `e` of the last cell. -/
def Folding.state (f : Folding) : Chain sorts → List (Option sorts.Val) → E4 → FoldGame.State (Fin 45) E4
  | .first _, _, e => ⟨e, order, 0, batch e f.v⟩
  | .next ch _ m, vals, e =>
    let s := state f ch vals.tail ((vals.headD none).elim 0 reader.draw)
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e, ClaimFold.nextClaim s.claim (reader.pair m).1 (reader.pair m).2 e⟩
/-- The rest of the fold is doomed after the coin `e`. -/
def Folding.Doomed (f : Folding) (v : View sorts) (e : E4) : Prop := let s := f.state v.chain v.vals e
  Prot.Doomed (line E4 2) (ClaimFold.Holds (f.table tables)) (rounds order.toFinset s.γ f.P s.todo s.Q s.claim)
/-- The first coin meets at most 7 roots, and each later one 2. -/
def roots : Chain sorts → ℕ | .first _ => 7 | .next .. => 2
/-- The game of folds. A run is accepted if the last test passes with a true output, and it misses if an input is false. -/
def foldGame : Game sorts :=
  { Shown.base PinsTie.doms with
    runs ch := ∃ f : Folding, f.Opens keys ch.start ∧ ch.round ≤ 45
    line ch := (roots ch : ℚ) / Fintype.card E4
    before v := ∃ f : Folding, f.Opens keys v.chain.start ∧
      Pr (PMF.uniformOfFintype E4) {e | ¬ f.Doomed tables v e} ≤ line E4 (roots v.chain)
    after v u := ∃ f : Folding, f.Opens keys v.chain.start ∧ f.Doomed tables v (reader.draw u)
    ext v := ∃ f : Folding, f.Opens keys v.chain.start ∧ ∀ j, ClaimFold.Holds (f.table tables) (f.P j, f.v j)
    accepts r vals u := ∃ f : Folding, f.Opens keys r.chain.start ∧ let s := f.state r.chain vals (reader.draw u)
      s.todo = [] ∧ ∃ v, v * ClaimFold.weight order.toFinset s.γ f.P s.Q = s.claim ∧ ClaimFold.Holds (f.table tables) (s.Q, v)
    holds st _ _ := ∃ f : Folding, f.Opens keys st ∧ ∀ j, ClaimFold.Holds (f.table tables) (f.P j, f.v j) }
/-- The keys have seven words and differ. -/
def Apart : Prop := (∀ c, (keys c).length = 7) ∧ Set.InjOn keys {c | c ∈ sizes}

/-- The calls of a fold's transcript, and those of the fold of a node. -/
def foldCalls (pub : Size × List ℕ) (level : ℕ) (m : Transcript.Mach K) : List (Cell sorts) :=
  (chainOf limbs (fun i => saltIn pub i) (level - 1) m).prefixes.map Chain.last
@[inherit_doc foldCalls] def nodeFold : (parts tables).Node → List (Cell sorts)
  | .wrap x _ y => foldCalls x.pub 65 y.fold
  | .join x y _ _ => foldCalls x.pub (2 * x.level + 63) y.2.1.fold
  | .outer pub _ _ ys => ys.head?.elim [] fun y => foldCalls pub 65535 y.2.1.fold
/-- The claims that enter the fold of a node. -/
def entering : (parts tables).Node → List (Size × Evaluation)
  | .wrap x _ y => y.claims.map (x.pub.1, ·)
  | .join _ y z _ => [y.1.acc, y.2.2, z.1.acc, z.2.2]
  | .outer _ _ _ ys => ys.flatMap fun y => [y.1.acc, y.2.2]
/-- The keys of the middle systems as words. -/
def Fixed.names (F : Fixed) (c : Size) : List K := List.ofFn fun i => word (F.middleKey c i).val

/-- **A false fold is a bad record.** Let the keys of the middle systems differ, and let a node of the registered tree pass, with a true accumulated claim and a false
claim among those that enter its fold. Then the calls of the fold hold a collision or a miss. This covers each false
fold of the tree game. -/
def FoldsShown : Prop := ∀ F J f b, Apart F.names → ∀ h o (n : (shape f).Node), let r := run F J f b h o
  let bad := ∀ more, (foldGame F.names f.entries).Miss (asked limbs (nodeFold f.entries n ++ more))
  ((shape f).rel n → (shape f).tied r n → (shape f).accTrue n →
    (∃ e ∈ entering f.entries n, ¬ (parts f.entries).holds e) → bad) ∧
  ∀ j k, FalseFold (shape f) j ⟨r, n, k⟩ → bad

/-- **The bad event under an ideal hash,** for a program with `q` calls in superposition in `d` layers and `n` classical calls. -/
def IdealFolds : Prop := ∀ keys tables, Apart keys → ∀ (Mem : Type) [Fintype Mem] [Fintype (Cell sorts)] [Fintype sorts.Val] k
    (A : Prog (Cell sorts) sorts.Val Mem k) ψ (q d n : ℕ), A.Caps q d n → mass ψ = 1 →
  (q = 0 → A.prob ψ (foldGame keys tables).Miss ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
    ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ (foldGame keys tables).Miss ≤ yBound InnerGame.nums q d n (n / 2 ^ 218) a e ^ 2

end Aggregate.Tree
