import MoulinMajority.Sealed.Identify.Tight
import MoulinMajority.Sealed.Identify.Proof.Clash
import MoulinMajority.Sealed.Proof.GuardTop
/-! # The steps of the search for a false sum -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α : Type} {D : Form G V}

abbrev Traces (G : Setup) := List (Hashed G × Dig)
abbrev Entry (G : Setup) := Label × Dig × Finset (Party G) × Party G × Mark
def heard (L : Traces G) : Heard G := L.map fun x => (.inl x.1, x.2)
def sums (R : List (Read G)) : List (Entry G) := R.filterMap fun | .sum l v s i y => some (l, v, s, i, y) | _ => none
/-- The log names the node of v and gives its set s. -/
def Named (H : Heard G) (l : Label) (v : Dig) (s : Finset (Party G)) : Prop :=
  (l = .view ∧ ∃ t nonces rid first p, Chain H t nonces rid first p v ∧ s = taggers t (p.length + 1)) ∨
  (l = .failed ∧ ∃ t nonces, (.inl (.rid t nonces), v) ∈ H ∧ s = t.parties)
/-- An entry that the last step can test. -/
def Fair (L : Traces G) (E : List (Entry G)) (e : Entry G) : Prop := e.2.2.2.1 ∈ e.2.2.1 \ G.corrupt ∧ #e.2.2.1 ≤ 128 ∧ Named (heard L) e.1 e.2.1 e.2.2.1 ∧
  (∃ j ∈ e.2.2.1.erase e.2.2.2.1, j ∉ G.corrupt) ∧ ∀ j ∈ e.2.2.1 \ G.corrupt, ∃ y, (e.1, e.2.1, e.2.2.1, j, y) ∈ E
def wish (i : Party G) (x : Want G) : Served G x.Ans := .ask (.want i x) .ret
/-- The tag from j for i: from the seal of an honest party, or under the key of a corrupt one. -/
def tagOf (Z : List (Entry G × Closed)) (e : Entry G) (j : Party G) : Served G Mark := let (l, v, s, i, _) := e
  if j ∈ G.corrupt then .ask (.key (pairOf i j)) fun k => wish i (.pub (.keyed k (.mark l j i v)))
  else pure (((Z.find? fun z => z.1.1 = l ∧ z.1.2.1 = v ∧ z.1.2.2.1 = s ∧ z.1.2.2.2.1 = j).bind fun z => ((others s j).zip z.2.1).lookup i).getD 0)
/-- The sum of the entry is false and opens what its party seals for no bytes. -/
def opens (Z : List (Entry G × Closed)) (z : Entry G × Closed) : Served G Bool := do
  let u ← (others z.1.2.2.1 z.1.2.2.2.1).mapM (tagOf Z z.1)
  let x ← wish z.1.2.2.2.1 (.pub (.cover z.1.1 z.1.2.2.2.2 z.1.2.1 z.1.2.2.2.1))
  pure (decide (z.1.2.2.2.2 ≠ total u ∧ List.ofFn (first48 x) = z.2.2.2))
/-- The last step. If all entries are fair and the log of hashes is true, each party seals no bytes once more, and some false sum opens. -/
def tested (R : List (Read G)) (L : Traces G) : Served G Bool := let E := sums R
  match E with
  | [] => pure false
  | e :: _ => if ∀ e ∈ E, Fair L E e then do
      let y ← L.mapM fun x => wish e.2.2.2.1 (.hash x.1)
      if y = L.map (·.2) then do
        let Z ← E.mapM fun e => (e, ·) <$> wish e.2.2.2.1 (.close e.1 e.2.1 e.2.2.1 false [])
        (·.any id) <$> Z.mapM (opens Z)
      else pure false
    else pure false
abbrev Out (G : Setup) (α : Type) := (α × List (Read G)) × Traces G
/-- The machines around an adversary, with this last step. -/
def testing (D : Form G V) : Common.Layer (Start D) (Threshold.Move.Reply (S := layered D)) (Out G α) Unit (Svc.Ans (G := G)) Bool where
  σ := Seats D
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (opening' D)
  host x s := alone (moving' x s)
  last y _ := alone (tested y.1.2 y.2)

/-! ## One tag of each sum follows from the sum -/
/-- The least honest party of S but i. -/
def pivot (S : Finset (Party G)) (i : Party G) : Option (Party G) := (others S i).find? (· ∉ G.corrupt)
/-- The tag from j for honest i among S. The cell of the tag from i for itself, which no step reads, holds the sum. -/
def tag (s : Mid G) (S : Finset (Party G)) (l : Label) (j i : Party G) (v : Dig) : Low G Mark :=
  if i ∉ G.corrupt ∧ pivot S i = some j then do
    let rest ← ((others S i).erase j).mapM fun k => s.mark l k i v
    pure (total ((← look (.mark l i i v)) :: rest))
  else s.mark l j i v
def pivoted : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .want i (.close l v S last m), s => if ¬ s.Agrees l v S then pure (([], [], []), s) else do
      let give ← (others S i).mapM fun j => tag s S l i j v
      let due ← (others S i).mapM fun j => tag s S l j i v
      let hashes ← if last then ((others S i).zip due).mapM fun y => look (.base (.markHash v y.1 i y.2)) else pure []
      let pad ← look (.base (.cover l (total due) v i))
      pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), if s.Gave l v i then s else { s with formed := ((l, v, i), S) :: s.formed })
  | .want i (.due v S y), s => if s.formed.lookup (.view, v, i) ≠ some S then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => tag s S .view j i v
  | .want i (.expects v j y), s => match s.formed.lookup (.view, v, i) with
    | some S => if j ∈ S.erase i then (fun w => (decide (y = w), s)) <$> tag s S .view j i v else pure (false, s)
    | none => pure (false, s)
  | x, s => mid true false x s
def turned (G : Setup) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) ((fun K => ((), { keys := K })) <$> sample (unif (Keys G))) pivoted fun b s => pure (b && decide s.Apart)

/-! ## The steps -/
/-- The log drops out. -/
def Drops : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n z, Prod.fst <$> B.traced dec n z = B.joined dec n z
/-- At each table the log of hashes is true and each entry is fair. -/
def Certified : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n (o : Table G), G.Ok →
  ∀ y ∈ (fixed o ((model D).play G.corrupt (B.traced dec n))).support,
    (∀ x ∈ y.1.2, x.2 = o (.inr (.hash x.1))) ∧ ∀ e ∈ sums y.1.1.2, Fair y.1.2 (sums y.1.1.2) e
/-- What the last step needs of an adversary. -/
structure Fits (A : Threshold.Adversary (layered D) (Out G α)) (M : ℕ) : Prop where
  (sends : Common.Sends Threshold.Move.isOracle A M) (short : ∀ z, Leaves (·.2.length ≤ M) (A z))
  tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => y.1.2.length ≤ k
/-- A clash of sums passes the last step. -/
def Enters : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) (Out G α)),
  (∀ o : Table G, ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, (∀ x ∈ y.1.2, x.2 = o (.inr (.hash x.1))) ∧ ∀ e ∈ sums y.1.1.2, Fair y.1.2 (sums y.1.1.2) e) →
  (Game.on (Oracle.law G) (start' D) (model D).answer fun y g => anyOf (Read.test false fun i => (g.state i).1.2.1) y.1.2).chance A ≤
    (keyed G).chance ((testing D).run A)
/-- Counts and gains. -/
def Tamed : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) (Out G α)) M (v : Gains), G.Ok → Fits A M →
  Tame ((testing D).run A) (widened G M) ∧ (v.Bounds Threshold.Move.isOracle A → v.Bounds Svc.marked ((testing D).run A))
/-- With no collision the guard never acts. -/
def Guards : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) (Out G α)),
  (logged G).chance ((testing D).run A) ≤ (guarded G).chance ((testing D).run A)
/-- One tag of each sum may follow from a uniform sum. -/
def Turns : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))), Law.Calls (fun | .want i _ => i ∈ G.corrupt | _ => false) (B ()) 0 →
  (guarded G).chance B ≤ (turned G).chance B
/-- Then a false sum that opens is a point that meets its target. -/
def Seeks : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) (Out G α)) M (v : Gains), G.Ok → Fits A M →
  v.Bounds Threshold.Move.isOracle A → (turned G).chance ((testing D).run A) ≤ sought v G M
end MoulinMajority.Sealed.Identify.Seek
