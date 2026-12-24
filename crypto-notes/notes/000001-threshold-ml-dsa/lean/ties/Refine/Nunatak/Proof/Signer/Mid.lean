import Refine.Nunatak.Statement.Signer
/-! # A signer inside a call -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)

@[simp] theorem val_pure {α : Type} (ans : Replies) (a : α) : val ans (pure a) = a := rfl
@[simp] theorem val_bind {α β : Type} (ans : Replies) (p : Ask gfField etaMac α) (f : α → Ask gfField etaMac β) :
    val ans (p >>= f) = val ans (f (val ans p)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _
@[simp] theorem val_map {α β : Type} (ans : Replies) (f : α → β) (p : Ask gfField etaMac α) :
    val ans (f <$> p) = f (val ans p) := val_bind ans p fun a => pure (f a)
@[simp] theorem val_ask (ans : Replies) (x) : val ans (ask' x) = ans x := rfl

/-- What the adder and the proofs read of a state: the halves of both signers, the coins and levels received, and the counts
of coins and levels sent. -/
@[ext] structure Seen where
  (mine theirs : List (Opening .commit)) (coins : List (gfField.E × gfField.E)) (levels : List (LevelVals gfField))
  (shown sent : ℕ)
def view (st : St) : Seen := ⟨halvesOf st true, halvesOf st false, coinsIn st, levelsIn st, coinsOut st, levelsOut st⟩
variable (S : Setup) (I : In) (P : Got) (st : St)
/-- The relation inside a call, without the link. -/
structure Core (x : nunatak.engine.Signer) : Prop where
  fixed : Fixed S I P x
  adding : Adding I P st x
  proving : Proving S I P st x
/-- The relation at each state with this view. -/
def CoreAt (v : Seen) (x : nunatak.engine.Signer) : Prop := ∀ st, view st = v → Core S I P st x
/-- The fields of the link and the tags stay. -/
def Kept (x x' : nunatak.engine.Signer) : Prop := x'.transcript = x.transcript ∧ x'.count_sent = x.count_sent ∧
  x'.count_got = x.count_got ∧ x'.swapped = x.swapped ∧ x'.ended = x.ended ∧ x'.peer_ended = x.peer_ended ∧
  x'.tags = x.tags ∧ x'.failed = x.failed
/-- A call that reads from place a of x ends as the reader r does on the bytes from there, at place a'. -/
def Follows {α β : Type} (r : Reader α) (x : Slice U8) (a : ℕ) (res : core.result.Result β Abort) (a' : ℕ)
    (Q : α → β → Prop) : Prop :=
  match r ((bytes x.val).drop a) with
  | .error e => res = .Err e
  | .ok (v, rest) => ∃ y, res = .Ok y ∧ a ≤ a' ∧ a' ≤ x.val.length ∧ rest = (bytes x.val).drop a' ∧ Q v y
/-- The words v are the halves hs of the openings from o. -/
def IsHalves (p : Plan) (o : ℕ) (v : List (alloc.vec.Vec U64)) (hs : List (Opening .commit)) : Prop :=
  v.length = hs.length ∧ ∀ i, ∀ w ∈ v[i]?, ∀ h ∈ hs[i]?, w.val.length = halfWords p (o + i) ∧
    (w.val.flatMap fun z => le 8 z.val) = halfBytes p (o + i) h
/-- The parts of the model's next body. -/
def nextHalves : List (Opening .commit) :=
  ((List.range I.total).filter fun o => mineN st ≤ o ∧ o ≤ theirsN st).foldl
    (fun acc o => acc ++ [I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o]) []
/-- The next coin of the other's proof, at a state that holds the halves of this body. -/
def nextCoin : Option (gfField.E × gfField.E) :=
  if theirsN st = I.total ∧ mineN st = I.total ∧ coinsOut st < 5 ∧ (coinsOut st = 0 ∨ coinsOut st ≤ (levelsIn st).length) then
    some (shown ((I.seedD I.sid).coins I.other) (.ofNat 5 (coinsOut st)), (otherFromPart P).2 (.ofNat 5 (coinsOut st)))
  else none
def nextLevel : Option (LevelVals gfField) :=
  if levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length then
    some (val S.ans (I.myLevel P st (.ofNat 5 (levelsOut st)))) else none
/-- The bytes of a coin and of a level in a body, with their flags. -/
def coinBytes (c : Option (gfField.E × gfField.E)) : Bytes := flag c.isSome ++ c.elim [] fun x => gfEnc x.1 ++ gfEnc x.2
def levelBytes (count : ℕ) (l : Option (LevelVals gfField)) : Bytes :=
  flag l.isSome ++ l.elim [] fun v => (List.range count).flatMap fun i => gfEnc (Check.Field.vals gfField v i)

end Refine.Nunatak.Engine.Exchange
