import Stateless.Steps.Statement.Completes
/-! # A party reads only what it holds

The code of `Steps.Statement.Party` gets all four pieces, all tag keys and the values under every stored key through its hook. The
bounds of `Steps.Statement.Game` speak of a threshold only if each party can run this code from its own share, and if this share
is what the game gives the corrupt party. Otherwise a scheme in which each honest party reads the whole key would meet them too.
`ReadsHeld` states the first and `Playable` the second. `MasksOwn` and `LabelsOwn` are the bounds with each term for the masks at the masks' own
distribution (252 and 18 values). Their right sides equal those of `Steps.Unique65` and `Steps.UniqueLabels65` as numbers (`Listed.bound_eq`).
They name other solvers and another problem. -/
noncomputable section
namespace Stateless.Held
open Classical Function Common Stateless.Steps
open Stateless.Sessions (TagKey KeyPiece Pieces Poly Tag Named keyTags)

/-- Two dealings give party `i` the same share: the pieces `j ≠ i` of the key and of each item, the tag keys from the seeds
`j ≠ i`, and the key tags that `i` stores for each other verifier. -/
def SameShare (i : Party) (key key' : Party → KeyPiece) (F F' : Pieces) (κ κ' : Party → Party → TagKey) : Prop :=
  (∀ j ≠ i, key j = key' j ∧ κ j = κ' j ∧ ∀ l ν, (F l ν).1 j = (F' l ν).1 j ∧ ∀ a, (F l ν).2 a j = (F' l ν).2 a j) ∧
    ∀ W ≠ i, keyTags (κ i W) (key W) = keyTags (κ' i W) (key' W)
/-- The answer of a party to a request: its start, and then its rounds, as `Steps.host` and `Steps.answer` run them (by reading). -/
def reply {P : Setup} {Q Memo : Type} {R : Q → Type} (h : Hook P Q R Memo) (A : Mat) (l : Dig) (rq : Request P) :
    OptionT (Prog Q R) (Reply P) := do
  let (y, g) ← start h l rq
  rounds h A l rq y g
/-- **A party reads its share alone.** On each request, the program of the party is the same under two dealings that give it the
same share, and under two families of stored keys that agree on the keys that it holds. -/
def ReadsHeld : Prop := ∀ (P : Setup) (Z : Type) (V : Z → Type) (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party)
    (held : Steps.Held P) (key key' : Party → KeyPiece) (F F' : Pieces) (κ κ' : Party → Party → TagKey)
    (d d' : (x : Draw P) → Prog (Z ⊕ Own P) (Two V (Own.Reply P)) (Draw.Reply P x)) (rq : Request P),
  SameShare rq.party key key' F F' κ κ' → (∀ x, (x.key P).HeldBy rq.party → d x = d' x) →
  let l := Sessions.label (muOf H pk rq.sess.S.msg)
  reply { Hook.real H A pk t J held key F κ with draw := d } A l rq =
    reply { Hook.real H A pk t J held key' F' κ' with draw := d' } A l rq
/-- The hook that the forger builds from what the game gives it: the values that it named, with 0 for piece `J`, the values
under the keys of `J`, and the key tags `U`. A tag key `(0, U W, 0)` has the key tags `U W` on each piece. -/
def ownHook {P : Setup} {Z : Type} {V : Z → Type} (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party) (n : Named)
    (held : Steps.Held P) (U : Party → Poly → Fin 256 → Tag) : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Unit :=
  { Hook.real H A pk t J held (update n.key J 0) (blank J n) (update n.tagKey J fun W => (0, U W, 0)) with
    draw := fun x => pure (held x) }
/-- **The corrupt party can follow the steps.** With the key, the pieces and the tag keys of `Steps.gameOn`, the program of party `J` on a
request is that of `ownHook`, which gets neither piece `J` of the key or of an item nor the tag keys under which `J` proves, apart from
the key tags that the game gives the forger. -/
def Playable : Prop := ∀ (P : Setup) (Z : Type) (V : Z → Type) (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party)
    (n : Named) (held : Steps.Held P) (k : KeyPiece)
    (own : Dig → Sessions.Index → Nunatak.NoncePiece × (Sessions.Index → AttemptPiece)) (τ : Party → TagKey) (rq : Request P),
  rq.party = J →
  let key := update n.key J k
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J τ
  let l := Sessions.label (muOf H pk rq.sess.S.msg)
  reply (Hook.real (Z := Z) (V := V) H A pk t J held key F κ) A l rq =
    reply (ownHook H A pk t J n held fun W => keyTags (κ J W) (key W)) A l rq

/-- `Steps.Unique65`, with four terms of decision MLWE at the masks' own distribution for each attempt. -/
def MasksOwn : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (game H expandA J N B) ≤
    Listed.bound H expandA J N (Sessions.toListed H J (toSessions H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
/-- `Steps.UniqueLabels65`, likewise. -/
def LabelsOwn : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (m c n L : ℕ) (B : Forger P),
  B.Within c n → 6 ≤ L →
  (World.plain H expandA).Pr (gameOn (fun o => o.valid ∧ o.new ∧ o.labels ≤ m) H expandA J B) ≤
    Listed.bound H expandA J (2 ^ 20 * m) (Sessions.toListed H J (toSessions H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
end Stateless.Held
