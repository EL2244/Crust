import Refine.Pingo.Statement.Fold
import Refine.Pingo.Statement.Seeds
import Rust.Pingo.Funs
import Pingo.Squares.Statement.Entries
/-! # The relation, the locks and the bits of masks -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Shared)
open Coin (Row)

/-- The value of a distribution that has one. -/
def sure {α : Type} [Nonempty α] (p : PMF α) : α := Classical.epsilon fun a => p = pure a
instance : Nonempty Entry := ⟨.inl .u⟩
/-- Values of the entries in the order of a proof. -/
def order {R : Type} (x : Entry → R) : List R := (List.range 311).map (x ∘ Function.invFun Entry.index)
instance : Nonempty (Folding.Shown F 9) := ⟨⟨0, 0, 0⟩⟩
instance : Nonempty (Folding.Coins (shape 0) F) := ⟨⟨0, 0, 0, 0⟩⟩

/-- The model's folding of the claim on the values s, under the masks μ, with the coins of the oracle. -/
def folding (r : Row) (P : Relation.Public) (nm : Bytes) (s : Shared F) (masked : List ℤ) (μ : List F) : List F :=
  let a := folds 0 (.first ⟨nm, P.sent.val, masked⟩)
  let g := Folding.claimOf r P s μ[18]! a.2
  let t := sure (Common.fixed (folds 0) (Prod.fst <$> (Folding.fold 9 g.X g.Y (pairs μ)).serve (Folding.chain (S := shape 0)) (0, a.1)))
  listed t.v t.x
/-- The model's point of the check value of a proof that sends v, on the points s and μ. -/
def checkPoint (r : Row) (P : Relation.Public) (nm : Bytes) (s : Shared F) (masked : List ℤ) (v μ : List F) : F :=
  let c := sure (Common.fixed (folds 0) (Folding.coins ⟨⟨nm, P.sent.val, masked⟩, pairs v, v[18]!⟩))
  Folding.point 9 (pairs v) c.s v[18]! c.γ (pairs μ) (Folding.claimOf r P s μ[18]! c.w)

/-- st holds the name and the public values of a proof, with a challenge in {-1, 0, 1} and a matrix below 2^25 in size. -/
def IsPublic (st : relation.Statement) (nm : Bytes) (P : Relation.Public) : Prop :=
  bytes st.name.val = nm ∧ Short st.name ∧ IntsAre st.c.val P.c ∧ (∀ k, |P.c k| ≤ 1) ∧
  ints st.rotation.val = (List.ofFn fun i => List.ofFn (P.matrix i)).flatten ∧ (∀ i j, |P.matrix i j| < 2 ^ 25) ∧
  st.shift.val = P.shift ∧ st.sent.val = P.sent.val
/-- w holds the secrets x, in the ranges of the draws. -/
def IsSecret (w : relation.Witness) (x : Squares.Secrets) (P : Relation.Public) : Prop :=
  IntsAre w.a.val x.a ∧ w.u.val = x.u ∧ w.shell.val = x.shell P ∧ w.radius.val = x.radius ∧ IntsAre w.kappa.val x.kappa ∧
  w.score.val = x.n ∧ (nats w.sums.val).map Nat.cast = List.ofFn x.sums ∧
  (∀ t, |x.a t| ≤ 2 ^ 14) ∧ (∀ t, |x.kappa t| ≤ 2 ^ 18) ∧ |x.n| < 2 ^ 40

/-- On honest secrets, entries is the model's program Entries: it passes just where the model's test does, with its values. -/
def Fills : Prop := Words64 → ∀ d r st nm P w x, OnRow d r → IsPublic st nm P → IsSecret w x P → x.Honest r P →
  relation.entries d st w ⦃ v ok => (if ok then some (ints v.val) else none) = (x.entries r P).map fun s => order s.entry ⦄

/-- prove sends the model's folding, and point gives the model's point of the check value on any sent values. -/
def Proves : Prop := Words64 → ∀ d r st nm P (masked : Slice I128) (fold : Slice field.Fe) μ, OnRow d r → IsPublic st nm P →
  masked.length = 311 → Holds fold.val μ → μ.length = 19 →
  (∀ (s : Shared ℤ) (x : Slice I128) kappa sums, ints x.val = order s.entry → IntsAre kappa.val s.kappa →
    (nats sums.val).map Nat.cast = List.ofFn s.sums → relation.prove d st x kappa sums masked fold ⦃ y =>
      Holds y.val (folding r P nm (s.map Int.cast) (ints masked.val) μ) ⦄) ∧
  ∀ (s : Shared F) sent v (masks kappa : Slice field.Fe) m sums, (∀ x ∈ masked.val, |x.val| < 2 ^ 126) → Holds sent.val v →
    Holds masks.val m → m.length = 311 → (∀ e, s.entry e = ((ints masked.val)[e.index]! + e.centre : ℤ) - m[e.index]!) →
    Holds kappa.val (List.ofFn s.kappa) → Holds sums.val (List.ofFn s.sums) →
    relation.point d st masked sent masks fold kappa sums ⦃ y => Is y (checkPoint r P nm s (ints masked.val) v μ) ⦄

/-- locks gives the model's points of keys and blinds and the value of the own key, bit_sums the model's sums of bits, and
bit_points its points of them. -/
def Locks : Prop := Words64 → ∀ T f (π : Places T F) s j (g : Sets T f → ℕ) σ, Counts π → IsSeeds π s j g σ →
  (∀ (vw : Digest) (x : Slice Usize) (keepers : List (Fin T)), nats x.val = keepers.map (·.val) → keepers.Nodup →
    let key (m : ℕ) (U : Sets T f) := drawF (seeded "pingo/key" (σ U) (g U) (bytes vw.val)) (32 * m)
    let blind (m : ℕ) (U : Sets T f) := drawF (seeded "pingo/blind" (σ U) (g U) (bytes vw.val)) (32 * m)
    seeds.Seeds.locks s vw x ⦃ r => Holds r.keys.val (keepers.mapIdx fun m i => π.point (without i (key m)) j) ∧
      Holds r.blinds.val (keepers.mapIdx fun m _ => π.point (blind m) j) ∧
      r.own.map fe = (keepers.idxOf? j).map (fun m => value (without j (key m))) ∧ ∀ y ∈ r.own, Canon y ⦄) ∧
  ∀ x : Slice U8, x.length ≤ 95 → let bit (n : ℕ) (l : Fin 13) (U : Sets T f) := bitsOf (seeded "pingo/bit" (σ U) (g U) (bytes x.val)) (16 * n + l)
    (∀ active slot n : Usize, slot.val < active.val → active.val ≤ 17 → n.val ≤ 2 ^ 16 → seeds.Seeds.bit_sums s x active slot n ⦃ r =>
      r.val.map (nats ·.val) = (List.range n.val).map fun k => List.ofFn fun l => Coin.bitSum j (bit (k * active.val + slot.val) l) ⦄) ∧
    ∀ (y : Slice Usize) (actives : List (Fin T)) (k : Usize), nats y.val = actives.map (·.val) → 0 < actives.length → actives.length ≤ 17 →
      k.val < 2 ^ 16 → seeds.Seeds.bit_points s x y k ⦃ r => List.Forall₂ (fun a b => Holds a.val b) r.val (actives.mapIdx fun a i =>
        List.ofFn fun l => π.point (without i fun U => ((bit (k.val * actives.length + a) l U).toNat : F)) j) ⦄

/-- list is its hash, and view is the model's call on the content, the call and the proofs. -/
def Views : Prop := Words64 → ∀ (x : Digest) (l : Slice (alloc.vec.Vec U8)), (∀ v ∈ l.val, v.length < 2 ^ 56) →
  names.list x l ⦃ r => bytes r.val = digest cshake "pingo/list" (bytes x.val :: owned l.val) ⦄ ∧
  ∀ s : Slice U8, Short s → names.view x s l ⦃ vw γ => let a := folds l.length (.view (bytes x.val :: bytes s.val :: owned l.val))
    dig vw = a.1 ∧ Holds γ.val (List.ofFn a.2) ⦄

def Proving : Prop := Fills ∧ Proves ∧ Locks ∧ Views

end Refine.Pingo
