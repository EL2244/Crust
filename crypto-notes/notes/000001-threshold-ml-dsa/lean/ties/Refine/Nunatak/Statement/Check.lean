import Refine.Nunatak.Statement.Values
import Refine.Mldsa.Abs
import Nunatak.Engine.Statement.CheckField
import Rust.Nunatak.Funs.Proof
/-!
# The distributed proof of src/proof.rs

The crate's proof runs over any type that implements its trait Field, with a small ring of scalars (the trait's Base). A
Reading says what field E and small ring K such a type stands for, which values are well formed, and what the nodes, the bytes
of an element and a draw from a stream are. Laws says that each method of the trait but coin, weights, oracle_weights and point computes in E, and GfLaws states them for
GF(2^256). Under Laws, the prover and both verifiers compute the functions of Nunatak.Engine.Statement.Check: each
message of the prover is the bytes of its values at that level, and each verifier's final pair is pair₁ or pair₂. A level of the
crate, counted from 0, is the model's level of the same number, and the states after each level hold the model's vectors
(ProverAt, SideAt).

The prover shares the stream ST₁ with V₁, and draws V₁'s shares and u₀ from it in the order of the model's given₁, from the place
where the proof began. It shares a second stream with V₂ for v₀ alone. The weights are those that the trait gives for the first
coin, and the points are the values of the later coins.
-/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Result Common Rust Refine.Mldsa
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext shares₀ sharesL claimAt given₁ given₂ level
  pair₁ pair₂ test Fits)

/-! ## What an implementation of the trait stands for -/

/-- The field E and small ring K that a type F with scalars B stands for, on the well-formed values wf and swf. A draw from
place i of a stream gives an element and the place after it, where it ends. -/
structure Reading (F B : Type) where
  (E K : Type) [fld : Field E] [rng : CommRing K] (wf : F → Prop) (swf : B → Prop) (val : F → E) (small : B → K)
  (φ : K →+* E) (nd : ℕ → E) (size : ℕ) (enc : E → Bytes) (dec : Bytes → Option E)
  (drawOf : (ℕ → Fin 256) → ℕ → E × ℕ) (ends : (ℕ → Fin 256) → ℕ → Prop)
attribute [instance] Reading.fld Reading.rng
variable {F B : Type}
/-- Each method of the trait but coin, weights, oracle_weights and point computes in E, and the scalars in K, on well-formed values, and an ill-formed value counts as a node.
Copies are copies, and wiping returns. -/
structure Laws (fi : nunatak.field.Field F B) (R : Reading F B) : Prop where
  size : (∃ n : Usize, fi.BYTES = ok n ∧ n.val = R.size) ∧ 0 < R.size ∧ R.size ≤ 64
  inj : ∀ a b, R.wf a → R.wf b → R.val a = R.val b → a = b
  zero : fi.zero ⦃ x => R.wf x ∧ R.val x = 0 ⦄
  one : fi.one ⦃ x => R.wf x ∧ R.val x = 1 ⦄
  add : ∀ a b, R.wf a → R.wf b → fi.add a b ⦃ x => R.wf x ∧ R.val x = R.val a + R.val b ⦄
  sub : ∀ a b, R.wf a → R.wf b → fi.sub a b ⦃ x => R.wf x ∧ R.val x = R.val a - R.val b ⦄
  neg : ∀ a, R.wf a → fi.neg a ⦃ x => R.wf x ∧ R.val x = - R.val a ⦄
  mul : ∀ a b, R.wf a → R.wf b → fi.mul a b ⦃ x => R.wf x ∧ R.val x = R.val a * R.val b ⦄
  inv : ∀ a, R.wf a → fi.inv a ⦃ x => R.wf x ∧ R.val x = (R.val a)⁻¹ ⦄
  is_zero : ∀ a, R.wf a → fi.is_zero a ⦃ r => (r = true ↔ R.val a = 0) ⦄
  node : ∀ i : U32, i.val < 2 ^ 16 → fi.node i ⦃ x => R.wf x ∧ R.val x = R.nd i.val ⦄
  nodes : Set.InjOn R.nd (Set.Iio (2 ^ 16))
  is_node : ∀ a, R.wf a → fi.is_node a ⦃ r => (r = true ↔ IsNode R.nd (R.val a)) ⦄
  ill : ∀ a, ¬ R.wf a → fi.is_node a = ok true
  embed : ∀ b, R.swf b → fi.embed b ⦃ x => R.wf x ∧ R.val x = R.φ (R.small b) ⦄
  scale : ∀ a b, R.wf a → R.swf b → fi.scale a b ⦃ x => R.wf x ∧ R.val x = R.val a * R.φ (R.small b) ⦄
  draw : ∀ s f i, Gives s f i → R.ends f i →
    fi.draw s ⦃ x s' => R.wf x ∧ R.val x = (R.drawOf f i).1 ∧ Gives s' f (R.drawOf f i).2 ⦄
  to_bytes : ∀ a (out : Slice U8), R.wf a → out.val.length = R.size → fi.to_bytes a out ⦃ o => bytes o.val = R.enc (R.val a) ⦄
  from_bytes : ∀ x : Slice U8, x.val.length = R.size →
    fi.from_bytes x ⦃ r => r.map R.val = R.dec (bytes x.val) ∧ ∀ a ∈ r, R.wf a ⦄
  from_short : ∀ x : Slice U8, x.val.length ≠ R.size → fi.from_bytes x = ok none
  code : ∀ e, (R.enc e).length = R.size ∧ R.dec (R.enc e) = some e
  copy : (∀ a, fi.coremarkerCopyInst.cloneInst.clone a = ok a) ∧ ∀ b, fi.ScalarInst.coremarkerCopyInst.cloneInst.clone b = ok b
  wipe : fi.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default ⦃ _ => True ⦄ ∧
    ∀ b, fi.ScalarInst.zeroizeZeroizeInst.zeroize b ⦃ _ => True ⦄
  szero : fi.ScalarInst.zero ⦃ x => R.swf x ∧ R.small x = 0 ⦄
  sone : fi.ScalarInst.one ⦃ x => R.swf x ∧ R.small x = 1 ⦄
  sadd : ∀ a b, R.swf a → R.swf b → fi.ScalarInst.add a b ⦃ x => R.swf x ∧ R.small x = R.small a + R.small b ⦄
  ssub : ∀ a b, R.swf a → R.swf b → fi.ScalarInst.sub a b ⦃ x => R.swf x ∧ R.small x = R.small a - R.small b ⦄
  smul : ∀ a b, R.swf a → R.swf b → fi.ScalarInst.mul a b ⦃ x => R.swf x ∧ R.small x = R.small a * R.small b ⦄
  sis_zero : ∀ a, R.swf a → fi.ScalarInst.is_zero a ⦃ r => (r = true ↔ R.small a = 0) ⦄
  φ_inj : Function.Injective R.φ

/-! ## GF(2^256) -/

/-- The low bit of a byte. -/
def bitOf (b : U8) : ZMod 2 := (b.val : ZMod 2)
/-- GF(2^256) with bits as scalars: node i is the element whose bits are those of i, and 32 bytes name an element, low end
first. All values are well formed, and each draw reads 32 bytes. -/
def gfReading : Reading nunatak.field.Gf256 U8 where
  E := GF
  K := ZMod 2
  wf := fun _ => True
  swf := fun _ => True
  val := gf
  small := bitOf
  φ := ZMod.castHom (dvd_refl 2) GF
  nd := gfOf
  size := 32
  enc := fieldBytes
  dec := fun x => some (fieldAt x 0)
  drawOf := fun f i => (fieldAt (read f i 32) 0, i + 32)
  ends := fun _ _ => True
/-- **The field of the engine.** Gf256 meets the laws of the trait in GF(2^256), and coins, points and weights are the values
that hash.rs gives. -/
def GfLaws [nunatak.Ext] : Prop :=
  let fi := nunatak.field.Gf256.Insts.NunatakFieldFieldU8
  Laws fi gfReading ∧ (∀ s, fi.coin s = nunatak.hash.coin_words s) ∧ (∀ sid x, fi.point sid x = nunatak.hash.point_words sid x) ∧
  (∀ seed n v, nunatak.hash.weight_words seed n = ok v → fi.weights seed n = ok v) ∧
  ∀ sid d n v, nunatak.hash.oracle_words sid d n = ok v → fi.oracle_weights sid d n = ok v

/-! ## The model's values of a proof -/

variable (R : Reading F B)
/-- A table of scalars as the model's sequence, zero past its end. -/
def tab (l : List B) : ℕ → R.K := fun i => (l[i]?).elim 0 R.small
/-- A list of elements as a sequence, zero past its end. -/
def rd (l : List F) : ℕ → R.E := fun i => (l[i]?).elim 0 R.val
def Wf (l : List F) : Prop := ∀ x ∈ l, R.wf x
def SWf (l : List B) : Prop := ∀ x ∈ l, R.swf x
/-- The list holds the n values U 0 to U (n - 1). -/
def Held (l : List F) (n : ℕ) (U : ℕ → R.E) : Prop := l.length = n ∧ Wf R l ∧ ∀ i < n, rd R l i = U i
/-- The number of products of each relation of a shape. -/
def products (shape : nunatak.proof.Shape) : List ℕ := nats shape.products.val
/-- The place of a stream after p draws from place i. -/
def place (f : ℕ → Fin 256) (i : ℕ) : ℕ → ℕ
  | 0 => i
  | p + 1 => (R.drawOf f (place f i p)).2
/-- Draw p from place i. -/
def drawn (f : ℕ → Fin 256) (i p : ℕ) : R.E := (R.drawOf f (place R f i p)).1
/-- The first N draws from place i end. -/
def Plenty (f : ℕ → Fin 256) (i N : ℕ) : Prop := ∀ p : Fin N, R.ends f (place R f i p)
/-- The weights and the points of a proof, with u₀ and v₀ of the last level. -/
structure Coins where (w : ℕ → R.E) (pts : Fin 5 → R.E) (u0 v0 : R.E)
/-- The n weights that a first coin gives: the trait's weights of a seed, or its oracle_weights of a name and a digest. -/
def firstCoin (fi : nunatak.field.Field F B) (c : nunatak.proof.Coin F) (n : Usize) : Result (alloc.vec.Vec F) :=
  match c with
  | .Weights seed => fi.weights seed n
  | .Oracle sid d => fi.oracle_weights sid d n
  | .Point _ => fail .panic
/-- The coin of level k agrees with C where it has the kind that the level takes: a first coin gives the weights, and a point is
pts (k - 1). -/
def Agrees (fi : nunatak.field.Field F B) (C : Coins R) (relations : ℕ) (k : ℕ) (c : nunatak.proof.Coin F) : Prop :=
  match c with
  | .Point x => ∀ (_ : 1 ≤ k) (_ : k ≤ 5), R.wf x ∧ R.val x = C.pts ⟨k - 1, by omega⟩
  | _ => k = 0 → ∀ n : Usize, n.val = relations → firstCoin fi c n ⦃ v => Held R v.val relations C.w ⦄
/-- A coin that the level does not take: a point at level 0, a first coin after it, or a node. -/
def WrongCoin (k : ℕ) (c : nunatak.proof.Coin F) : Prop :=
  match c with
  | .Point x => k = 0 ∨ IsNode R.nd (R.val x)
  | _ => k ≠ 0
/-- The abort of a wrong coin: Malformed for a node as a point, Order for a coin of the wrong kind. -/
def wrongAbort (k : ℕ) (c : nunatak.proof.Coin F) : nunatak.Abort :=
  match c with
  | .Point _ => if k = 0 then .Order else .Malformed
  | _ => .Order

variable {R}
/-- The vector of V₁ (first, weighted, on u) or of V₂ (on v) at level k. -/
def vec (first : Bool) (pr : List ℕ) (t : List B) (C : Coins R) (k : ℕ) : (ℕ → R.E) × ℕ :=
  vecAt R.φ R.nd pr (if first then fun s => C.w (rel pr s) else fun _ => 1) (tab R t) C.pts k
/-- The widths of levels 1 to 4. -/
def widths (n : ℕ) : List ℕ := [width n 1, width n 2, width n 3, width n 4]
/-- A table of 16 lanes of n scalars, with each lane padded to stride. -/
def widened (t : ℕ → R.K) (n stride : ℕ) : ℕ → R.K := fun i => if i % stride < n then t (i / stride * n + i % stride) else 0
/-- The stride of the tables: whole blocks of level 1. -/
def stride (n : ℕ) : ℕ := width n 1 * blocks n (width n 1)
/-- A vector of the model padded for the blocks of width L: held in a list of whole blocks. -/
def Padded (l : List F) (U : (ℕ → R.E) × ℕ) (L : ℕ) : Prop := Held R l (L * blocks U.2 L) U.1
/-- Entry x of the basis of the lanes at z. -/
def lanesAt (z : R.E) : ℕ → R.E := fun x => lag R.nd 1 16 (x + 1) z
/-- Draws of the stream of P and V₁ before level k, u₀ among them. -/
def used (n k : ℕ) : ℕ := if k ≤ 4 then offset n k else offset n 4 + 1 + count n 4
/-- A lane has at most 2^24 slots and relations. -/
def Capped (pr : List ℕ) : Prop := pr.sum ≤ 2 ^ 24 ∧ pr.length ≤ 2 ^ 24
/-- The list holds the table t of 16 lanes of n scalars, each lane padded to the stride. -/
def Wide (l : List B) (t : List B) (n : ℕ) : Prop :=
  l.length = 16 * stride n ∧ SWf R l ∧ ∀ i < 16 * stride n, tab R l i = widened (tab R t) n (stride n) i

/-- The prover after k levels, on the tables u and v under C. After a refused coin it is ended, at 6. -/
def ProverAt (P : nunatak.proof.Prover F B) (pr : List ℕ) (u v : List B) (C : Coins R) (k : ℕ) : Prop :=
  let n := pr.sum
  nats P.products.val = pr ∧ nats P.blocks.val = widths n ∧ P.done.val = k ∧ Capped pr ∧ k ≤ 6 ∧
  (k ≤ 1 → Wide (R := R) P.u.val u n) ∧ (k ≤ 2 → Wide (R := R) P.v.val v n) ∧
  (1 ≤ k → k ≤ 5 → Held R P.omega.val pr.length C.w) ∧
  (k = 2 → Held R P.lanes.val 16 (lanesAt (C.pts 0)) ∧ Held R P.us.val (stride n) (vec true pr u C 1).1) ∧
  (k = 3 → Padded P.us.val (vec true pr u C 2) (width n 2) ∧ Padded P.vs.val (vec false pr v C 2) (width n 2)) ∧
  (k = 4 → Padded P.us.val (vec true pr u C 3) (width n 3) ∧ Padded P.vs.val (vec false pr v C 3) (width n 3)) ∧
  (k = 5 → Held R P.us.val (width n 4 + 1) (ext C.u0 (vec true pr u C 4).1) ∧
    Held R P.vs.val (width n 4 + 1) (ext C.v0 (vec false pr v C 4).1))
/-- The bytes of a level: its first count values, each in its bytes. -/
def message (n : ℕ) (vals : ℕ → R.E) (k : ℕ) : Bytes := (List.range (count n k)).flatMap fun p => R.enc (vals p)
/-- Value p of a message, or zero if its bytes name none. -/
def readVals (x : Bytes) : ℕ → R.E := fun p => (R.dec ((x.drop (R.size * p)).take R.size)).getD 0
/-- The message has the count of level k and each value is one. -/
def Readable (n k : ℕ) (x : Bytes) : Prop :=
  x.length = R.size * count n k ∧ ∀ p < count n k, R.dec ((x.drop (R.size * p)).take R.size) ≠ none

/-- A verifier after k levels closed: V₁ (first) on u and l₁, or V₂ on v and l₂, with its shares of the levels given by
given. -/
def SideAt (S : nunatak.proof.Side F B) (first : Bool) (pr : List ℕ) (t l : List B) (C : Coins R)
    (given : ℕ → ℕ → R.E) (k : ℕ) : Prop :=
  let n := pr.sum
  let cl (j : ℕ) := claimAt R.φ R.nd pr (tab R l) C.w given C.pts j
  nats S.products.val = pr ∧ S.slots.val = n ∧ S.weighted = first ∧ nats S.blocks.val = widths n ∧ S.done.val = k ∧
  Capped pr ∧ k ≤ 6 ∧ (k = 0 → S.linear.val = l ∧ l.length = 16 * pr.length ∧ SWf R l) ∧
  (k ≤ (if first then 1 else 2) → Wide (R := R) S.table.val t n) ∧
  (1 ≤ k → k ≤ 5 → Held R S.omega.val pr.length C.w) ∧
  (k = 1 → Held R S.shares.val 31 fun y => shares₀ R.φ pr (tab R l) C.w (given 0) (y + 1)) ∧
  (k = 2 → Held R S.lanes.val 16 (lanesAt (C.pts 0)) ∧ (first → Held R S.vector.val (stride n) (vec true pr t C 1).1)) ∧
  (2 ≤ k → k ≤ 4 → Held R S.shares.val (2 * width n (k - 1) - 1) fun y =>
      sharesL (width n (k - 1)) (cl (k - 1)) (given (k - 1)) (y + 1)) ∧
  (k = 3 → Padded S.vector.val (vec first pr t C 2) (width n 2)) ∧
  (k = 4 → Padded S.vector.val (vec first pr t C 3) (width n 3)) ∧
  (k = 5 → Held R S.vector.val (width n 4 + 1)
      (ext (if first then C.u0 else C.v0) (vec first pr t C 4).1) ∧
    Held R S.shares.val (2 * width n 4 + 1) fun y =>
      sharesL (width n 4) (cl 4) (given 4) y)

/-! ## The claims -/

variable (R)
/-- The prover's values of level k. -/
def levelVals (pr : List ℕ) (u v : List B) (C : Coins R) (st₁ : ℕ → R.E) (k : Fin 5) : ℕ → R.E :=
  level R.φ R.nd pr (tab R u) (tab R v) 0 0 C.w st₁ C.v0 C.pts k

/-- **The proof.** The levels of the prover, the verifiers and the test compute the model's functions, on every coin (a first coin at level 0 needs one
well-formed weight from the trait for each relation, as Agrees asks) and
every message, with the kinds of abort of src/proof.rs. Tables hold well-formed scalars. -/
structure Proves (fi : nunatak.field.Field F B) : Prop where
  plan : ∀ n : Usize, n.val ≤ 2 ^ 24 → nunatak.proof.plan n ⦃ l => nats l.val = widths n.val ⦄
  sent : ∀ n : Usize, n.val ≤ 2 ^ 24 → nunatak.proof.sent n ⦃ l => nats l.val = (List.range 5).map (count n.val) ⦄
  fits : ∀ n ≤ 2 ^ 24, Fits n
  accept : ∀ u v z1 z2, R.wf u → R.wf v → R.wf z1 → R.wf z2 → nunatak.proof.accept fi u v z1 z2 ⦃ r =>
    (r = .Ok () ↔ test (R.val u, R.val z1) (R.val v, R.val z2)) ∧
    (r ≠ .Ok () → r = .Err .Proof) ⦄
  prover_new : ∀ shape (u v : Slice B) (C : Coins R), Capped (products shape) → SWf R u.val → SWf R v.val →
    nunatak.proof.Prover.new fi shape u v ⦃ r => match r with
    | .Ok P => u.val.length = 16 * (products shape).sum ∧ v.val.length = 16 * (products shape).sum ∧
        ProverAt P (products shape) u.val v.val C 0
    | .Err e => e = .Malformed ∧ (u.val.length ≠ 16 * (products shape).sum ∨ v.val.length ≠ 16 * (products shape).sum) ⦄
  prover_level : ∀ P pr (u v : List B) (C : Coins R) (k : ℕ) c s₁ s₂ f₁ f₂ i₀ j₀,
    ProverAt P pr u v C k → Agrees R fi C pr.length k c → Plenty R f₁ i₀ (used pr.sum 5) → Plenty R f₂ j₀ 1 →
    Gives s₁ f₁ (place R f₁ i₀ (used pr.sum k)) → Gives s₂ f₂ (place R f₂ j₀ (if k = 5 then 1 else 0)) →
    C.u0 = drawn R f₁ i₀ (offset pr.sum 4) → C.v0 = drawn R f₂ j₀ 0 →
    nunatak.proof.Prover.level fi P c s₁ s₂ ⦃ r => match r.1 with
      | .Ok m => ∃ h : k < 5, ¬ WrongCoin R k c ∧ ProverAt r.2.1 pr u v C (k + 1) ∧
          bytes m.val = message pr.sum (levelVals R pr u v C (drawn R f₁ i₀) ⟨k, h⟩) k ∧
          Gives r.2.2.1 f₁ (place R f₁ i₀ (used pr.sum (k + 1))) ∧
          Gives r.2.2.2 f₂ (place R f₂ j₀ (if k + 1 = 5 then 1 else 0))
      | .Err e => 5 ≤ k ∧ e = .Order ∧ r.2 = (P, s₁, s₂) ∨
          k < 5 ∧ WrongCoin R k c ∧ e = wrongAbort k c ∧ ProverAt r.2.1 pr u v C 6 ∧ r.2.2 = (s₁, s₂) ⦄
  first_new : ∀ shape (u l : Slice B) (C : Coins R) given, Capped (products shape) → SWf R u.val → SWf R l.val →
    nunatak.proof.First.new fi shape u l ⦃ r => match r with
    | .Ok V => u.val.length = 16 * (products shape).sum ∧ SideAt V.side true (products shape) u.val l.val C given 0
    | .Err e => e = .Malformed ∧ (u.val.length ≠ 16 * (products shape).sum ∨ l.val.length ≠ 16 * (products shape).length) ⦄
  first_level : ∀ V pr (u l : List B) (C : Coins R) (k : ℕ) c s f i₀,
    SideAt V.side true pr u l C (given₁ pr.sum (drawn R f i₀)) k → Agrees R fi C pr.length k c →
    Plenty R f i₀ (used pr.sum 5) → Gives s f (place R f i₀ (used pr.sum k)) → C.u0 = drawn R f i₀ (offset pr.sum 4) →
    nunatak.proof.First.level fi V c s ⦃ r => match r.1 with
      | .Ok () => k < 5 ∧ ¬ WrongCoin R k c ∧
          SideAt r.2.1.side true pr u l C (given₁ pr.sum (drawn R f i₀)) (k + 1) ∧
          Gives r.2.2 f (place R f i₀ (used pr.sum (k + 1)))
      | .Err e => SideAt r.2.1.side true pr u l C (given₁ pr.sum (drawn R f i₀)) 6 ∧
          r.2.2 = s ∧ (5 ≤ k ∧ e = .Order ∨ k < 5 ∧ WrongCoin R k c ∧ e = wrongAbort k c) ⦄
  first_finish : ∀ V pr (u l : List B) (C : Coins R) f i₀ k ρ,
    SideAt V.side true pr u l C (given₁ pr.sum (drawn R f i₀)) k → R.wf ρ → R.val ρ = C.pts 4 →
    C.u0 = drawn R f i₀ (offset pr.sum 4) → nunatak.proof.First.finish fi V ρ ⦃ r => match r with
      | .Ok p => k = 5 ∧ ¬ IsNode R.nd (R.val ρ) ∧ R.wf p.1 ∧ R.wf p.2 ∧ (R.val p.1, R.val p.2) =
          pair₁ R.φ R.nd pr (tab R u) (tab R l) C.w (drawn R f i₀) C.pts
      | .Err e => k ≠ 5 ∧ e = .Order ∨ k = 5 ∧ e = .Malformed ∧ IsNode R.nd (R.val ρ) ⦄
  second_new : ∀ shape (v l : Slice B) (C : Coins R) given, Capped (products shape) → SWf R v.val → SWf R l.val →
    nunatak.proof.Second.new fi shape v l ⦃ r => match r with
    | .Ok V => v.val.length = 16 * (products shape).sum ∧ SideAt V.side false (products shape) v.val l.val C given 0
    | .Err e => e = .Malformed ∧ (v.val.length ≠ 16 * (products shape).sum ∨ l.val.length ≠ 16 * (products shape).length) ⦄
  /-- V₂ reads the prover's message of a level before its coin: its values in order, each in its bytes. -/
  second_level : ∀ V pr (v l : List B) (C : Coins R) (msgs : Fin 5 → ℕ → R.E) (k : ℕ) c (x : Slice U8) s f j₀,
    SideAt V.side false pr v l C (given₂ pr.sum msgs) k → Agrees R fi C pr.length k c →
    Plenty R f j₀ 1 → Gives s f (place R f j₀ (if k = 5 then 1 else 0)) → C.v0 = drawn R f j₀ 0 →
    nunatak.proof.Second.level fi V c x s ⦃ r => match r.1 with
      | .Ok () => ∃ h : k < 5, ¬ WrongCoin R k c ∧ Readable (R := R) pr.sum k (bytes x.val) ∧
          SideAt r.2.1.side false pr v l C
            (given₂ pr.sum (Function.update msgs ⟨k, h⟩ (readVals (R := R) (bytes x.val))))
            (k + 1) ∧
          Gives r.2.2 f (place R f j₀ (if k + 1 = 5 then 1 else 0))
      | .Err e => SideAt r.2.1.side false pr v l C (given₂ pr.sum msgs) 6 ∧ r.2.2 = s ∧
          (5 ≤ k ∧ e = .Order ∨ k < 5 ∧ ¬ Readable (R := R) pr.sum k (bytes x.val) ∧ e = .Malformed ∨
            k < 5 ∧ Readable (R := R) pr.sum k (bytes x.val) ∧ WrongCoin R k c ∧ e = wrongAbort k c) ⦄
  second_finish : ∀ V pr (v l : List B) (C : Coins R) (msgs : Fin 5 → ℕ → R.E) k ρ,
    SideAt V.side false pr v l C (given₂ pr.sum msgs) k → R.wf ρ → R.val ρ = C.pts 4 →
    nunatak.proof.Second.finish fi V ρ ⦃ r => match r with
      | .Ok p => k = 5 ∧ ¬ IsNode R.nd (R.val ρ) ∧ R.wf p.1 ∧ R.wf p.2 ∧ (R.val p.1, R.val p.2) =
          pair₂ R.φ R.nd pr (tab R v) (tab R l) C.w msgs C.v0 C.pts
      | .Err e => k ≠ 5 ∧ e = .Order ∨ k = 5 ∧ e = .Malformed ∧ IsNode R.nd (R.val ρ) ⦄
  /-- A role that has run its five levels, or has ended, refuses each further level, on any coin, message and streams. -/
  prover_ended : ∀ P pr (u v : List B) (C : Coins R) k c s₁ s₂, ProverAt P pr u v C k → 5 ≤ k →
    nunatak.proof.Prover.level fi P c s₁ s₂ = ok (.Err .Order, P, s₁, s₂)
  side_ended : ∀ S first pr (t l : List B) (C : Coins R) given k c (x : Slice U8) s, SideAt S first pr t l C given k → 5 ≤ k →
    nunatak.proof.First.level fi ⟨S⟩ c s = ok (.Err .Order, ⟨{ S with done := 6#usize }⟩, s) ∧
    nunatak.proof.Second.level fi ⟨S⟩ c x s = ok (.Err .Order, ⟨{ S with done := 6#usize }⟩, s)
  /-- A point that is_node refuses, well formed or not, ends the role. -/
  prover_refuses : ∀ P pr (u v : List B) (C : Coins R) k ρ s₁ s₂, ProverAt P pr u v C k → 1 ≤ k → k < 5 →
    fi.is_node ρ = ok true →
    nunatak.proof.Prover.level fi P (.Point ρ) s₁ s₂ = ok (.Err .Malformed, { P with done := 6#usize }, s₁, s₂)
  side_refuses : ∀ S first pr (t l : List B) (C : Coins R) given k ρ (x : Slice U8) s, SideAt S first pr t l C given k →
    fi.is_node ρ = ok true → (1 ≤ k → k < 5 →
      nunatak.proof.First.level fi ⟨S⟩ (.Point ρ) s = ok (.Err .Malformed, ⟨{ S with done := 6#usize }⟩, s) ∧
      nunatak.proof.Second.level fi ⟨S⟩ (.Point ρ) x s = ok (.Err .Malformed, ⟨{ S with done := 6#usize }⟩, s)) ∧
    (k = 5 → nunatak.proof.First.finish fi ⟨S⟩ ρ = ok (.Err .Malformed) ∧
      nunatak.proof.Second.finish fi ⟨S⟩ ρ = ok (.Err .Malformed))
  /-- A verifier refuses to finish off its turn, on any point. -/
  finish_early : ∀ S first pr (t l : List B) (C : Coins R) given k ρ, SideAt S first pr t l C given k → k ≠ 5 →
    nunatak.proof.First.finish fi ⟨S⟩ ρ = ok (.Err .Order) ∧ nunatak.proof.Second.finish fi ⟨S⟩ ρ = ok (.Err .Order)
/-- **The check.** Under the laws of the trait, the proof computes the model's functions. -/
def Checks : Prop := ∀ {F B : Type} (fi : nunatak.field.Field F B) (R : Reading F B), Laws fi R → Proves R fi

end Refine.Nunatak.Check
