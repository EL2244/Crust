import Refine.Pingo.Statement.Rows
import Refine.Glaze.Statement.Parts.Rotation
import Pingo.Scores.Statement.Fixed
import Fips204.Statement.Model
/-! # The draws of an attempt

fix, draw and build compute the model's integer programs Fix, Latent and Nonce on the words of their streams. No claim here gives
the law of a value. The model draws words and tries anew, and the code reads them from streams, the tries of the rounding
in the order of a queue. The reading of a rotation stands in Statement.Steering, and group and shape in Statement.Store: the claims take
their results as premises (IsRotation, IsShape, IsGroup), and the centres are the model's for the inverse and phi that its program Shape gives. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
open Coin (Row)

/-! ## Fix -/

def longs (b : Bytes) (j : Fin 128) : ℤ := number ((b.drop (24 * j)).take 24)
def pointOf (b : Bytes) : ℤ × ℤ := ((number (b.take 14) % 2 ^ 105 : ℕ) - 2 ^ 104, (number (b.drop 14) % 2 ^ 105 : ℕ) - 2 ^ 104)
def InRing (p : ℤ × ℤ) : Prop := 2 ^ 204 + 2 ^ 106 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 208 - 2 ^ 106
def hatOf (v : Fin 128 → ℤ) (p : Fin 129 → ℤ × ℤ) : Fin 257 → ℤ := Squares.Words.hat
  ⟨Fin.cons 0 (Fin.snoc (α := fun _ => ℤ) (v ∘ Tuple.sort v) (2 ^ 192)), fun j => (p j).1, fun j => (p j).2, 0, 0, 0, 0, 0, 0, 0⟩
/-- The direction: 128 values, again while all lie below 2^191, then 129 points, each again until it lies in the ring. -/
def directionAt (f : Flow) (i : ℕ) : Option ((Fin 257 → ℤ) × ℕ) := do
  let v ← firstKept 3072 (fun b => if ∃ j, 2 ^ 191 ≤ longs b j then some (longs b) else none) f i
  let p ← draws (firstKept 28 (fun b => if InRing (pointOf b) then some (pointOf b) else none) f) 129 v.2
  pure (hatOf v.1 fun j => p.1[j.val]!, p.2)
/-- The direction, its rounding by four bytes for each entry, and u. -/
def fixAt (f : Flow) (i : ℕ) : Option (((Fin 257 → ℤ) × (Fin 257 → ℤ) × ℕ) × ℕ) := (directionAt f i).map fun h =>
  ((h.1, Squares.rounded h.1 fun t => .ofNat _ (number (read f (h.2 + 4 * t) 4)), number (read f (h.2 + 1028) 4)), h.2 + 1032)
def IsFixed (x : latent.Fixed) (y : (Fin 257 → ℤ) × (Fin 257 → ℤ) × ℕ) : Prop :=
  IntsAre x.direction.val y.1 ∧ IntsAre x.a.val y.2.1 ∧ x.u.val = y.2.2
/-- sort sorts 128 numbers of three words. -/
def Sorts : Prop := let long (x : Std.Array U64 3#usize) := Nat.ofDigits (2 ^ 64) (nats x.val)
  ∀ s, latent.direction.sort s ⦃ r => (r.val.map long).Pairwise (· ≤ ·) ∧ (r.val.map long).Perm (s.val.map long) ⦄

/-! ## Latent -/

/-- The radius of the first try of 16 and 15 bytes that is kept. -/
def radiusAt (l : ℕ) : Flow → ℕ → Option (ℤ × ℕ) := firstKept 31 fun b => let rad := Scores.proposed l (number (b.take 16))
  if number (b.drop 16) < Scores.threshold l rad then some rad else none
/-- The shell, the radius and the latent. -/
def latentAt (hat : Fin 257 → ℤ) (u shift : ℤ) (T : Vectors) (f : Flow) (i : ℕ) : Option ((ℕ × ℤ × (Fin 257 → ℤ)) × ℕ) :=
  let l := Scores.shell (Scores.rank u shift)
  (radiusAt l f i).map fun r => ((l, r.1, fun t => r.1 * T.turned hat t / 2 ^ 112), r.2)
def IsLatent (x : glaze.latent.Latent) (y : ℕ × ℤ × (Fin 257 → ℤ)) : Prop := x.shell.val = y.1 ∧ x.rho.val = y.2.1 ∧ IntsAre x.g.val y.2.2
/-- r holds the mirrors of the vectors T, which are long, with squared norms that sum to at most 2^20. -/
def IsRotation (r : latent.rotation.Rotation) (T : Vectors) : Prop := T.Long ∧ ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56 ∧
  IntsAre r.squares.val (fun t : Fin 257 => ∑ i, T.mirror t i ^ 2) ∧ 33153 ≤ r.vectors.length ∧
  ∀ t i : Fin 257, t ≤ i → (r.vectors.val[t.val * (515 - t.val) / 2 + (i.val - t.val)]!).val = T.mirror t i

/-! ## Nonce -/

/-- The scale, the scaled rest, the inverse of kappa and phi. -/
structure Shaped where
  (D : ℤ) (x : Fin 11 → Fin 256 → ℤ) (inv phi : Fin 128 → ℤ)
section
variable (r : Row) (S : Shaped) (g : Fin 257 → ℤ) (n : Nonce)
/-- The three lines of the model's centreOf. -/
def weighed (t : Fin 256) : ℤ := ∑ p : Bool, (∑ j with decide (5 ≤ j.val) = p,
  spin (adjoint (S.x j)) (fun e => n (finProdFinEquiv (j, e))) t) * 2 ^ 96 / (S.D * variance r p)
def pulled (t : Fin 256) : ℤ :=
  (spin (Relation.whole S.inv) (fun e => g e.castSucc) t * 2 ^ 16 - spin (Relation.whole S.phi) (weighed r S n) t) / 2 ^ 112
def centreBy (i : Fin (11 * 256)) : ℤ := n i * 2 ^ 64 + spin (S.x i.divNat) (pulled r S g n) i.modNat / (S.D * 2 ^ 16)
end
/-- Four streams on 64 secret bytes. -/
def lanes (l : String) (s : Bytes) (i : ℕ) : Flow := seeded l (s.take 32) i (s.drop 32)
def ofPair (x : Common.Pair) : Nonce := fun i => if h : i.val < 5 * 256 then x.1 ⟨i, h⟩ else x.2 ⟨i - 5 * 256, by omega⟩
/-- Rime's sampler at the variances of the row, on 320 blocks that the four streams give in turn. -/
def baseOf (r : Row) (s : Bytes) : Option Nonce :=
  (Rime.gaussianSample ((variance r false).toNat, 1) ((variance r true).toNat, 1)
    fun n => fix 136 (read (lanes "pingo/sample" s (n % 4)) (136 * (n / 4)) 136)).map ofPair
/-- The try of one turn in one lane, at the centre c: a value of the model's table, kept with the model's chance. -/
def tryAt (s : Bytes) (c : ℤ) (turn l : ℕ) : Option ℤ :=
  let w (k : ℕ) := number (read (lanes "pingo/round" s l) (136 * (turn / 5) + 8 * k) 8)
  let n := turn % 5
  let coin : ℕ := w (15 + n / 4) / 2 ^ (16 * (n % 4)) % 2 ^ 16 * 2 ^ 64 + w (3 * n + 2)
  (JointTest.table (.ofNat _ (w (3 * n) * 2 ^ 64 + w (3 * n + 1)))).bind fun y =>
    if (coin : ℝ) < 2 ^ 80 * Scores.keepOf c y then some ((c + 2 ^ 63) / 2 ^ 64 + y) else none
/-- The places wait in a line. Four take a try at a turn, and one that is not kept goes to the end. -/
structure Queue where
  (line : List ℕ) (pos turn : ℕ) (out : ℕ → ℤ)
def Queue.step (try' : ℕ → ℕ → ℕ → Option ℤ) (q : Queue) : Queue :=
  let now := ((q.line.drop q.pos).take 4).mapIdx fun l p => (p, try' p q.turn l)
  ⟨q.line ++ (now.filter (·.2.isNone)).map (·.1), q.pos + now.length, q.turn + 1,
    now.foldl (fun o x => x.2.elim o (Function.update o x.1)) q.out⟩
/-- The rounding of all centres, if the line is served within 2^56 turns. -/
def rounding (s : Bytes) (c : Nonce) : Option Nonce :=
  let q (n : ℕ) := (Queue.step fun p => tryAt s (if h : p < 11 * 256 then c ⟨p, h⟩ else 0))^[n] ⟨List.range 2816, 0, 0, 0⟩
  if h : ∃ n, n < 2 ^ 56 ∧ (q n).pos = (q n).line.length then some fun i => (q (Nat.find h)).out i else none
/-- The premise that each line is served so soon. A line of the code that grows without end fills its Vec and fails. -/
def Prompt : Prop := ∀ s c, s.length = 64 → (∀ i, |c i| < 2 ^ 110) → (rounding s c).isSome
/-- The nonce: a draw, its centres and their rounding, again while a coefficient of the image is q - 1. -/
def nonceAt (r : Row) (S : Shaped) (A : Common.Mat) (g : Fin 257 → ℤ) (f : Flow) : ℕ → Option (Nonce × ℕ) :=
  retry (fun i => do
    let n ← firstKept 64 (baseOf r) f i
    pure (← rounding (read f n.2 64) (centreBy r S g n.1), n.2 + 64)) fun y => (JointTest.images A).image y ∈ (JointTest.images A).good
/-- Eleven polynomials as a vector of the model. -/
def joined {ty} (v : List (Std.Array (IScalar ty) 256#usize)) : Nonce := fun i => ((v[i.val / 256]!).val[i.val % 256]!).val
/-- The range of the sampler. -/
def InRange (r : Row) (n : Nonce) : Prop := ∀ i, |n i| ≤ Rime.Lemmas.Sampler.bound (variance r (decide (5 * 256 ≤ i.val))).toNat 1
/-- s holds S in the ranges of the products, and on latents of norm below 2^85 and draws in the range of the sampler the pull and its
products stay short. -/
structure IsShape (s : shape.Shape) (r : Row) (S : Shaped) : Prop where
  holds : s.scale.val = S.D ∧ s.rest.length = 11 ∧ (∀ j : Fin 11, IntsAre (s.rest.val[j.val]!).val (S.x j)) ∧
    IntsAre s.inverse.val (Relation.whole S.inv) ∧ IntsAre s.phi.val (Relation.whole S.phi)
  small : 2 ^ 10 ≤ S.D ∧ S.D ≤ 2 ^ 26 ∧ (∀ j t, |S.x j t| < 2 ^ 29 ∧ |S.x j t| ≤ 2 ^ 11 * S.D) ∧ ∀ t, |S.inv t| ≤ 2 ^ 116 ∧ |S.phi t| ≤ 2 ^ 116
  short : ∀ g n, ∑ t : Fin 257, g t ^ 2 < 2 ^ 170 → InRange r n → ∀ t,
    |pulled r S g n t| < 2 ^ 100 ∧ ∀ j, |spin (S.x j) (pulled r S g n) t| < 2 ^ 126
/-- The samplers of a group are those of its row, and its public part holds the matrix A. -/
def IsGroup (g : key.Group) (A : Vector (Vector Fips204.Rq 5) 6) : Prop :=
  nonce.Samplers.new g.d.row = .ok g.samplers ∧ g.public.format = params.FORMAT ∧ Mldsa.IsMatrix g.public.a A

/-! ## Claims -/

/-- These functions are the model's. -/
def AsPrinted : Prop :=
  Scores.hatLaw = (do
    let v ← Common.given (Common.each 128 fun _ => Scores.bits 192) fun v => ∃ j, 2 ^ 191 ≤ v j
    let p ← Common.each 129 fun _ => Common.given (do pure ((← Scores.bits 105) - 2 ^ 104, (← Scores.bits 105) - 2 ^ 104) : PMF (ℤ × ℤ)) InRing
    pure (hatOf v p)) ∧
  (∀ r, Scores.sampled r = (Common.given ((Common.unif Rime.Strings).map
    (Rime.gaussianSample ((variance r false).toNat, 1) ((variance r true).toNat, 1))) (·.isSome)).map fun x => ofPair (x.getD 0)) ∧
  (∀ c : ℤ, ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ = (c + 2 ^ 63) / 2 ^ 64) ∧
  ∀ r D x κ, Scores.centreOf r D x κ = centreBy r ⟨D, x, Scores.inv κ, Scores.phi r D x κ⟩

/-- fix computes Fix on each stream, with no panic, and its direction has about the norm 2^80. -/
def Fixes : Prop := ∀ [Ext], Words64 → ∀ d f i, Gives d f i → Runs (latent.fix d) (fixAt f i) fun x y =>
  IsFixed x.1 y.1 ∧ Gives x.2 f y.2 ∧ ∑ t, y.1.1 t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 ∧ (∀ t, |y.1.2.1 t| ≤ 2 ^ 14) ∧ y.1.2.2 < 2 ^ 32

/-- draw computes Latent. The rounded radius lies in the range of its shell, and the latent has a norm below 2^85. -/
def Latents : Prop := Words64 → ∀ d f i (x : latent.Fixed) (w : latent.Twist) hat T, Gives d f i → IntsAre x.direction.val hat →
  ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 → x.u.val < 2 ^ 32 → w.shift.val < 2 ^ 32 → IsRotation w.rotation T →
  Runs (latent.draw d x w) (latentAt hat x.u.val w.shift.val T f i) fun r y => IsLatent r.1 y.1 ∧ Gives r.2 f y.2 ∧
    Squares.least y.1.1 ≤ (y.1.2.1 + 2 ^ 99) / 2 ^ 100 ∧ (y.1.2.1 + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends y.1.1 ∧ ∑ t, y.1.2.2 t ^ 2 < 2 ^ 170

/-- Samplers::new returns on each row, and build computes Nonce, with the model's cells of the image. -/
def Nonces : Prop := Words64 → ∀ (G : key.Group) r, OnRow G.d r → (∃ s, nonce.Samplers.new G.d.row = .ok s) ∧
  ∀ A (t : key.Turn) S d f i (g0 : Slice I128) g, IsGroup G A → IsShape t.shape r S → Gives d f i →
    ints g0.val = (List.ofFn g).take 256 → ∑ k : Fin 257, g k ^ 2 < 2 ^ 170 →
    (Prompt → nonceAt r S (Fips204.toMat A) g f i = none → nonce.build d G t g0 = .div) ∧
    ∀ y ∈ nonceAt r S (Fips204.toMat A) g f i, nonce.build d G t g0 ⦃ x d' => Gives d' f y.2 ∧
      x.y.length = 11 ∧ joined x.y.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ x.cells.length = 6 ∧ x.cells.val.flatMap (nats ·.val) =
        List.ofFn fun k => (JointTest.cells (Common.image (Fips204.toMat A) (JointTest.parts y.1)) k).val ⦄

def Drawing : Prop := AsPrinted ∧ Sorts ∧ Fixes ∧ Latents ∧ Nonces

end Refine.Pingo
