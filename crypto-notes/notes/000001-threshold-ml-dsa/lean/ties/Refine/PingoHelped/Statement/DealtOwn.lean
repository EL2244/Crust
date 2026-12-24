import Refine.PingoHelped.Statement.DealtCalls
import Refine.PingoHelped.Statement.Shape
import Refine.Pingo.Statement.Steering
import Refine.Pingo.Statement.Joined
import Refine.Glaze.Statement.Parts.Steer
/-! # The steps on dealt masks on the code's own draws, rotation, steering and score

The lines of section 7 of the specification on dealt masks that change, in the terms of Refine.Pingo.Statement.Draws, and the premises of the
steps, shown for the code's own translated calls. No claim here gives the law of a value. The laws on the engine, on the secret side of
deals and on the matrix stay premises, as do Proposes and Prompt of Refine.Pingo. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open pingo (params.Derived params.FORMAT shape.Shape shape.shape score.rounded)
open Glaze (Runs)
open _root_.Pingo.Squares (Vectors variance)
open _root_.Pingo.Relation (spin)
open _root_.JointTest (parts)
open dealt

/-! ## An attempt -/

/-- Fix of specs/pingo.md, and then two limbs from three bytes each. -/
def fixOf (f : Flow) : Dr (((Fin 257 → ℤ) × (Fin 257 → ℤ) × ℕ) × List ℕ) := fun i => (fixAt f i).map fun y =>
  ((y.1, [number (read f y.2 3) % 2 ^ 17, number (read f (y.2 + 3) 3) % 2 ^ 17]), y.2 + 6)
def IsFixed' (x : attempt.Fixed) (y : ((Fin 257 → ℤ) × (Fin 257 → ℤ) × ℕ) × List ℕ) : Prop := IsFixed x.base y.1 ∧ nats x.u.val = y.2
/-- The count of shells from 1 on whose limits lie above both shifted limbs. -/
def shellOf (u σ : List ℕ) : ℕ :=
  ((Finset.Icc 1 15).filter fun l => ∀ t : Fin 2, (((u[t.val]! + σ[t.val]!) % 2 ^ 17 : ℕ) : ℤ) < limit t l).card

def Fixes : Prop := ∀ [Ext], Words64 → ∀ d f i, Gives d f i → Runs (attempt.fix d) (fixOf f i) fun x y =>
  IsFixed' x.1 y.1 ∧ Gives x.2 f y.2 ∧ ∑ t, y.1.1.1 t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 ∧ FixedIn x.1
/-- The shifts are the low 17 bits of the first two words, and the rotation is that of specs/pingo.md, with no shift. -/
def Twists : Prop := ∀ [Ext], Proposes → Words64 → ∀ (tr : Digest) (b k q : Usize), let f := twistFlow (bytes tr.val) b.val k.val q.val
  Runs (attempt.twist tr b k q) (vectorsAt f) fun r T => nats r.shifts.val = [number (read f 0 8) % 2 ^ 17, number (read f 8 8) % 2 ^ 17] ∧
    r.rotation.shift.val = 0 ∧ IsRotation r.rotation.rotation T ∧ attempt.Twist.void r = .ok (decide T.Void)
/-- draw is Latent of specs/pingo.md on a rank that names the shell of both limbs. It keeps this rank in the place of u. -/
def Latents : Prop := Words64 → ∀ d f i (x : attempt.Fixed) (w : attempt.Twist) hat T, Gives d f i → IntsAre x.base.direction.val hat →
  ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 → w.rotation.shift.val = 0 → IsRotation w.rotation.rotation T →
  let l := shellOf (nats x.u.val) (nats w.shifts.val)
  Runs (attempt.draw d x w) (latentAt hat (Scores.start l - 1) 0 T f i) fun r y => IsLatent r.1 y.1 ∧ y.1.1 = l ∧ l < 16 ∧ Gives r.2.1 f y.2 ∧
    (∃ u : U64, (u.val : ℤ) = Scores.start l - 1 ∧ r.2.2 = { x with base := { x.base with u } }) ∧ |y.1.2.1| < 2 ^ 119 ∧ ∑ t, y.1.2.2 t ^ 2 < 2 ^ 170
def Attempts : Prop := Fixes ∧ Twists ∧ Latents

/-! ## Score, shape and nonce -/

/-- rounded is Score of specs/pingo.md on the rows for dealt masks. -/
def Rounds : Prop := ∀ d, ∀ l ∈ dealtLines, let r := l.base; IsRow d r → ∀ s f i, Gives s f i →
  ∀ (k c : Std.Array I64 256#usize) (x : glaze.latent.Latent) κ y γ, IntsAre k.val (Relation.whole κ) → (∀ t, |κ t| < 2 ^ 31) → IntsAre c.val y →
  (∀ t, |y t| ≤ 1) → IntsAre x.g.val γ → (∀ t, |γ t| < 2 ^ 96) → if ∑ t, spin y (Relation.whole κ) t ^ 2 ≤ (r.Bt : ℤ) ^ 2 then
    Runs (score.rounded s d k c x) (dither f i) fun v u =>
      v.1.map (·.val) = some (Squares.scored (Scores.unitsOf r κ y γ) u.1.1 u.1.2.1 u.1.2.2) ∧ Gives v.2 f u.2
  else score.rounded s d k c x = .ok (none, s)
/-- The row as Shape and the sampler read it. On cells of 11 bits, three numbers are scaled so that V2 is that of Table 1. -/
def shaping (l : Line) : Coin.Row := if l.cell = 10 then l.base else { l.base with active := 25 * 2 ^ 28, dev1 := 120000 * 2 ^ 14, dev2 := 386474946 }
def Variances : Prop := dealtLines.map (fun l => (variance (shaping l) false, variance (shaping l) true)) =
  [(115000 ^ 2 / 25, 14210094), (120000 ^ 2 / 25, 16664398)]
/-- On any rest of eleven polynomials at the scale 2^10, shape gives kappa with its inverse and phi in the ranges that a nonce needs, or the test that fails. -/
def Shapes : Prop := Words64 → ∀ d, ∀ l ∈ dealtLines, let r := shaping l; IsRow d r → ∀ x (rest : Slice (Std.Array I64 256#usize)), rest.length = 11 →
  (∀ j : Fin 11, IntsAre (rest.val[j.val]!).val (x j)) → shape.shape d rest 1024#i64 ⦃ y => match y, checked r 1024 x with
    | .Ok s, .ok κ => IntsAre s.kappa.val (Relation.whole κ) ∧ IsShape s r (shapeOf r 1024 x κ)
    | .Err e, .error e' => e = e'
    | _, _ => False ⦄
/-- s holds the samplers of the row l, and p the format and the matrix A. -/
def Samples (s : nonce.Samplers) (l : Line) (p : glaze.fips.Public) (A : Vector (Vector Fips204.Rq 5) 6) : Prop :=
  (∃ d c, IsRow d (shaping l) ∧ c.val = l.cell ∧ nonce.Samplers.with d.row c = .ok s) ∧ p.format = params.FORMAT ∧ Mldsa.IsMatrix p.a A
/-- The cells of an image, by the width of the row. -/
def cellsOf (c : ℕ) (w : Common.Vec 6 Fq) : List ℕ := List.ofFn fun k => (w k).val / ((Common.q - 1) / 2 ^ c)
/-- Samplers::with returns on each row, and build computes Nonce. -/
def Nonces : Prop := Words64 → ∀ l ∈ dealtLines, let r := shaping l
  (∀ d (c : U32), IsRow d r → c.val = l.cell → ∃ s, nonce.Samplers.with d.row c = .ok s) ∧
  ∀ s p A (t : shape.Shape) S x f i (g0 : Slice I128) g, Samples s l p A → IsShape t r S → Gives x f i →
    ints g0.val = (List.ofFn g).take 256 → ∑ k : Fin 257, g k ^ 2 < 2 ^ 170 →
    (Prompt → nonceAt r S (Fips204.toMat A) g f i = none → nonce.build x s p t g0 = .div) ∧
    ∀ y ∈ nonceAt r S (Fips204.toMat A) g f i, nonce.build x s p t g0 ⦃ n x' => Gives x' f y.2 ∧
      n.y.length = 11 ∧ joined n.y.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ n.cells.length = 6 ∧
      n.cells.val.flatMap (nats ·.val) = cellsOf l.cell (Common.image (Fips204.toMat A) (parts y.1)) ⦄
def Drawing : Prop := Rounds ∧ Variances ∧ Shapes ∧ Nonces

/-! ## The premises of the steps -/

/-- On a result of twist that is not void, matrix returns the entries of O, below 2^25 in size. -/
def Matrices [Dealing] (O : Outside) : Prop := ∀ tr b k q w, attempt.twist tr b k q = .ok w → attempt.Twist.void w = .ok false →
  attempt.Twist.matrix w ⦃ m => ints m.val = (List.ofFn fun i => List.ofFn (O.matrix w i)).flatten ∧ ∀ i j, |O.matrix w i j| < 2 ^ 25 ⦄
/-- The key holds the samplers of its row and a shape in range, and its table is that of Table::new for the width of its cells, on a public
part in range. -/
def Equipped (key : key.dealt.Key) (G : Group) : Prop := let g := key.group.val
  (∃ l ∈ dealtLines, l.base = G.row ∧ l.cell = G.cell ∧ ∃ A S, Samples g.samplers l g.public A ∧ IsShape key.turn.shape (shaping l) S) ∧
  ∃ A, ∃ width : I64, width.val = ((Common.q - 1) / 2 ^ G.cell : ℕ) ∧ Glaze.TableIn g.public A g.d.row.dev2 width ∧
    glaze.steer.Table.new g.public g.d.row.dev2 width = .ok key.steering
/-- Such a key meets all premises on calls outside, once the calls that are not translated meet theirs. -/
def OwnCalls : Prop := ∀ [Dealing], Proposes → Prompt → Words64 → ∀ key S O live, IsKey key S → Equipped key S.toGroup →
  MeetsDeals key O live → Matrices O → ∃ fix twist void latent nonce steer score,
    Meets key { O with fix, twist, void, latent, nonce, steer, score } live

end Refine.PingoHelped.Dealt
