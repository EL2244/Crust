import Refine.SeedEngine.Statement.OnLanes
import Refine.SeedEngine.Statement.Lam
/-! # Forms and terms modulo 2^n

Section 1 of specs/serac.md. The claims read points from the words of the store, where a vector modulo 2^n has m planes. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The words of vector w, if it holds values modulo 2^n or P, and else none. -/
def words (l : List store.Data) (w : ℕ) : List U64 := match l[w]? with
  | some (.Wide v) => v.val
  | _ => []
/-- Vector w is there and has len words. -/
def HasWords (l : List store.Data) (w len : ℕ) : Prop := w < l.length ∧ (words l w).length = len
/-- The point in lane i of vector w, modulo 2^n. -/
def ringAt (m n : ℕ) (l : List store.Data) (w i : ℕ) : GR m n := laneG m n ((words l w).length / m) (words l w) i
/-- The polynomials of the right factor of a star, for vectors of m planes. -/
def polys (m : ℕ) (l : List store.Data) (a : Wire × Wire) : ℕ := (words l a.2.val).length / m / 256
/-- The star of a place. -/
def starOf (s : Step) : Option (Wire × Wire) := s.form.bind (·.star)

/-- All vectors that a place modulo 2^n reads are there. A star has whole polynomials on the right, and as many lanes on the left for
each 256 of the form. -/
def RingThere (m : ℕ) (l : List store.Data) (s : Step) : Prop :=
  (∀ a ∈ s.mask, HasWords l a.val (m * s.count.val)) ∧ (∀ f ∈ s.form, ∀ w ∈ formWires f, HasWords l w (m * s.count.val)) ∧
  ∀ a ∈ starOf s, 256 ∣ s.count.val ∧ ∃ p, 0 < p ∧ p * s.count.val < cap ∧ 256 * p < cap ∧
    HasWords l a.2.val (m * (256 * p)) ∧ HasWords l a.1.val (m * (p * s.count.val))
/-- The entry e keeps the points of the star a for count lanes, in whole words. -/
def KeptStar (m n : ℕ) (l : List store.Data) (count : ℕ) (a : Wire × Wire) (e : (Wire × Wire) × store.Data) : Prop :=
  e.1 = a ∧ ∃ v, e.2 = .Wide v ∧ v.val.length = m * count ∧ Under (wordBits n) v.val ∧ ∀ i < count, laneG m (wordBits n) count v.val i =
    starAt (polys m l a) (ringAt m (wordBits n) l a.1.val) (ringAt m (wordBits n) l a.2.val) (i / 256) (i % 256)
/-- s' is s with one more entry for the star of each of these places modulo 2^n. -/
def Starred (m : ℕ) (s s' : store.Store) (l : List (ℕ × Step)) : Prop := ∃ new, s' = { s with stars := s'.stars } ∧
  s'.stars.val = s.stars.val ++ new ∧ List.Forall₂ (fun e (a : ℕ × ℕ × Wire × Wire) => KeptStar m a.1 s.points.val a.2.1 a.2.2 e) new
    (l.filterMap fun a => (starOf a.2).map fun w => (a.1, a.2.count.val, w))

/-- ring_form gives the points of the form less the mask, each word under 2^n, and keeps the points of a star. -/
def RingForms : Prop := Words64 → ∀ e m (s : store.Store) (t : Step) (n : Usize), IsSmall e m → n.val < 64 → t.count.val < cap →
  s.stars.val.length < 2 ^ 60 → RingThere m s.points.val t → terms.ring_form e s t n ⦃ r s' =>
    r.val.length = m * t.count.val ∧ Under n.val r.val ∧ Starred m s s' [(n.val, t)] ∧ ∀ i < t.count.val,
      laneG m n.val t.count.val r.val i = maskedAt (ringAt m n.val s.points.val) (polys m s.points.val) t i ⦄

/-- weigh_l gives the coefficients of (x - mask) times the weight, element by element. An empty mask counts as zero. -/
def WeighsL : Prop := Words64 → ∀ (x mask : Slice lam.Lam) (w : lam.Lam) (n : Usize), 1 ≤ n.val → n.val < 64 → x.val.length < cap →
  (mask.val = [] ∨ mask.val.length = x.val.length) → terms.weigh_l x mask w n ⦃ r => ∃ v, r = .Wide v n ∧ nats v.val =
    (List.range x.val.length).flatMap fun i => coordsL n.val
      (((x.val.map (elL n.val)).getD i 0 - (mask.val.map (elL n.val)).getD i 0) * elL n.val w) ⦄

end Refine.SeedEngine.Batch.Words
