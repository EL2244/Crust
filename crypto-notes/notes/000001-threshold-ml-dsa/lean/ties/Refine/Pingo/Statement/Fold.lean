import Refine.Pingo.Statement.Names
import Pingo.Folding.Statement.FiatShamir
import Pingo.Folding.Statement.Design
/-! # The folding and its coins -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Folding (Call Ans Triple)
open Common (call)

/-- The first input of a proof: its name, the sent score and the masked entries. -/
structure First where
  nm : Bytes
  sent : ℕ
  masked : List ℤ
/-- The calls of the model on these inputs. A view is a list of strings with k proofs among them. -/
abbrev shape (k : ℕ) : Folding.Shape := ⟨First, List Bytes, Empty, fun _ => Unit, Dig, 37, 9, k⟩
/-- cSHAKE256 as the oracle of these calls. -/
def folds (k : ℕ) : (c : Call (shape k) F) → Ans (shape k) F c
  | .first y => let f := stream cshake "pingo/fold" [[0], y.nm, two y.sent, y.masked.flatMap put16]
      (fix 64 (read f 0 64), fun i => drawF f (64 + 32 * i.val))
  | .level l h v => let f := stream cshake "pingo/fold" [[.ofNat 256 (l + 1)], List.ofFn h, putF v.1, putF v.2]
      (fix 64 (read f 0 64), drawF f 64)
  | .last h x => drawF (stream cshake "pingo/fold" [[10], List.ofFn h, putF x]) 0
  | .view u => let f := stream cshake "pingo/view" u
      (fix 64 (read f 0 64), fun p => drawF f (64 + 32 * p.val))
  | .other z => z.elim

/-- Nine pairs from a list of 19 elements, and such a list from nine pairs and a last element. -/
def pairs (m : List F) (l : Fin 9) : F × F := (m[2 * l.val]!, m[2 * l.val + 1]!)
def listed (v : Fin 9 → F × F) (x : F) : List F := (List.ofFn v).flatMap (fun p => [p.1, p.2]) ++ [x]
/-- A claim of the code on 437 places stands for the model's. -/
def IsClaim (c : relation.Claim) (t : Triple F) : Prop := ∃ x y, Holds c.x.val x ∧ Holds c.y.val y ∧ x.length = 437 ∧ y.length = 437 ∧
  (∀ i, t.X i = x.getD i 0) ∧ (∀ i, t.Y i = y.getD i 0) ∧ Is c.z t.Z

/-- fold_down sends what the model's prover sends, when the oracle gives the coins from the digest h on. -/
def Folds : Prop := Words64 → ∀ c t, IsClaim c t → ∀ (h : Digest) (fold : Slice field.Fe) μ, Holds fold.val μ → μ.length = 19 →
  ∃ s, Common.fixed (folds 0) (Prod.fst <$> (Folding.fold 9 t.X t.Y (pairs μ)).serve (Folding.chain (S := shape 0)) (0, dig h)) = pure s ∧
    relation.fold_down c h fold ⦃ r => Holds r.val (listed s.v s.x) ⦄

/-- check gives the model's point of the check value, on any sent values, under the coins that the oracle gives. -/
def Checks : Prop := Words64 → ∀ c t, IsClaim c t → ∀ (h : Digest) (sent : Std.Array field.Fe 19#usize) (fold : Slice field.Fe) v μ,
  Holds sent.val v → Holds fold.val μ → μ.length = 19 → ∃ s γ, Common.fixed (folds 0) (do
      let u ← Folding.levels (S := shape 0) 9 0 (dig h) (pairs v)
      let γ : F ← call (R := Ans (shape 0) F) (Call.last (u.1 (Fin.last 9)) v[18]!)
      pure (u.2, γ)) = pure (s, γ) ∧
    relation.check c h sent fold ⦃ r => Is r (Folding.point 9 (pairs v) s v[18]! γ (pairs μ) t) ⦄

/-- whole, spin and turn are the model's maps: kappa as a whole, the product with a challenge, and the product with the matrix. -/
def Maps : Prop := Words64 →
  (∀ (k : Std.Array I64 128#usize) κ, IntsAre k.val κ → (∀ t, |κ t| < 2 ^ 63) → relation.whole k ⦃ r => IntsAre r.val (Relation.whole κ) ⦄) ∧
  (∀ (x : Slice field.Fe) (c : Std.Array I64 256#usize) (n : Usize) a y, Holds x.val (List.ofFn a) → IntsAre c.val y → (∀ k, |y k| ≤ 1) →
    n.val ≤ 256 → relation.spin x c n ⦃ r => Holds r.val ((List.ofFn (Relation.spin y a)).take n.val) ⦄) ∧
  ∀ (k : Slice field.Fe) (m : Slice I32) (a : Fin 257 → F) (M : Fin 257 → Fin 257 → ℤ), Holds k.val (List.ofFn a) →
    ints m.val = (List.ofFn fun i => List.ofFn (M i)).flatten → (∀ i j, |M i j| < 2 ^ 25) →
    relation.turn k m ⦃ r => Holds r.val (List.ofFn fun t => ∑ i, (M i t : F) * a i) ⦄

/-- Distinct inputs give distinct strings: lists of parts, numbers below 2^16, integers of 128 bits, elements, names of proofs
with parts of their lengths, and the inputs of streams under seeds. -/
def OneToOne : Prop := Set.InjOn Glaze.strings {p | ∀ b ∈ p, b.length < 2 ^ 61} ∧
  Set.InjOn (fun p : Bytes × List ℕ => input p.1 p.2) {p | p.1.length = 64 ∧ ∀ n ∈ p.2, n < 2 ^ 16} ∧
  Set.InjOn (List.flatMap put16) {v | ∀ x ∈ v, Relation.Fits 128 x} ∧ Function.Injective putF ∧
  Set.InjOn (fun p : Bytes × Bytes × ℕ × Bytes => statement p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.1.length = 68 ∧ p.2.1.length = 64 ∧ p.2.2.1 < 2 ^ 16} ∧
  Set.InjOn (fun p : Bytes × ℕ × Bytes => p.1 ++ le 8 p.2.1 ++ p.2.2) {p | p.1.length = 32 ∧ p.2.1 < 2 ^ 64}

def Folded : Prop := Folds ∧ Checks ∧ Maps

end Refine.Pingo
