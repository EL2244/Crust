import Refine.Stateless.Statement.Values
/-!
# The pieces, the tests, the signature and the tags

Each claim says that a call returns, on values in the ranges that its callers keep, and gives the model's value.
-/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Finset
open _root_.Nunatak (G NoncePiece ctOf cOf index)
open Refine.Nunatak (H IsTag RustTag IsKey IsMat IsChallenge sigBytes)
open nunatak_stateless

/-- **The pieces** (Statement.Attempt): X', the shift, ξ' and the index of a summand. -/
structure Pieces : Prop where
  commit : ∀ m A (x : pieces.Nonce) X (y : pieces.Masks) P, IsMat m A → Nunatak.IsNonce ⟨x.y, x.dither⟩ X →
    IsMasks y.mask.val y.mask2.val y.dither2.val P →
    pieces.commit_piece m x y ⦃ v => Below (16 * q) v.val (x'Of A X (maskImage A P) P.2.2) ⦄
  shift : ∀ m A (g : Slice U8) γ, IsMat m A → Below 8 g.val γ → pieces.shift m g ⦃ v => Below (16 * q) v.val (shiftOf A γ) ⦄
  xi : ∀ (x : Slice U64), (∀ y ∈ x.val, y.val < 16 * q) → pieces.commit_xi x ⦃ v => nats v.val = (nats x.val).map (· % q) ⦄
  index : ∀ (x : U64) (b : Usize) k, (k = 8 ∧ b.val = 17 ∨ k = 16 ∧ b.val = 15) → x.val < k * q →
    pieces.index x b ⦃ r => r.val = index k b.val (x.val : ZMod (k * q)) ⦄

/-- **The tests and the signature.** -/
structure Tests : Prop where
  challenge : ∀ mu (w : Slice U8) w1, Below 16 w.val w1 → sign.challenge mu w ⦃ ct c =>
    bytes ct.val = ctOf H (bytes mu.val) w1 ∧ IsChallenge c (cOf H (bytes mu.val) w1) ⦄
  low : ∀ (v : Slice U32) (w : Slice U8) (e : Slice I32) ψ w1 t c, Below q v.val ψ → Below 16 w.val w1 →
    Nunatak.Ball c → IntsAre e.val (scale c (Common.low t)) → sign.low_test v w e ⦃ r => match r with
      | .Pass => PassesLow t c w1 ψ
      | .Window p => (firstLow ψ).map (·.val) = some p.val
      | .Hints => firstLow ψ = none ∧ ¬ FewHints t c w1 ψ ⦄
  high : ∀ (v : Slice U32) ψ, Below q v.val ψ → sign.high_test v ⦃ r => r.map (·.val) = (firstResp ψ).map (·.val) ⦄
  response : ∀ (v : Slice U32) (g : Slice U8) (u : Slice U32) (m : Slice I32) ψ γ (d : Party → Vec 5 (ZMod 8))
    (k : Party → Vec 5 ℤ), Below q v.val ψ → Below 8 g.val γ →
    nats u.val = (List.finRange 4).flatMap (fun j => .ofFn fun i => (d j i).val) →
    ints m.val = (List.finRange 4).flatMap (fun j => .ofFn (k j)) → (∀ j i, (k j i).natAbs ≤ 126) →
    sign.response v g u m ⦃ r => match r with
      | none => ¬ ∀ i, (8 : ℤ) ∣ (ψ i).val + (γ i).val - ditherSum d i
      | some z => (∀ i, (8 : ℤ) ∣ (ψ i).val + (γ i).val - ditherSum d i) ∧
        IntsAre z.val fun i => ((ψ i).val + (γ i).val - ditherSum d i) / 8 - G - ∑ j, k j i ⦄
  signature : ∀ key a t (ct : Slice U8) p c (z : Slice I32) (ζ : Vec 5 ℤ) (w : Slice U8) w1, IsKey key a t →
    ct.val.length = 48 → IsChallenge p c → IntsAre z.val ζ → (∀ i, (ζ i).natAbs < 2 ^ 21) → Below 16 w.val w1 →
    let r := a.2.app (modq ζ) - scale c (scaleUp (Common.high t))
    let σ : Sig := ⟨bytes ct.val, modq ζ, fun k => highBits r k ≠ w1 k⟩
    sign.signature key ct p z w ⦃ y => y.map (bytes ·.val) =
      if size ζ < 524288 - 196 ∧ (∀ k, useHint (σ.h k) (r k) = w1 k) ∧ #{k | σ.h k} ≤ 55 then some (sigBytes σ) else none ⦄

/-- **The tags** (Statement.Sessions): the key tags, the tag on one polynomial, the prover's sum and the verifier's. -/
structure Tags : Prop where
  keyTags : ∀ (c : nunatak.tags.Chi) (m : Slice RustTag) (x : Slice U32) (κ : TagKey) s, IsRows c.values.val κ.1 →
    IsLasting m.val κ.2.1 → IsPiece x.val s → tags.key_tags c m x ⦃ u => IsLasting u.val (keyTags κ s) ⦄
  poly : ∀ (c : nunatak.tags.Chi) (p : Usize) (x : Slice U32) (κ : TagKey) r v, IsRows c.values.val κ.1 → p.val = place r →
    Below q x.val v → tags.poly_tag c p x ⦃ y => IsTag y (applyChi κ r v) ⦄
  prove : ∀ (base u : Slice RustTag) p (l : Slice Usize) c (ps : List Poly) (τ : Poly → Tag) U, IsChallenge p c →
    nats l.val = ps.map place → List.Forall₂ IsTag base.val (ps.map τ) → IsLasting u.val U →
    tags.prove base u p l ⦃ y => IsTag y (ps.map fun r => τ r + ∑ k, (c k : Fq) • U r k).sum ⦄
  expect : ∀ (χ : nunatak.tags.Chi) (masks u : Slice RustTag) p (l : Slice Usize) (x : Slice U32) c (ps : List Poly)
    (κ : TagKey) (τ : Poly → Tag) (v : Polys), IsRows χ.values.val κ.1 → IsLasting u.val κ.2.1 → IsChallenge p c →
    nats l.val = ps.map place → List.Forall₂ IsTag masks.val (ps.map τ) →
    nats x.val = ps.flatMap (fun r => .ofFn fun k => (v r k).val) → ps.length ≤ 11 → tags.expect χ masks u p l x ⦃ y =>
      IsTag y (ps.map fun r => applyChi κ r (v r) + τ r + ∑ k, (c k : Fq) • κ.2.1 r k).sum ⦄

end Refine.Stateless
