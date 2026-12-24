import Refine.PingoHelped.Statement.AheadSteps
import Refine.PingoHelped.Statement.Calls
import Rust.PingoHelpedAhead.Funs
/-! # Helpers ahead: the parts of the code compute these values -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open ahead ahead.binary ahead.fold ahead.values
open pingo (field.Fe engine.Parts params.Derived)
open Folding (Triple)
variable {Γ : Family}

/-- The element that eight planes hold. -/
def bigVal (τ : Tower) (x : Big) : τ.E := valueOf τ.z τ.Z (Nat.ofDigits (2 ^ 32) (nats x.val))
def HoldsL (τ : Tower) (l : List Big) (v : List τ.E) : Prop := l.map (bigVal τ) = v
def HoldBoth (τ : Tower) (x : zeroize.Zeroizing (alloc.vec.Vec field.Fe) × zeroize.Zeroizing (alloc.vec.Vec Big)) (v : List F × List τ.E) : Prop :=
  Holds x.1.val.val v.1 ∧ HoldsL τ x.2.val.val v.2
def IsSizes (z : Sizes) (Γ : Family) (Z : Form) : Prop := z.coin = Z.coin ∧ z.series.val = Z.series ∧ z.blocks.val = Z.blocks ∧
  z.attempts.val = Z.attempts ∧ z.holders.val = Γ.row.T ∧ z.signers.val = Γ.row.active ∧ Z.Fine
def IsRoots (Z : Form) (r : ahead.Roots) (y : List ℤ × List Bytes) : Prop := ints r.kappa.val = y.1 ∧ r.roots.val.map (bytes ·.val) = y.2 ∧
  y.1.length = 128 ∧ y.2.length = Z.series
def IsProof (Z : Form) (q : ahead.Proof) (y : Proof) : Prop := bytes q.salt.val = y.salt ∧ q.path.val.map (bytes ·.val) = y.path ∧
  ints q.masked.val = y.masked ∧ q.chi.val = y.chi ∧ Holds q.folding.val y.v ∧
  y.path.length = Z.depth ∧ y.masked.length = 311 ∧ (∀ x ∈ y.masked, |x| < 2 ^ 126) ∧ y.v.length = Z.shown
def IsCall (Γ : Family) (c : ahead.Call) (y : Call) : Prop := c.b.val = y.b ∧ c.k.val = y.k ∧ bytes c.ct.val = y.ct ∧ bytes c.hash.val = y.hash ∧
  IntsAre c.c.val y.c ∧ nats c.scores.val = y.scores ∧ (∀ k, |y.c k| ≤ 1) ∧ y.scores.length = Γ.row.active ∧ ∀ o ∈ y.scores, o < 2 ^ 13

/-- The calls on elements of the second field are its operations. -/
def Binary : Prop := ∀ (τ : Tower) (x y : Big), Big.plus x y ⦃ r => bigVal τ r = bigVal τ x + bigVal τ y ⦄ ∧
  Big.times x y ⦃ r => bigVal τ r = bigVal τ x * bigVal τ y ⦄ ∧ (∀ a, Big.scale x a ⦃ r => bigVal τ r = τ.byte a.val * bigVal τ x ⦄) ∧
  Big.encode x ⦃ r => bytes r.val = τ.put (bigVal τ x) ⦄ ∧
  (∀ b : Slice U8, 32 ≤ b.length → Big.decode b ⦃ r => bigVal τ r = τ.get ((bytes b.val).take 32) ⦄) ∧
  ∀ v : Slice U16, v.length ≤ 17 → Big.of_bits v ⦃ r => bigVal τ r = bitsIn τ (nats v.val) ⦄

/-- p holds the public values of a proof, with entries below 2^126 in size. -/
def IsShown (p : fold.Shown) (s : Shown) : Prop := IsPublic p.st s.nm s.P ∧ ints p.masked.val = s.masked ∧ s.masked.length = 311 ∧
  (∀ x ∈ s.masked, |x| < 2 ^ 126) ∧ p.chi.val = s.chi ∧ Holds p.folding.val s.v
/-- The calls of prover and checker in both forms. IsBasis says that a basis holds the polynomials of the first level. -/
def Foldings : Prop := Words64 → ∀ d r, OnRow d r →
  (∀ p s, IsShown p s → fold.first p.st p.masked ⦃ h b => dig h = s.first.1 ∧ Holds b.val (ofFn s.first.2) ⦄) ∧
  (∀ st nm P (b x κ sums : Slice field.Fe) w chi X K S x0 v, IsPublic st nm P → Holds b.val (ofFn w) → Holds x.val X → X.length = 311 →
    Holds κ.val K → K.length = 128 → Holds sums.val S → S.length = 13 → Is x0 v →
    fold.claim d st b chi x κ sums x0 ⦃ c => IsClaim c (claimed r P w chi.val X K S v) ⦄) ∧
  (∀ c t h (m : Slice field.Fe) μ, IsClaim c t → Holds m.val μ → μ.length = 18 →
    fold.halve c h m ⦃ y => Holds y.val (halved μ 9 0 t.X t.Y (bytes h.val)) ⦄) ∧
  (∀ p s (u κ : Slice field.Fe) U K one v, IsShown p s → s.v.length = 19 → Holds u.val U → U.length = 343 → Holds κ.val K → K.length = 128 →
    Is one v → fold.plain d p u κ one ⦃ y => Is y (applyPlain r s U K v) ⦄) ∧
  ∃ IsBasis : Basis → Prop, Basis.new true ⦃ IsBasis ⦄ ∧ ∀ b, IsBasis b →
    (∀ (m : Slice field.Fe) μ, Holds m.val μ → μ.length = 31 → Basis.at b m ⦃ y => Holds y.val.val (onPowers μ) ⦄) ∧
    (∀ c t (m : Slice field.Fe) μ, IsClaim c t → Holds m.val μ → (30 ≤ μ.length → Basis.values b c m ⦃ y => Holds y.val (firstPart t μ) ⦄) ∧
      ∀ z v h, Is z v → μ.length = 10 → Basis.second b c z h m ⦃ y => Holds y.val (secondPart t v (bytes h.val) μ) ⦄) ∧
    ∀ p s z ζ h (a u κ : Slice field.Fe) A U K one v, IsShown p s → s.v.length = 30 → Is z ζ → Holds a.val A → A.length = 11 → Holds u.val U →
      U.length = 96 → Holds κ.val K → K.length = 128 → Is one v →
      Basis.check b d p z h a u κ one ⦃ y => Is y (applyCoin r s ζ (bytes h.val) A U K v) ⦄

/-- On the parts of a key, the values at the places of Table 4 of specs/glaze-helped-ahead.md. Keeps says for which pool and powers a holder keeps its weights and blinds. -/
def Values : Prop := Words64 → ∀ (Γ : Family) (R : Rig Γ) p turns Z z, IsParts p R.K turns → Counts Γ.places → IsSizes z Γ Z →
  ∃ Keeps : values.Held → Bytes → List F → Prop,
    (∀ pid m μ, Holds m.val.val μ → μ.length = (if Z.coin then 31 * Z.series else 0) → Held.new p pid z m ⦃ h => Keeps h (bytes pid.val) μ ⦄) ∧
    ∀ h pid μ, Keeps h pid μ → Held.of_pool h p ⦃ r => HoldBoth R.τ r (ofPool R pid) ⦄ ∧
      (∀ s : Usize, s.val < Z.series → Held.screens h p s ⦃ a => HoldBoth R.τ (a.prime, a.binary) (screens R pid s.val) ∧
        Held.of_series h p s a ⦃ r => HoldBoth R.τ r (ofSeries R Z pid μ s.val) ⦄ ⦄ ∧
        Held.bits h p s false ⦃ r => nats r.own.val = ofFn fun l => if Signs R then Coin.bitSum R.K.j (seriesBit R pid s.val R.K.j l) else 0 ⦄) ∧
      ∀ b n : Usize, n.val ≤ Z.attempts → Held.of_block h p b n ⦃ r => HoldsL R.τ r.val.val (ofBlock R pid b.val n.val) ⦄

/-- The engine for the powers, on any bytes, and the coordinator's part on any T messages at least as long as its offset. At says which state an engine holds. -/
def Powered : Prop := Words64 → ∀ (Γ : Family) (R : Rig Γ) p turns, IsParts p R.K turns → Counts Γ.places →
  (∃ At : powers.Powers → Powers → Prop,
    (∀ pid lam v z ζ, Is lam v → Holds z.val.val ζ → ζ.length < 2 ^ 16 →
      powers.Powers.start p pid lam z ⦃ e out => At e (startPowers R (bytes pid.val) v ζ).1 ∧ bytes out.val = (startPowers R (bytes pid.val) v ζ).2 ⦄) ∧
    ∀ e y (x : Slice U8), At e y → powers.Powers.step e p x ⦃ r => Res (fun
      | .Send e' out, .inl w => At e' w.1 ∧ bytes out.val = w.2
      | .Pass m, .inr w => Holds m.val.val w ∧ w.length = 31 * y.z.length
      | _, _ => False) r (stepPowers R y (bytes x.val)) ⦄) ∧
  ∀ (t n r k : Usize) (x : Slice (alloc.vec.Vec U8)), t.val = Γ.row.T → n.val < 2 ^ 16 → r.val ≤ 32 → x.length = t.val → (∀ v ∈ x.val, k.val ≤ v.length) →
    powers.relay t n r x k ⦃ y => Res (fun a b => owned a.val = b) y (relayPowers t.val n.val r.val ((owned x.val).map (·.drop k.val))) ⦄

end Refine.PingoHelped.Ahead
