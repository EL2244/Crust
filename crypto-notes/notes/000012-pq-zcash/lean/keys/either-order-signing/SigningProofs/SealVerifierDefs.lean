import SigningProofs.RoundByRound
import SigningProofs.LaneWeights
/-! Definitions for sealML and sealMT: the verifier, round by round. -/
namespace EitherOrderSigning.SignatureRows
open DecisionTreeGames Round RoundByRound RingIntegerLemmas OneMessageSigner RoundingExtraction Polynomial Finset Function
def bit {R} [Semiring R] (b : Bool) : R := b.toNat
/-- The image. Cells Ce of a row are integer forms in the slot's bits (wt, off); M, M0: the linear part of E; Tm, Cm: t and c;
    Xm, Nm, B2: the norm row. Row r = 2^lt j + s. -/
structure Img (Ce : Type) where
  (n T lt LN LH LW : ℕ)
  wt : ℕ → Ce → ℕ → ℤ
  off : Ce → ℤ
  (M Tm : Fin 8 → N → Ce → ℤ)
  M0 : Fin 8 → N → ℤ
  Cm : N → Ce → ℤ
  Xm : ℕ → Ce → ℤ
  Nm : Ce → ℤ
  (Del B2 : ℤ)
  ok : n ≤ 2 ^ LN ∧ T ≤ 2 ^ lt ∧ lt + LN = 6 + LH ∧ LH ≤ 9
variable {Ce : Type} [Fintype Ce] (I : Img Ce) (b : ℕ → ℕ → Bool)
namespace Img
def live (r : ℕ) : Prop := r / 2 ^ I.lt < I.n ∧ r % 2 ^ I.lt < I.T
instance (r) : Decidable (I.live r) := inferInstanceAs (Decidable (_ ∧ _))
def val (r : ℕ) (c : Ce) : ℤ := ∑ i ∈ range (2 ^ (6 + I.LW)), I.wt (r % 2 ^ I.lt) c i * bit (b (r / 2 ^ I.lt) i) - I.off c
def ap (u : Ce → ℤ) (r : ℕ) : ℤ := ∑ c, u c * I.val b r c
def E (r : ℕ) (k : Fin 8) (i : N) : ℤ := I.ap b (I.M k i) r + I.M0 k i - I.Del * nmul (fun d => I.ap b (I.Cm d) r) (fun m => I.ap b (I.Tm k m) r) i
def D (r : ℕ) : ℤ := ∑ i ∈ range (2 ^ 12), I.ap b (I.Xm i) r ^ 2 + I.ap b I.Nm r - I.B2
end Img
noncomputable def bar (x : Fl) (c : Wd) : Fl := (bp c).eval₂ (Int.castRingHom Fl) x
def foldL {F} [CommRing F] : List F → ℕ → (ℕ → F) → ℕ → F
  | [], _, h => h | x :: l, s, h => foldL l (2 * s) fun i => (1 - x) * h i + x * h (i + s)
abbrev vs (n : ℕ) : List ℕ := pts id n
/-- the first steps; k gets e, rho, rn, rm, v -/
def head (k : (ℕ → Fl) → (Fin 8 → Fl) → List Fl → List Fl → Fl → Prop) : Prop :=
  Coin 2 fun ω : (Fin 64 → Wd) × (Fin (2 ^ I.LH) → Wd) × (Fin 8 → Wd) × (N → Wd) => ∀ V, Bd V 60 (2 ^ 100) → Coin 7 fun c =>
    let x := rdl c; let e r := if I.live r then bar x (ω.2.1 (.ofNat _ (r / 64))) * bar x (ω.1 (.ofNat _ r)) else 0
    rounds rdl 3 lrd2 (fun y v => ∀ a, v = ml ((vs 8).map y) (fun i => bar x (ω.2.2.2 i)) * a →
      rounds rdl 3 lrd2 (fun y' v => k e (fun j => bar x (ω.2.2.1 j)) ((vs 8).map y) ((vs 8).map y') v) (vs 8) 0 a) (vs 8) 0
      (8380417 * V.eval₂ (Int.castRingHom Fl) x)
/-- k gets ri, et, v -/
def n1 (v : Fl) (k : List Fl → Fl → Fl → Prop) : Prop := ∀ u0,
  rounds rdl 3 lrd2 (fun y u => Coin 3 fun c => k ((vs 12).map y) (rdl c) (v + rdl c * u + rdl c ^ 2 * u0)) (vs 12) 0 u0
variable (rho : Fin 8 → Fl) (rn rm ri : List Fl) (et : Fl)
def h0 (i : ℕ) : Fl := if i < 256 then -I.Del * eqL rn i else I.Del * eqL rn (i - 256)
def wa (c : Ce) : Fl := ∑ k, rho k * ml rm fun m => I.Tm k m c
def wb (c : Ce) : Fl := ∑ d : N, foldL rm 1 (h0 I rn) d.val * I.Cm d c
def wL (c : Ce) : Fl := eqL rm 0 * (∑ k, rho k * ml rn fun i => I.M k i c) - et ^ 2 * I.Nm c
def cL : Fl := eqL rm 0 * (∑ k, rho k * ml rn fun i => I.M0 k i) + et ^ 2 * I.B2
def wn (c : Ce) : Fl := ml ri fun i => I.Xm i c
/-- k gets ka, y, v1. When no n is sent it is read as 0. -/
def fRead (e : ℕ → Fl) (v : Fl) (k : (ℕ → Fl) → (ℕ → Fl) → Fl → Prop) : Prop :=
  rounds rdl 3 lrd3 (fun y v => let lo := (pts .inl I.lt).map y; let hi := (pts .inr I.LN).map y
    ∀ a a' L n, v = ml (lo ++ hi) e * (a * a' + L + et * n ^ 2) → Coin 3 fun c => let la := rdl c
      let w c := wL I rho rn rm et c + la * wa I rho rm c + la ^ 2 * wb I rn rm c + la ^ 3 * wn I ri c
      k (fun i => ∑ s ∈ range I.T, eqL lo s * ∑ c, w c * I.wt s c i) (eqL hi) (L + la * a + la ^ 2 * a' + la ^ 3 * n -
        (cL I rho rn rm et - ∑ c, w c * I.off c) * (∑ s ∈ range I.T, eqL lo s) * ∑ j ∈ range I.n, eqL hi j))
    (pts .inl I.lt ++ pts .inr I.LN : List (ℕ ⊕ ℕ)) 0 v

inductive Vr | cb (t : Fin 7) | cj (t : ℕ) | cp (t : ℕ) | z (t : ℕ) | w (t : ℕ) deriving DecidableEq
def cbs : List Vr := List.ofFn .cb
/-- K', K, their coins, the lift, and the orders of the rounds (any) -/
structure Fld (LN LW : ℕ) (K' K : Type) [CommRing K'] [CommRing K] where
  g : K'ˣ
  ord : orderOf g = 2 ^ 127 - 1
  φ' : Wo → K'
  φ : Wo → K
  hit' : ∀ d, Hit φ' d (d / 2 ^ 127)
  hit : ∀ d, Hit φ d (d / 2 ^ 128)
  red : (ZMod 2)[X] →+* K'
  lift : K' → (ZMod 2)[X]
  lr : ∀ a, red (lift a) = a ∧ (lift a).natDegree ≤ 126
  ι : ZMod 2 →+* K
  (oB oA : ℕ → List Vr)
  (oC oS : List Vr)
  perm : (∀ j, (oB j).Perm (cbs ++ pts Vr.cj j) ∧ (oA j).Perm (pts Vr.cj LN ++ pts Vr.cp j)) ∧ oC.Perm (pts Vr.cj LN) ∧ oS.Perm (pts Vr.z 6 ++ pts Vr.w LW)
variable {K' K : Type} [CommRing K'] [CommRing K] (F : Fld I.LN I.LW K' K)
/-- the lane part of the claim on which the continuation starts; ph reads K' in R -/
def lane {R} [CommRing R] (ph : K' → R) (cj rz rw : List K') : R := ∑ j ∈ range (2 ^ I.LN), eqL (cj.map ph) j *
  ∑ w ∈ range (2 ^ I.LW), ph (eqL rw w) * ∑ z ∈ range (2 ^ 6), ph (eqL rz z) * bit (b j (2 ^ 6 * w + z))
/-- the remaining steps; k gets th, cj, r (low six, rest), V(th) -/
def tail (k : K → List K' → List K' → List K' → K → Prop) (ka y : ℕ → Fl) (v1 : Fl) : Prop :=
  let cj := pts Vr.cj I.LN; let nv := (380 + 126 * I.LN) / 128
  ∀ B : ℕ → K', B 127 = 1 → ∏ t ∈ range 127, B t ^ 2 ^ t = (F.g ^ (v1.val : ℤ) : K'ˣ) → Coin 4 fun c : Fin 7 → Wo =>
    let x0 : Vr → K' := fun | .cb t => F.φ' (c t) | _ => 0
    layers F.φ' F.oB .cj (fun x v =>
      let e j := eqL (cj.map x) j * ml (cbs.map x) fun t => bit ((if j < I.n then (y j).val else 0).testBit t)
      rounds F.φ' 3 cub (fun x v => fin F.φ' (ml (cj.map x) e) v fun t v => layers F.φ' F.oA .cp (fun x v =>
        rounds F.φ' 2 quad (fun u v => ∀ V : (ZMod 2)[X], V.natDegree < 128 * nv → v = F.red V * ml ((pts Vr.z 6 ++ pts Vr.w I.LW).map u)
            (fun i => eqL ((pts Vr.cp (6 + I.LW)).map x) i * ((F.g ^ ((ka i).val : ℤ) : K'ˣ) + 1)) → Coin (if 16 < nv then 12 else 11) fun c =>
          k (F.φ c) (cj.map x) ((pts Vr.z 6).map u) ((pts Vr.w I.LW).map u) (V.eval₂ F.ι (F.φ c))) F.oS x (v + 1))
        (5 + I.LW) 1 (update x (.cp 0) t) v) F.oC x (v + (1 + ∑ j ∈ range (2 ^ I.LN), e j))) I.LN 0 x0 (ml (cbs.map x0) B)
/-- k: the continuation is doomed on every false lane claim -/
def Next (k : K → List K' → List K' → List K' → K → Prop) : Prop :=
  ∀ th cj rz rw v, v ≠ lane I b (fun a => (F.lift a).eval₂ F.ι th) cj rz rw → k th cj rz rw v
def LaneOneSound : Prop := ∀ (Ce : Type) [Fintype Ce] (I : Img Ce) b (K' K : Type) [CommRing K'] [IsDomain K'] [CharP K' 2] [CommRing K] [IsDomain K] (F : Fld I.LN I.LW K' K) k,
  Next I b F k → (∀ r j i, |I.E b r j i| ≤ 2 ^ 51) → (∃ r j i, I.live r ∧ ¬ 8380417 ∣ I.E b r j i) →
  head I fun e rho rn rm v => fRead I rho rn rm [] 0 e v (tail I F k)
def LaneManySound : Prop := ∀ (Ce : Type) [Fintype Ce] (I : Img Ce) b (K' K : Type) [CommRing K'] [IsDomain K'] [CharP K' 2] [CommRing K] [IsDomain K] (F : Fld I.LN I.LW K' K) k,
  Next I b F k → (∀ r j i, |I.E b r j i| ≤ 2 ^ 51) → (∀ r, |I.D b r| ≤ 2 ^ 65) →
  (∃ r j i, I.live r ∧ ¬ 8380417 ∣ I.E b r j i) ∨ (∃ r, I.live r ∧ I.D b r ≠ 0) →
  head I fun e rho rn rm v => n1 v fun ri et v => fRead I rho rn rm ri et e v (tail I F k)
end EitherOrderSigning.SignatureRows
