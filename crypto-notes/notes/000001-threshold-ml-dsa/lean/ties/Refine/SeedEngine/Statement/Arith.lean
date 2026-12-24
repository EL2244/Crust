import Refine.SeedEngine.Statement.Readings
/-! # The calls on E, K, residues and F compute in these rings

In f x ⦃ r => P r ⦄ the call returns some r for which P r holds, so it ends with no panic, overflow or index out of range. The crate
clmul is read in its form in software. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Polynomial
open Refine.Mldsa (Gives read)

/-- The readings of elements and of points lose nothing, so an equation between them fixes all words. A sum before its reduction is
fixed as an element of K alone. -/
def Faithful : Prop := Function.Injective elK ∧ (∀ a b : fq.F, Red a.val → Red b.val → elF a = elF b → a = b) ∧
  (∀ a : k.K, kBytes (elK a) = le 32 (wide a.val)) ∧ (∀ a : fq.F, Red a.val → fCoeffs (elF a) = nats a.val) ∧
  ∀ m w, Degree m → ∀ a b : List U64, a.length = m * w → b.length = m * w → (∀ i < 64 * w, lane m w a i = lane m w b i) → a = b

/-- Words as a polynomial over GF(2). -/
def poly (l : List U64) : (ZMod 2)[X] := digits X (wide l)

/-- The crate clmul. -/
def Clmul : Prop := ∀ (a b : Array U64 4#usize) (p : Array U64 8#usize),
  clmul.product a b ⦃ r => poly r.val = poly a.val * poly b.val ⦄ ∧ clmul.reduce p ⦃ r => elK r = sumK p ⦄ ∧
  clmul.times a b ⦃ r => elK r = elK a * elK b ⦄ ∧ clmul.square a ⦃ r => elK r = elK a ^ 2 ⦄

/-- Single elements of K. -/
def InK : Prop := ∀ (a b : k.K) (s : k.Wide) (e : Array U64 4#usize) (i : Usize),
  elK k.K.ZERO = 0 ∧ elK k.K.ONE = 1 ∧ elK k.K.GENERATOR = gen ∧
  k.K.plus a b ⦃ r => elK r = elK a + elK b ⦄ ∧ k.K.times a b ⦃ r => elK r = elK a * elK b ⦄ ∧
  k.K.square a ⦃ r => elK r = elK a ^ 2 ⦄ ∧ k.K.power a e ⦃ r => elK r = elK a ^ wide e.val ⦄ ∧
  k.K.inverse a ⦃ r => elK r = Ring.inverse (elK a) ⦄ ∧ k.K.node i ⦃ r => elK r = nodeK i.val ⦄ ∧
  k.K.is_node a ⦃ r => (r = true ↔ Meets nodeK (elK a)) ⦄ ∧
  (i.val ≤ 15 → k.K.basis i a ⦃ r => elsK r.val = (List.range i.val).map fun j => lag nodeK i.val j (elK a) ⦄) ∧
  k.Wide.add_product s a b ⦃ r => sumK r = sumK s + elK a * elK b ⦄ ∧ k.Wide.reduce s ⦃ r => elK r = sumK s ⦄ ∧
  (∀ x : Slice U8, 32 ≤ x.val.length → k.K.decode x ⦃ r => elK r = kOf ((bytes x.val).take 32) ⦄) ∧
  (∀ out : alloc.vec.Vec U8, out.val.length + 32 ≤ Usize.max → k.K.encode a out ⦃ r => bytes r.val = bytes out.val ++ kBytes (elK a) ⦄) ∧
  ∀ st t j, Gives st t j → k.K.draw st ⦃ r st' => elK r = kOf (read t j 32) ∧ Gives st' t (j + 32) ⦄

/-- Item i under count becomes the sum over m of w[m] v[m size + i], and the other items stay. -/
def mixed {R : Type} [CommRing R] (v w : List R) (size count : ℕ) : List R :=
  v.mapIdx fun i x => if i < count then ∑ m ∈ Finset.range w.length, w.getD m 0 * v.getD (m * size + i) 0 else x

/-- Lists over K. The lists a and b have one length. -/
def ListsK : Prop := ∀ (out a b : Slice k.K) (s : k.K) (w : k.Wide), a.val.length = b.val.length →
  k.K.dot a b ⦃ r => elK r = dot (elsK a.val) (elsK b.val) ⦄ ∧
  k.Wide.add_dot w a b ⦃ r => sumK r = sumK w + dot (elsK a.val) (elsK b.val) ⦄ ∧
  (out.val.length = a.val.length → k.times_into out a b ⦃ r => elsK r.val = List.zipWith (· * ·) (elsK a.val) (elsK b.val) ⦄) ∧
  k.times_each a b ⦃ r => elsK r.val = List.zipWith (· * ·) (elsK a.val) (elsK b.val) ⦄ ∧
  k.square_into a b ⦃ r => elsK r.val = (elsK b.val).map (· ^ 2) ⦄ ∧
  k.scale_add a b s ⦃ r => elsK r.val = List.zipWith (fun x d => x + elK s * d) (elsK a.val) (elsK b.val) ⦄ ∧
  ∀ size count : Usize, 1 ≤ a.val.length → a.val.length ≤ 8 → count.val ≤ size.val →
    (a.val.length - 1) * size.val + count.val ≤ out.val.length →
    clmul.mix (.Blanket k.K.Insts.CoreConvertAsRefArrayU644 k.K.Insts.CoreConvertAsMutArrayU644) out a size count
      ⦃ r => elsK r.val = mixed (elsK out.val) (elsK a.val) size.val count.val ⦄

/-- The byte r is the element y of E. -/
def IsE (m : ℕ) (r : U8) (y : K) : Prop := r.val < 2 ^ m ∧ inE m r.val = y
/-- z holds the images of 1, z, ..., z^(m - 1), and zeros after them. -/
def ArePowers (m : ℕ) (z : Array k.K 8#usize) : Prop := elsK z.val = (List.range 8).map fun c => if c < m then zeta m ^ c else 0

/-- The field E, its points and weights, and its image in K. -/
def InE : Prop := (∀ n : Usize, small.Small.of n ⦃ e => IsSmall e (degree n.val) ⦄) ∧
  ∀ e m, IsSmall e m → k.K.powers e ⦃ ArePowers m ⦄ ∧ (∀ a x, IsE m a x →
    small.Small.double e a ⦃ r => IsE m r (zeta m * x) ⦄ ∧ small.Small.inverse e a ⦃ r => IsE m r (Ring.inverse x) ⦄ ∧
    (∀ b y, IsE m b y → small.Small.mul e a b ⦃ r => IsE m r (x * y) ⦄) ∧ k.K.embed e a ⦃ r => elK r = x ⦄ ∧
    (∀ (n : ℕ) (U : U32) (j : Usize), n < 2 ^ m → U.val < 2 ^ n → j.val < n → j.val < 32 →
      small.Small.phi_at e U j a ⦃ r => IsE m r (phi (pointE m) x U.val j.val) ⦄ ∧
      small.Small.lagrange_at e U j a ⦃ r => IsE m r (weight (pointE m) x U.val j.val) ⦄ ∧
      small.Small.lagrange e U j ⦃ r => IsE m r (weight (pointE m) 0 U.val j.val) ⦄) ∧
    ∀ (out v : Slice U64) (w : Usize), out.val.length = m * w.val → v.val.length = m * w.val →
      small.Small.add_scaled e out v w a ⦃ r => r.val.length = m * w.val ∧
        ∀ i < 64 * w.val, lane m w.val r.val i = lane m w.val out.val i + x * lane m w.val v.val i ⦄) ∧
    ∀ z (n : Usize) (planes : Slice U64) (w i : Usize), ArePowers m z → 1 ≤ n.val → n.val ≤ m → planes.val.length = n.val * w.val →
      i.val + 4 ≤ Usize.max → k.pack z n planes w i ⦃ r => elK r = ∑ a ∈ Finset.range 256 with 64 * i.val + a < 64 * w.val,
        gen ^ a * ∑ c ∈ Finset.range n.val, ((bit planes.val (64 * (c * w.val) + (64 * i.val + a))).toNat : K) * zeta m ^ c ⦄

/-- The word r is the residue y. -/
def IsQ (r : U32) (y : Fq) : Prop := r.val < q ∧ res r = y

/-- Residues, their points and weights. Slot s is the point -s. -/
def InQ : Prop := (∀ x : U64, fq.reduce_word x ⦃ r => r.val = x.val % q ⦄) ∧
  (∀ x e : U32, x.val < q → fq.power x e ⦃ r => IsQ r (res x ^ e.val) ⦄ ∧ fq.inverse x ⦃ r => IsQ r (Ring.inverse (res x)) ⦄) ∧
  ∀ (U : U32) (j s : Usize), j.val < 32 → s.val ≤ 32 →
    fq.phi_at U j s ⦃ r => IsQ r (phi pointQ (-s.val) U.val j.val) ⦄ ∧
    fq.lagrange_at U j s ⦃ r => IsQ r (weight pointQ (-s.val) U.val j.val) ⦄ ∧
    fq.lagrange U j ⦃ r => IsQ r (weight pointQ 0 U.val j.val) ⦄

/-- The words r are the element y of F. -/
def IsF (r : fq.F) (y : F) : Prop := Red r.val ∧ elF r = y

/-- The ring F. -/
def InF : Prop := IsF fq.F.ZERO 0 ∧ ∀ (a b : fq.F) (c : U32) (n : Usize), Red a.val → Red b.val → c.val < q →
  fq.F.plus a b ⦃ r => IsF r (elF a + elF b) ⦄ ∧ fq.F.minus a b ⦃ r => IsF r (elF a - elF b) ⦄ ∧
  fq.F.times a b ⦃ r => IsF r (elF a * elF b) ⦄ ∧ fq.F.scale a c ⦃ r => IsF r (elF a * inF (res c)) ⦄ ∧
  fq.F.embed c ⦃ r => IsF r (inF (res c)) ⦄ ∧ fq.F.is_node a ⦃ r => (r = true ↔ Meets nodeF (elF a)) ⦄ ∧
  (n.val ≤ 15 → fq.F.basis n a ⦃ r => RedF r.val ∧ elsF r.val = (List.range n.val).map fun j => lag nodeF n.val j (elF a) ⦄) ∧
  (∀ x y : Slice fq.F, RedF x.val → RedF y.val → x.val.length = y.val.length →
    fq.F.dot x y ⦃ r => IsF r (dot (elsF x.val) (elsF y.val)) ⦄) ∧
  ∀ st t i l j, Gives st t i → manyBelowQ t 11 i = some (l, j) → fq.F.draw st ⦃ r st' => nats r.val = l ∧ Gives st' t j ⦄

end Refine.SeedEngine
