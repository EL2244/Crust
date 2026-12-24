import HelpersCores.Statement.Signers
import Common.Tools.RingSlots
/-! # Outside helpers on cores: sums and single messages

Facts on values behind the ideal parts of `Statement.Signers`: the identity of section 1 of proofs/stored-value-cores.md, the sums of sections 3 and 4, and step 4 of the proof
for the messages of steps 2 and 3. Each claim is on one attempt and stands alone. No claim joins them to the game. `Single` draws the streams of the nonce afresh, where a carried
nonce keeps them over attempts. The rows of tags, of `W` and of masks have no claim on what they hide. -/
noncomputable section
namespace HelpersCores
open Classical Finset Function Common Common.KeyOnly
open Nunatak.Protocol (ModPair)
open NunatakCores (Profile Draw Chal up)
open NunatakCores.Plain (Widths Scene shift)
open Common.Slots

/-- **The stored value.** If `D` is that of step 3 of the batch, `V = 16 (m' - c'₀) + U' - 2 A (8 (m - c₀) + U)`, and `ψ' = 2 A ψ - 16 c t + p + V` for all `c`. -/
def Identity : Prop := ∀ (p : Profile) (w : Widths) (κ : Scene p) (A : Mat) (x : Draw p),
  let V := stored κ A x.items
  (κ.D = x.term A 0 + shift w A κ.arc κ.known → V = 16 • modq (x.masks.2 + κ.known.m' - w.c₀') + (up x.dither + modq κ.known.U') -
    2 • A.app (8 • modq (x.masks.1 + κ.known.m - w.c₀) + (up x.items.1.u + modq κ.arc.U))) ∧
  ∀ (s : Pair) (c : Chal), κ.low x s c = 2 • A.app (x.resp s c) - 16 • scale c (image A s) + StagedHelpers.offset A κ.arc.g + V

/-! ## Points and sums -/
section Points
variable {k ι M : Type} [Field k] [AddCommGroup M] [Module k M] {h : ℕ}
/-- The point at `x` of a sharing of degree `h`, from its coefficients. The value is `f 0`. -/
def pointAt (f : Fin (h + 1) → M) (x : k) : M := ∑ e, x ^ e.val • f e
/-- The Lagrange weight at 0 of `a` among `R`. -/
def weightAt (pt : ι → k) (R : Finset ι) (a : ι) : k := ∏ b ∈ R.erase a, pt b / (pt b - pt a)
end Points
/-- **Weights.** Weighted points of `h + 1` helpers add to the value, also under an additive map such as coordinate 0. Weighted products of `2h + 1` helpers add to the product. The
value and the points of `h` helpers fix each other point. -/
def Weights : Prop := ∀ (k ι M N P : Type) [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
  (h : ℕ) (pt : ι → k) (R : Finset ι) (f f' : Fin (h + 1) → M) (g : Fin (h + 1) → N), Injective pt →
  (#R = h + 1 → ∀ out : M →+ P, ∑ a ∈ R, out (weightAt pt R a • pointAt f (pt a)) = out (f 0)) ∧
  (#R = 2 * h + 1 → ∀ β : M →ₗ[k] N →ₗ[k] P, ∑ a ∈ R, weightAt pt R a • β (pointAt f (pt a)) (pointAt g (pt a)) = β (f 0) (g 0)) ∧
  (#R = h → (∀ a ∈ R, pt a ≠ 0 ∧ pointAt f (pt a) = pointAt f' (pt a)) → f 0 = f' 0 → ∀ x : k, pointAt f x = pointAt f' x)

/-- The values of one attempt among helpers `ι` and signers `J`, with the lock of one owner. -/
structure HandOff (L : Locks) (h : ℕ) (ι J : Type) where
  (pt : ι → Fq) (pt' : ι → L.E) (R panel : Finset ι)
  /-- Sharings of `ξ`, `x`, the placed bits of `W`, and the owner's keys. -/
  (xi : Fin (h + 1) → Vec 5 Fq) (x : Fin (h + 1) → Vec 6 Fq) (top : Fin (h + 1) → Fin L.n → L.E)
  (K : Fin (h + 1) → Fin 256 → L.F) (K' : Fin (h + 1) → Fin L.n → L.E)
  /-- The streams `r_{aj}(ξ)`, the values `V_{aj}` and the streams of both tags. -/
  (r : ι → J → Vec 5 Fq) (V : ι → J → Vec 6 Fq) (τ : ι → J → L.Tag)
  /-- The weighted shares `s_{1,j}` and `σ_j`, and the pads. -/
  (s : J → Vec 5 Fq) (σ : J → Fin 256 → L.F) (pad : J → Vec 5 Fq) (pad' : J → Vec 6 Fq) (pad'' : J → L.Tag)
  /-- The owner, its pair `(g, g')` and the told values. -/
  (owner : J) (g : L.Tag) (told : Value)
namespace HandOff
variable {L : Locks} {h : ℕ} {ι J : Type} [Fintype J] (D : HandOff L h ι J) (A : Mat) (p : Vec 6 Fq) (c : Chal)
def rowXi (a : ι) : Vec 5 Fq := weightAt D.pt D.R a • pointAt D.xi (D.pt a) - ∑ j, D.r a j
def rowV (a : ι) : Vec 6 Fq := weightAt D.pt D.R a • (pointAt D.x (D.pt a) - 2 • A.app (pointAt D.xi (D.pt a)) - p) - ∑ j, D.V a j
def rowTag (a : ι) : L.Tag :=
  (weightAt D.pt D.panel a • ∑ i, pointAt D.K (D.pt a) i * L.pack (pointAt D.xi (D.pt a), pointAt D.x (D.pt a)) i,
    weightAt D.pt' D.panel a * ∑ i, pointAt D.K' (D.pt' a) i * pointAt D.top (D.pt' a) i) - ∑ j, D.τ a j
def resp (j : J) : Vec 5 Fq := ∑ a ∈ D.R, D.r a j + 8 • scale c (D.s j)
def low (j : J) : Vec 6 Fq := 2 • A.app (D.resp c j) + ∑ a ∈ D.R, D.V a j
def lock (j : J) : L.Tag := ∑ a ∈ D.panel, D.τ a j + (StagedHelpers.along c (D.σ j), 0) + if j = D.owner then D.g - L.tag (D.K 0, D.K' 0) D.told else 0
end HandOff
/-- **Sums.** With true rows and shares and pads that cancel, the coordinator reads `ψ` and `ψ'`, and rows and locks for an owner add to its pair plus the tag of the true values less
the tag of the told ones. These are the sums of `Cell.real`, and for a corrupt owner they follow from its keys and from `ψ`, `ψ'` and `W`. -/
def Sums : Prop := ∀ (L : Locks) (ε : ℝ) (h : ℕ) (ι J : Type) [Fintype J] (D : HandOff L h ι J) (A : Mat) (p : Vec 6 Fq) (c : Chal) (s : Pair) (W : High),
  L.Ok ε → Injective D.pt → Injective D.pt' → #D.R = h + 1 → #D.panel = 2 * h + 1 → D.top 0 = L.top W →
  ∑ j, D.s j = modq s.1 → ∑ j, D.σ j = D.K 0 * L.pack (8 • modq s.1, 16 • A.app (modq s.1)) → ∑ j, D.pad j = 0 → ∑ j, D.pad' j = 0 → ∑ j, D.pad'' j = 0 →
  let ψ := D.xi 0 + 8 • scale c (modq s.1); let ψ' := D.x 0 - 16 • scale c (modq s.2); let t := image A s
  ∑ a ∈ D.R, D.rowXi a + ∑ j, (D.resp c j + D.pad j) = ψ ∧
  ∑ a ∈ D.R, (2 • A.app (D.rowXi a) + D.rowV A p a) + ∑ j, (D.low A c j + D.pad' j) - 16 • scale c t + p = ψ' ∧
  ∑ a ∈ D.panel, D.rowTag a + ∑ j, (D.lock c j + D.pad'' j) = D.g + L.tag (D.K 0, D.K' 0) ((ψ, ψ' + 16 • scale c t), W) - L.tag (D.K 0, D.K' 0) D.told

/-! ## Single messages -/
section Single
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
/-- The pad of `j` among honest signers. A stream is named by a digest and by the lower and the higher end, and `d j` names the digest of `j`. -/
def padOf {M : Type} [AddCommGroup M] (d : J → J) (P : J → J → J → M) (j : J) : M := ∑ l, if j < l then P (d j) j l else if l < j then -P (d j) l j else 0
variable (I J) in
/-- What is hidden: the streams and values `V_{aj}` between honest helpers `I` of `R` and honest signers `J`, and the streams of both pads. -/
abbrev Hidden := (I → J → Vec 5 Fq) × (I → J → Vec 6 Fq) × (J → J → J → Vec 5 Fq) × (J → J → J → Vec 6 Fq)
set_option synthInstance.maxSize 1000 in
instance : Fintype (Hidden I J) := inferInstanceAs (Fintype (_ × _ × _ × _))
variable (I J) in
/-- What rows and messages hide, less known terms: `L_a ξ(a)`, `L_a V(a)` and `8 c* s_{1,j}`, where each signer has a challenge of its own. -/
structure Inputs where (y : I → Vec 5 Fq) (v : I → Vec 6 Fq) (z : J → Vec 5 Fq)
variable (J) in
/-- Who has sent what: the digests `d₂`, the signers that took step 3, and the places on which a signer sent `ψ~'`, all of them after step 3. -/
structure Pattern where (d : J → J) (third : Set J) (sent : J → Set (Fin (6 * 256))) (all : ∀ j ∈ third, ∀ i, i ∈ sent j)
variable (A : Mat) (π : Pattern J) (u : Inputs I J)
/-- The rows, then `ψ~_j` with all `V_{aj}` from step 3, then `ψ~'_j`. -/
def messages (ω : Hidden I J) : ((I → Vec 5 Fq) × (I → Vec 6 Fq)) × (J → Vec 5 Fq × (I → Vec 6 Fq)) × (J → Vec 6 Fq) :=
  let ψ (j : J) := ∑ a, ω.1 a j + u.z j
  ((fun a => u.y a - ∑ j, ω.1 a j, fun a => u.v a - ∑ j, ω.2.1 a j),
    fun j => if j ∈ π.third then (ψ j + padOf π.d ω.2.2.1 j, fun a => ω.2.1 a j) else 0,
    fun j i => if i ∈ π.sent j then (2 • A.app (ψ j) + ∑ a, ω.2.1 a j + padOf π.d ω.2.2.2 j) i else 0)
/-- On one `d₂`, `ψ` once all took step 3 and `2 A ψ + V` on the places that all have sent. On any digests, the points of `V` once all took step 3. -/
def shown : Vec 5 Fq × Vec 6 Fq × (I → Vec 6 Fq) :=
  let One := ∀ j l, π.d j = π.d l; let All := ∀ j, j ∈ π.third; let ψ := ∑ a, u.y a + ∑ j, u.z j
  (if One ∧ All then ψ else 0, fun i => if One ∧ ∀ j, i ∈ π.sent j then (2 • A.app ψ + ∑ a, u.v a) i else 0, if All then u.v else 0)
end Single
/-- **Single messages** (step 4 of the proof, for `ξ`, `V`, `ψ~` and `ψ~'`). With an honest signer and uniform streams, rows and messages read the inputs only through the sums that
`shown` lists. Pattern and inputs are fixed before the streams. -/
def Single : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [LinearOrder J] [Nonempty J] (A : Mat) (π : Pattern J) (u u' : Inputs I J),
  shown A π u = shown A π u' → (unif (Hidden I J)).map (messages A π u) = (unif (Hidden I J)).map (messages A π u')
/-- **Values under pads** (the parts `e_{aj}` of step 1 and the locks of step 4). The messages read the values only through their sum, and only if all have sent on one digest. -/
def Padded : Prop := ∀ (J M : Type) [Fintype J] [LinearOrder J] [Nonempty J] [AddCommGroup M] [Fintype M] (d : J → J) (sent : Set J) (e e' : J → M),
  ((∀ j l, d j = d l) → (∀ j, j ∈ sent) → ∑ j, e j = ∑ j, e' j) → let view (e : J → M) (P : J → J → J → M) (j : J) := if j ∈ sent then e j + padOf d P j else 0
  (unif _).map (view e) = (unif _).map (view e')

/-! ## The release and the sizes -/
/-- **The release.** A uniform mask below `W` plus a uniform multiple of `W` below `W I` is uniform below `W I`. From `8 m̂ + u` follow `8 m_a + u_a`, which fits its row, and `m₀/W`. -/
def Release : Prop := ∀ (W I : ℕ) [NeZero W] [NeZero I],
  (unif (Fin I × Fin W)).map (fun x => x.2.val + W * x.1.val) = (unif (Fin (I * W))).map (·.val) ∧
  ∀ m < W, ∀ u < 8, ∀ j, let v := 8 * (m + W * j) + u; 8 * m + u = v % (8 * W) ∧ j = v / (8 * W) ∧ 8 * m + u < 2 ^ Nat.clog 2 (8 * W)
/-- **Sizes.** Seeds of 32 bytes and the second field are no easier to guess than an element of the first. The 6144 bits of `W` take 24 elements of 260 bits, or 40 at three bits
for each of 52 wires, and one fewer does not hold them. -/
def Sizes : Prop := 2 ^ 252 < q ^ 11 ∧ q ^ 11 < 2 ^ 253 ∧ 23 * 260 < 4 * 1536 ∧ 4 * 1536 ≤ 24 * 260 ∧ 5 * 52 = 260 ∧ 39 * (52 * 3) < 4 * 1536 ∧ 4 * 1536 ≤ 40 * (52 * 3)
end HelpersCores
