import MoulinUnaided.Statement.Programs
/-! # What the programs give

After the new draw, `i₀` holds the negative of all named shares plus values of a stated distribution, and all other
shares stay as named. Each claim speaks of one run that passes its tests. The key is the one before the tests of key
generation, whose bits are outputs here. The ideal signer pays for the tests. `MoulinUnaided.Statement.Outputs` carries
these claims to the ideal preprocessing of the scheme. -/
open Common Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
variable {G : Setup} {ι V : Type}

/-- The share of `h` that makes a value 0. -/
def stand (P : Finset (Party G)) (h : Party G) : Sh G →ₗ[Moulin.Fp] Moulin.Fp := share P h - value P
/-- Adds `a` to the masks, `α` to the key, and `α` times the true masks `v` to the products. -/
def Row.put (r : Row ι Moulin.Fp) (a v : ι → Moulin.Fp) (α : Moulin.F) : Row ι Moulin.Fp :=
  ⟨r.tie, r.mask + a, r.key + Moulin.coords α, fun l k => r.prod l k + Moulin.coords α l * v k⟩
/-- The row whose masks are tied to the values `v`, or are `v` if they are not tied, under the key `α`. -/
def Row.plus (r : Row ι Moulin.Fp) (v : ι → Moulin.Fp) (α : Moulin.F) : Row ι Moulin.Fp := r.put (v - r.tie) (v - r.tie) α
/-- The polynomial that is 1 at 0 and 0 at the corrupt parties of committee `ρ`. -/
def lag (F : Type) [CommRing F] [Inv F] (ρ : ℕ) (j : Party G) : F :=
  ∏ c ∈ G.on ρ ∩ G.C, (1 - node F (some j) * (node F (some c))⁻¹)
/-- The sharings with the value `k` at 0 that vanish at the corrupt receivers. -/
def curve (F : Type) [CommRing F] [Inv F] [AddCommGroup V] [Module F V] (ρ : ℕ) (k : V) (ψ : Fin 127 → V) (j : Party G) : V :=
  lag F ρ j • (k + ∑ e : Fin 127 with e.val + 1 + #(G.on ρ ∩ G.C) < G.t ρ, node F (some j) ^ (e.val + 1) • ψ e)
/-- The tags of `v` under the MAC key `tk`. -/
def tagged (tk : Fin 3 → Moulin.Fp) (v : KeyVec Moulin.Fp) : KeyVec Moulin.Fp := fun b => Moulin.coords (elem tk * elem (v b))
/-- The key vector of the key `s`. -/
def plain (r : Moulin.Proof.Row) (s : Pair) : KeyVec Moulin.Fp := .of (modP s) fun i => (gram' r s (i.castLE (by decide)) : ℤ)
/-- The key vector with its MAC key and its tags. -/
def whole (r : Moulin.Proof.Row) (s : Pair) (tk : Fin 3 → Moulin.Fp) : Auth Moulin.Fp := .of (plain r s) tk (tagged tk (plain r s))
/-- The values to which six masks of a key row are tied, and then its three bare masks. -/
def Auth.rowed (k : Auth Moulin.Fp) (b : Fin 982) : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 → Moulin.Fp :=
  Sum.elim (Sum.elim k.tk (tagged k.tk k.v b - k.tg b)) (k.v b)
/-- The entry with the masks `k` and the keys `α` added. -/
def Loading.plus (e : Loading Moulin.Fp) (k : Auth Moulin.Fp) (α : Fin 982 → Moulin.F) : Loading Moulin.Fp :=
  ⟨e.k + k, fun b => (e.key b).plus (k.rowed b) (α b)⟩
/-- The rows of share conversion with their values and keys added. -/
def Conversion.plus (x : Conversion Moulin.Fp) (base : Vec 5 Moulin.Fp) (mb : Fin 7 → Fin 3 → Moulin.Fp) (ω : Fin 4 → Fin 3 → Moulin.Fp) (α : Fin 7 → Moulin.F)
    (α' : Fin 4 → Moulin.F) : Conversion Moulin.Fp :=
  ⟨fun i => (x.tie i).plus (Sum.elim base (mb i)) (α i), fun i => (x.ω i).plus (ω i) (α' i)⟩
/-- Two bits as values. -/
def bitVals (b : Bool × Bool) : Fin 2 → Moulin.Fp := ![b.1.toNat, b.2.toNat]
/-- The vector `s₂ + q qm`. -/
def rest (s : Pair) (qm : Moulin.Proof.Quotient) : Vec 6 Moulin.Fp := fun c => (s.2 c : Moulin.Fp) + q * (qm c).val
/-- The rows of the bits and of the image, with their values and keys added. -/
def Image.plus (x : Image Moulin.Fp) (r : Moulin.Proof.Row) (s : Pair) (qm : Moulin.Proof.Quotient) (α : Moulin.F) (α' : Fin 256 × Fin 2 → Moulin.F) : Image Moulin.Fp :=
  ⟨x.bits.plus (bitVals (Moulin.Proof.bits r s)) α, fun i => (x.tz i).plus (meet (modP s).1 (rest s qm) i) (α' i)⟩
/-- The transform of the weighted sum of `x y*`, on plain values. -/
def slots (a b : Moulin.Fp) (x y : Both Moulin.Fp) : Fin 256 → Moulin.Fp :=
  a • ∑ j, poly (ntts x.1 * turned (ntts y.1)) j + b • ∑ j, poly (ntts x.2 * turned (ntts y.2)) j
/-- The one-hot bits of the cell of `r`. -/
def hots (gr : Moulin.Fp) : Fin 120 → Moulin.Fp := fun j => if gr.val / 2 ^ 37 = j then 1 else 0
/-- The MAC keys of an attempt's rows, and the mask `φ`. -/
abbrev Keys := Moulin.F × Moulin.F × (Fin 256 → Moulin.F) × (Fin 429 → Moulin.F) × Moulin.F
instance : Fintype Keys := inferInstance
/-- The bits of one block, with the coin and the mask of each of its four attempts. -/
abbrev Drawn := Block × (Fin 4 → Coin × Moulin.Fp)
instance : Fintype Drawn := inferInstance
/-- The masks, the late seed and the MAC keys of the rows of share conversion. -/
abbrev Moving := (Fin 7 → Fin 3 → Moulin.Fp) × (Fin 4 → Fin 3 → Moulin.Fp) × (Fin 7 → Moulin.F) × (Fin 4 → Moulin.F)
instance : Fintype Moving := inferInstance
/-- The values to which the row for the rejection test is tied, for the nonce `x` and the key mask `m`. -/
def gateOn (r : Moulin.Proof.Row) (m : KeyVec Moulin.Fp) (x : Pair) (gn : ℕ) (gr : Moulin.Fp) : TestMask → Moulin.Fp :=
  tested (modP x) (slots r.sc1 r.sc2 (modP x) m.s) m.gm (gn + gr)
/-- The cover rows, on the points of the mask `φ`. -/
def covers (c : Fin 429 → Row Unit Moulin.Fp) (vl : Moulin.F) (α : Fin 429 → Moulin.F) : Fin 429 → Row Unit Moulin.Fp :=
  fun i => (c i).plus (fun _ => ext (Moulin.coords vl) (spot i)) (α i)
/-- The rows of an attempt with their values and keys added. -/
def Attempt.plus (y : Attempt Moulin.Fp) (r : Moulin.Proof.Row) (m : KeyVec Moulin.Fp) (x : Pair) (gn : ℕ) (gr : Moulin.Fp) (mw : Fin 256 → Fin 3 → Moulin.Fp)
    (n : Keys) : Attempt Moulin.Fp :=
  ⟨y.test.plus (gateOn r m x gn gr) n.1, y.cell.plus (hots gr) n.2.1, fun i => (y.digit i).plus (mw i) (n.2.2.1 i),
    covers y.cover n.2.2.2.2 n.2.2.2.1⟩

/-- **A batch** gives uniform masks and MAC keys, and nonces, noise `E` and masks `r` from uniform bits. -/
def BatchGives : Prop := ∀ (G : Setup) (r : Moulin.Proof.Row) nb (P : Finset (Party G)) h (x : Script G) o, h ∈ P →
  x.out (batch r nb) = some o → x.True P (batch r nb) →
  (x.again P h (batch r nb) o).map (fun o' j => o'.map (share P j)) =
    (unif (Auth Moulin.Fp × (Fin 982 → Moulin.F) × (Fin 8 → Drawn) × (Tn → (Fin 256 → Fin 3 → Moulin.Fp) × Keys))).map
      fun (k, α, b, n) j => if j = h then let z := o.map (stand P h)
        ⟨z.entry.plus k α, fun i => (z.attempts i).map fun y =>
          y.plus r k.v (Moulin.Proof.slice (b i.1).1.nonce i.2) ((b i.1).2 i.2).1.gn ((b i.1).2 i.2).2 (n i).1 (n i).2⟩
      else o.map (share P j)
/-- **Key generation** gives a key with uniform digits, a uniform MAC key, true test bits and a sharing that is uniform but for the corrupt points, plus the named errors. -/
def KeygenGives : Prop := ∀ (G : Setup) (N : Named G) h o, G.Ok → h ∈ G.on N.ρ \ G.C → let P := G.on N.ρ
  let c := keygen G N.ρ N.g; let r := (G.cls N.ρ).row
  N.x.out c = some o → N.Fits P c (·.deal) N.x →
  (N.again P h c (·.deal) o).map (fun o' => ((fun j p => o'.deal.holds P N.off (some j) (.inl p) + o'.Δ p : Party G → Auth Moulin.Fp),
      fun j => (o'.move.map (share P j), o'.tee.map (share P j)))) =
    (unif (Signs × Moulin.Proof.Quotient × (Fin 3 → Moulin.Fp) × (Fin 127 → Auth Moulin.Fp) × Moving × Moulin.F × (Fin 256 × Fin 2 → Moulin.F))).map
      fun (e, qm, tk, ψ, (mb, ω, α, α'), β, β') =>
      let s := keyOf e; let u := o.deal.holds P N.off
      (fun j => (fun p => u (some j) (.inl p) + o.Δ p) + curve Moulin.Fp N.ρ (whole r s tk - fun p => u none (.inl p) + o.Δ p) ψ j,
        fun j => if j = h then ((o.move.map (stand P h)).plus (modP s).1 mb ω α α', (o.tee.map (stand P h)).plus r s qm β β')
          else (o.move.map (share P j), o.tee.map (share P j)))
/-- **Resharing** gives uniform masks with a sharing that is uniform but for the corrupt points, plus the named errors. -/
def ReshareGives : Prop := ∀ (G : Setup) (N : Named G) (P : Finset (Party G)) h o, G.Ok → h ∈ P → let c := reshare G N.ρ N.g
  N.x.out c = some o → N.Fits P c (·.deal) N.x →
  (N.again P h c (·.deal) o).map (fun o' => ((fun j p => o'.deal.holds P N.off (some j) (.inl p) : Party G → Auth Moulin.Fp),
      fun j => (o'.entry.map (share P j), o'.move.map (share P j)))) =
    (unif (Auth Moulin.Fp × (Fin 982 → Moulin.F) × (Fin 127 → Auth Moulin.Fp) × Moving)).map fun (k, β, ψ, mb, ω, α, α') => let u := o.deal.holds P N.off
      (fun j => (fun p => u (some j) (.inl p)) + curve Moulin.Fp N.ρ (k - fun p => u none (.inl p)) ψ j,
        fun j => if j = h then ((o.entry.map (stand P h)).plus k β, (o.move.map (stand P h)).plus k.v.s.1 mb ω α α')
          else (o.entry.map (share P j), o.move.map (share P j)))
/-- The wide masks of `i₀` lie on a uniform sharing modulo `q` that keeps what was dealt to corrupt receivers. That the
masks are Gaussian is the rule of the redraw and no result. The engine's theorem pays for the sampler in its factor. -/
def WideGives : Prop := ∀ (G : Setup) (x : WideInputs G) h ρ, G.Ok →
  (x.redraw h ρ).map (fun x' => (x'.wide, fun j i => x'.at (G.t ρ) j (some i))) = do
    let wm ← each _ fun _ => gauss sW; let wb ← each _ fun _ => gauss sW; let ψ ← unif (Fin 127 → Mv Fq)
    pure (update x.wide h (wm, wb), fun j i => x.at (G.t ρ) j (some i) +
      if j = h then curve Fq ρ (Mv.modq (wm, wb) - (x.wide h).modq) ψ i else 0)
def Untied : Prop := ∀ (G : Setup) (x : Script G),
  (∀ r nb o, x.out (batch r nb) = some o → (∀ b a, (o.entry.key b).tie (.inr a) = 0) ∧ ∀ i, ∀ y ∈ o.attempts i, i.1.val < nb ∧
    (∀ g, (y.digit g).tie = 0) ∧ ∀ l : Fin 3, (y.cover (l.castLE (by decide))).tie = 0) ∧
  (∀ ρ g o, x.out (keygen G ρ g) = some o → (∀ i a, (o.move.tie i).tie (.inr a) = 0) ∧ (∀ i, (o.move.ω i).tie = 0) ∧
    ∀ P off, x.True P (keygen G ρ g) → o.deal.Y = said g (o.deal.holds P off none)) ∧
  ∀ ρ g o, x.out (reshare G ρ g) = some o → (∀ b a, (o.entry.key b).tie (.inr a) = 0) ∧
    (∀ i a, (o.move.tie i).tie (.inr a) = 0) ∧ (∀ i, (o.move.ω i).tie = 0) ∧
    ∀ P off, x.True P (reshare G ρ g) → o.deal.Y = said g (o.deal.holds P off none)
end MoulinUnaided.Box
