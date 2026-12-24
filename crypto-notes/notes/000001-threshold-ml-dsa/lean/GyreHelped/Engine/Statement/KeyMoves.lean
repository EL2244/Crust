import GyreHelped.Engine.Statement.Claims
/-! # Key generation's part of the coupling: moves of the key and offsets of the key shares

The proof of the engine couples the real game with the simulator's run (`toBare`) by a bijection on their draws, and in the
run that is planted it moves the key: the helpers' sharings of `s₁`, `s₂` and the bytes of `ρ` move by `Z_{C'}(x) Δ`, where `Z_{C'}`
is one at 0 and zero at the helpers `C'` (`zeroOn`) and `Δ` is the gap between the given key and the simulator's own, and each
honest holder's key `Kᵢ` moves by the gap to a fresh draw. These claims say what those moves do to the values that the
simulator reads or writes, in the forms that it uses (`planting`, `heldKey`, `keyOff`).

**One blind absorbs the change of the keys** (`Absorbs`). When the dealt keys move, the test of form would open other
combinations. Moving one honest helper's blind by `-∑_u δ^(u+1) ΔR_u`, for the coin `δ` of the test and the moves `ΔR_u` of the
dealt values, keeps both combinations at every helper, so every list of the test stays.

**Offsets of the key shares.** The bare layer gives holder `j` the share `Z(j') s₁`, with `Z` one at 0 and zero on the holders
`Cs'` (`Bare.vanishing`), and the simulator adds the offset `keyOff`, its own share less `Z(j')` times its own secret. So it
needs that a move of the secret by `Δ` moves each honest holder's share by `Z(j') Δ`. In setting A a holder's share is the
helper's point, and `Z_{C'}` on the helpers is `Z` on the holders (`OffsetA`). In setting B a holder's share interpolates the
helpers' masked points and its points of their masks; moving each helper's mask by `Z_{C'}(x_a) Δ Z` keeps every masked point and
moves each share by `Z(j') Δ` (`OffsetB`), and `Z` is a polynomial of degree below `T` that is zero at the corrupt holders, as
the moves of masks ask (`Deal.MaskMoves`).

**What the helpers hold of a key** (`HeldMoves`). If the honest helpers' points of holder `i`'s key at level `κ'` move by a
polynomial of degree below `κ' + h`, the key that the simulator reads through them (`heldKey`) moves by that polynomial, at
every point.

**The sealed points** (`PlantMoves`). If a helper's points of the bytes of `ρ`, of `s₁` and of `s₂` move by `z` times a gap, its
sealed points of `ρ` and of `t = A s₁ + s₂` move by `z` times the gap, as `planting` writes them.

**Two ties** join these to the moves of a batch. The move of one lane that a batch of key generation makes is `Z_{C'}` times the
change of the value (`LiftOne`). When the helpers' points move by `Z_{C'}` times gaps, the own secret and the key of the run move
by the gaps, and the offset `keyOff` of a share that moves by `Z(j')` times them stays (`SecretMoves`). -/
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-- **One blind absorbs the change of the keys.** Let the dealt key values move by `Dk` in the share form and `Dl l` in the form of
each level `l` of a list, and let helper `a₀`'s blind move by minus the combination of these moves at the coin `δ`, in the share
form and at those levels, the other blinds staying there. Then the share combination and the combination at each level of the list
stay. -/
def Absorbs : Prop := ∀ {S : Type} [AddCommGroup S] [Module Fq S] {N M ℓ d : ℕ} (F F' : Forms S N M ℓ d) (a₀ : Fin M)
    (δ : Ext Fq) (levels : List ℕ) (Dk : Fin N → Fin ℓ → Fin d → S) (Dl : ℕ → Fin N → Fin ℓ → Fin d → S),
  F'.key = F.key + Dk → (∀ l ∈ levels, F'.keyAt l = F.keyAt l + Dl l) →
  (∀ a, a ≠ a₀ → F'.blind a = F.blind a ∧ ∀ l ∈ levels, F'.blindAt l a = F.blindAt l a) →
  F'.blind a₀ = F.blind a₀ - combine 0 (flat Dk) (N * ℓ * d) δ →
  (∀ l ∈ levels, F'.blindAt l a₀ = F.blindAt l a₀ - combine 0 (flat (Dl l)) (N * ℓ * d) δ) →
  F'.shareComb δ = F.shareComb δ ∧ ∀ l ∈ levels, F'.levelComb l δ = F.levelComb l δ

/-- **Offsets, setting A.** Helper `j` is holder `j`, and `Z_{C'}` at helper `j` is `Z` at holder `j`: a move of the secret by `Δ`
that moves each helper's point by `Z_{C'}(x_j) Δ` moves each holder's share by `Z(j') Δ`. -/
def OffsetA : Prop := ∀ (p : Setup), p.Ok → p.settingA = true → ∀ (j : Fin p.M) (i : Fin p.N), j.val = i.val →
  zeroOn (p := p) p.C' (helperPt j) = Bare.vanishing p.Cs' (Layer.point i)

/-- **Offsets, setting B.** `Z` on the holders is a polynomial of degree below `T`, one at 0 and zero on `Cs'`, so at the corrupt
holders. If each helper's mask of value `v` moves by `Z_{C'}(x_a) Δ_v Z`, each holder's share of that value, from the same masked
points, moves by `Z(j') Δ_v`. -/
def OffsetB : Prop := ∀ (p : Setup), p.Ok →
  (∃ Z : Fq[X], Z.natDegree < p.T ∧ Z.eval 0 = 1 ∧ (∀ c ∈ p.Cs', Z.eval (helperPt c) = 0) ∧
    ∀ j : Fin p.N, Z.eval (helperPt j) = Bare.vanishing p.Cs' (Layer.point j)) ∧
  ∀ (y m : Fin p.M → ℕ → Fq) (Δ : ℕ → Fq) (j : Fin p.N) (v : ℕ),
    Deal.holderShare y (fun a v => m a v + zeroOn (p := p) p.C' (helperPt a) * Δ v * Bare.vanishing p.Cs' (Layer.point j)) v =
      Deal.holderShare y m v + Bare.vanishing p.Cs' (Layer.point j) * Δ v

/-- Coordinate `c` of element `a` of holder `i`'s key at level `l`, as helper `b` keeps it in run `r` from its last echo of key
generation (zero if it keeps none). -/
def levelCoord {p : Setup} {L : Layer.LockField} (expandA : Rho → Mat) (sl : Slots L) (ω : Table p L) (s : State p L)
    (r : Run p) (l : ℕ) (i : Fin p.N) (b : Fin p.M) (a : Fin L.ℓ) (c : Fin sl.d) : Fq :=
  ((helperHeld expandA sl ω s b r).map fun o => o.levels l i a c).getD 0

/-- **What the helpers hold of a key moves with their points.** If, at the honest helpers through which the simulator reads holder
`i`'s key at level `l`, each coordinate moves by a polynomial of degree below `l + h`, then the key read at any point moves by
the element with those polynomials' values there as coordinates. -/
def HeldMoves : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Slots L) (expandA : Rho → Mat) (ω ω' : Table p L)
    (s s' : State p L) (r r' : Run p) (l : ℕ) (i : Fin p.N) (P : Fin L.ℓ → Fin sl.d → Fq[X]),
  p.Ok → l ∈ p.levels → (∀ a c, (P a c).natDegree ≤ l + p.h - 1) →
  (∀ b ∈ p.J (l + p.h), ∀ a c,
    levelCoord expandA sl ω s r l i b a c = levelCoord expandA sl ω' s' r' l i b a c + (P a c).eval (helperPt b)) →
  ∀ x, heldKey expandA sl ω s r l i x = heldKey expandA sl ω' s' r' l i x + fun a => sl.elt fun c => (P a c).eval x

/-- **The sealed points move as `planting` writes them.** If a helper's points of the 32 bytes of `ρ`, of `s₁` and of `s₂` move by `z`
times gaps, its sealed points of `ρ` move by `z` times the bytes' gap, and those of `t = A s₁ + s₂` by `z` times `A` of the gap of
`s₁` plus that of `s₂`. -/
def PlantMoves : Prop := ∀ (z : Fq) (ρ Δρ : Fin 32 → Fq) (A : Mat) (s1 Δ1 : Vec 5 Fq) (s2 Δ2 : Vec 6 Fq),
  List.ofFn (fun b => ρ b + z * Δρ b) = (List.ofFn ρ).zipWith (fun a b => a + z * b) (List.ofFn Δρ) ∧
  List.ofFn (Gyre.Circuit.matAct A (s1 + z • Δ1) + (s2 + z • Δ2)) =
    (List.ofFn (Gyre.Circuit.matAct A s1 + s2)).zipWith (fun a b => a + z * b) (List.ofFn fun i => (A.app Δ1 + Δ2) i)

/-- **The move of one lane is `Z_{C'}` times the value.** The polynomial of degree at most `h` that is zero at the helpers `C'` and
`v` at the one lane, by which a batch of key generation moves a sharing (`Deal.lift`), is `Z_{C'} v`. -/
def LiftOne : Prop := ∀ (p : Setup), p.Ok → ∀ v y : Fq, (Deal.lift p.C' fun _ : Fin 1 => v).eval y = zeroOn (p := p) p.C' y * v

/-- **The secret moves with the helpers' points, and the offset of the key stays.** Let the points of `s₁`, `s₂` and the bytes of
`ρ` that the honest helpers `J (h + 1)` keep from batch 1 differ on two tables by `Z_{C'}(x_b)` times gaps `Δ₁`, `Δ₂` and `Δρ`. Then
the first part of the own secret moves by `Δ₁`, and the key of the run is that of the values at 0 moved by the gaps. If their kept
points of each `σᵢ` differ by `Z_{C'}(x_b)` times `Δσ` too, the own secret moves by `(Δ₁, Δσ)`, and a share of the key that moves by
`Z(j') (Δ₁, Δσ)` keeps its offset. -/
def SecretMoves : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Slots L) (expandA : Rho → Mat) (ω ω' : Table p L)
    (s s' : State p L) (r r' : Run p) (Δ₁ : Vec 5 Fq) (Δ₂ : Vec 6 Fq) (Δρ : Fin 32 → Fq) (Δσ : Fin p.N → Fin 256 → L.F),
  p.Ok → (∀ b ∈ p.J (p.h + 1), ∃ o o', batch1Out ω s b r = some o ∧ batch1Out ω' s' b r' = some o' ∧
    o.s1 = o'.s1 + zeroOn (p := p) p.C' (helperPt b) • Δ₁ ∧ o.s2 = o'.s2 + zeroOn (p := p) p.C' (helperPt b) • Δ₂ ∧
    o.rho = o'.rho + zeroOn (p := p) p.C' (helperPt b) • Δρ) →
  let own (f : Out1 Fq → Fq) : Fq := through (p.J (p.h + 1)) 0 fun b => ((batch1Out ω' s' b r').map f).getD 0
  let rho := rhoOf fun i => own (·.rho i) + Δρ i
  (ownSecret expandA sl ω s r).1 = (ownSecret expandA sl ω' s' r').1 + Δ₁ ∧
  keyOf expandA ω s r = ((rho, expandA rho), (expandA rho).app ((fun i => own (·.s1 i)) + Δ₁) + ((fun i => own (·.s2 i)) + Δ₂)) ∧
  ((∀ b ∈ p.J (p.h + 1), ∃ o o', helperHeld expandA sl ω s b r = some o ∧ helperHeld expandA sl ω' s' b r' = some o' ∧
      ∀ i k, sl.elt (o.sigma i k) = sl.elt (o'.sigma i k) + zeroOn (p := p) p.C' (helperPt b) • Δσ i k) →
    ownSecret expandA sl ω s r = ownSecret expandA sl ω' s' r' + (Δ₁, Δσ) ∧
    ∀ (j : Fin p.N) (key key' : Layer.KeyShare L p.N), key = key' + Bare.vanishing p.Cs' (Layer.point j) • (Δ₁, Δσ) →
      keyOff expandA sl ω s r j key = keyOff expandA sl ω' s' r' j key')
end GyreHelped.Engine.Key
