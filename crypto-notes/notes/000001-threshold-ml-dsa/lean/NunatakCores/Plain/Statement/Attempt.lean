import NunatakCores.Statement.Attempt
import Wrapped.Statement
import Nunatak.Statement.Attempt
/-! # Cores with the hash left alone: one attempt

The values of one attempt with short masks, and Lemmas 2 to 4 of proofs/nunatak-plain-cores.md, section 3. Profile, items and draws
are those of `NunatakCores.Statement.Attempt`. Of the profile, `r` plays no part, `r₂` stands for `b₂`, and the rule for a block reads `D` in
the place of `J`, which `D` fixes. One honest signer `h` is hidden. The masks of a draw are `m̂ = m_h + m₀` and `m̂' = m'_h + m'₀`. The
adversary names the sums of the masks and dithers of all other signers, in their ranges.

Lemmas 3 and 4, for one attempt, are two of the four premises of the shared lemma on wrapped responses (`Wrapped`), for the instance `prep`. Lemma 1 of
proofs/nunatak-plain-cores.md, on the circuit of a batch, is left out: the range of the lift is a premise on the profile. -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal

/-- What the profile adds in this form. `admits` is the further public test on the challenge, or no test. It reads `c` alone, which `w₁` and
the message fix. -/
structure Widths where
  (T W I W' I' : ℕ) (c₀ : Vec 5 ℤ) (c₀' : Vec 6 ℤ) (admits : Chal → Prop)
namespace Widths
variable (w : Widths)
def R : ℤ := w.T * (w.W - 1) + w.W * (w.I - 1)
def R' : ℤ := w.T * (w.W' - 1) + w.W' * (w.I' - 1)
/-- `m̂` is uniform on `[0, W I)` and `m̂'` on `[0, W' I')`. -/
def masks : PMF Pair := do pure (← boxInt 5 0 (w.W * w.I - 1), ← boxInt 6 0 (w.W' * w.I' - 1))
/-- **Mask**: the secret `m̂` and the error `-m̂'`, which is the error of proofs/nunatak-plain-cores.md (section 4) up to a public shift. -/
def mask : PMF Pair := (fun m => (m.1, -m.2)) <$> w.masks
/-- A sum over the `T - 1` other signers of values in `[0, n]`. -/
def Others {k : ℕ} (n : ℤ) (v : Vec k ℤ) : Prop := ∀ i, 0 ≤ v i ∧ v i ≤ (w.T - 1) * n
end Widths
variable (p : Profile) (w : Widths)
/-- The public remainder `ϱ = 16 D - J q/2^b₂` for `J = ⌊2^b₂ · 16 D/q⌉`. -/
def rest (D : Fq) : ℚ := 16 * D.val - round (2 ^ p.r₂ * (16 * D.val : ℚ) / q) * (q / 2 ^ p.r₂ : ℚ)
/-- The bounds that the proofs read. Section 1 of proofs/nunatak-plain-cores.md also asks that 9 divide `W I` and `W' I'`. No proof of a bound reads this, but for narrow masks the
terms of Mask are large, and only `Widens` and `OwnInstance`, which ask for it, bring Mask to ML-DSA-65's own instance. No bound here says that an
attempt ever passes. The last clause is not among the conditions on the profile in that section. It brings the chance that a uniform view passes under the 0.19 of the shared lemma.
Among widths that 9 divides, and for `T ≥ 2`, it excludes `W' = 1` with `I' = 9` at `T ≤ 3` alone. -/
structure Ok : Prop where
  sizes : 1 ≤ w.T ∧ 1 ≤ w.W ∧ 1 ≤ w.I ∧ 1 ≤ w.W' ∧ 1 ≤ w.I'
  range : ∀ v ξ ω i, let n := p.lift v ξ ω i
    (n : Fq) = ξ i ∧ -(p.below i : ℤ) ≤ n ∧ n < q + p.above i
  range' : ∀ v v' (D : Vec 6 Fq) ξ ω i, let n := p.lift' v v' (fun i => (D i).val) ξ ω i
    (n : Fq) = ξ i + 16 * D i ∧ rest p (D i) - p.below' i ≤ n ∧ n < rest p (D i) + q + p.above' i
  rare : 188 ≤ 16 * w.R' + 15 * w.T

/-! ## What is public of an attempt -/
/-- What stands once `g` shows: the adversary's late values for the rule, the sum of the other signers' `u_j`, and `g`. -/
structure Arc where (late : p.Named) (U : Vec 5 ℤ) (g : Vec 5 (ZMod 8))
/-- What is public of a nonce. -/
structure Born where (first : p.Named) (arc : Option (Arc p))
/-- What is public of the items of an attempt. -/
structure Start where (born : Born p) (named : p.Slot → p.Named)
/-- What the adversary names before a pass: the sums of the other signers' `m_j`, `m'_j` and `u'_j`, and late values for blocks. -/
structure Known where (m : Vec 5 ℤ) (m' U' : Vec 6 ℤ) (late : p.Named)
/-- What is public of an attempt when it is settled. -/
structure Scene where (first : p.Named) (arc : Arc p) (named : p.Slot → p.Named) (known : Known p) (D : Vec 6 Fq)

variable {p}
def Known.Valid (ν : Known p) : Prop := w.Others (w.W - 1) ν.m ∧ w.Others (w.W' - 1) ν.m' ∧ w.Others 15 ν.U'
/-- `D - D°`, where `D° = A ((ξ - u)/8 - m̂) + m̂' + (u' - ξ')/16` is `Draw.term A 0`. It reads `g` and the named values. -/
def shift (A : Mat) (a : Arc p) (ν : Known p) : Vec 6 Fq :=
  A.app ((8⁻¹ : Fq) • (up a.g - modq a.U) + modq (w.c₀ - ν.m - fun _ => (G : ℤ))) + modq (ν.m' - w.c₀' + fun _ => 261888) +
    (16⁻¹ : Fq) • modq ν.U'
/-- The rounding `g = U - n` modulo 8 of a nonce. -/
def arcOf (x : Nonce p) (late : p.Named) (U : Vec 5 ℤ) : Vec 5 (ZMod 8) := x.arc late fun i => U i
/-- A nonce, given what is public of it: one `u` gives `g`. -/
def Born.again (B : Born p) : PMF (Nonce p) := match B.arc with
  | none => newNonce B.first
  | some a => do
    let ξ ← unif (Vec 5 Fq); let ω ← p.coins B.first ξ
    pure ⟨ξ, ω, fun i => a.g i - a.U i + p.lift a.late ξ ω i⟩
/-- The masks and the dither of an attempt. -/
def onItems (X : Items p) : PMF (Draw p) := do pure ⟨X, ← w.masks, ← unif High⟩
namespace Start
variable (σ : Start p) (A : Mat)
/-- Items drawn afresh. -/
def fresh : PMF (Items p) := do pure (← σ.born.again, ← each _ fun b => newCore (σ.named b))
/-- A draw whose `ξ'` is set last, by the equation `ξ'/16 = A (ξ - u)/8 - b + u'/16 - D°`. -/
def solved (masks : Pair) (b own : Vec 6 Fq) : PMF (Draw p) := do
  let x ← σ.born.again; let u' ← unif High
  pure ⟨(x, ← planted σ.named ((16 : Fq) • (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - b - own) + up u')), masks, u'⟩
/-- The draw behind `D°`. -/
def behind (own : Vec 6 Fq) : PMF (Draw p) := do let m ← w.masks; σ.solved A m (image A (m.1, -m.2)) own
/-- The same with `b` in place of `A m̂ - m̂'`. It has no masks. -/
def probe (own b : Vec 6 Fq) : PMF (Draw p) := σ.solved A 0 b own
end Start

namespace Scene
variable (κ : Scene p) (A : Mat)
def start : Start p := ⟨⟨κ.first, some κ.arc⟩, κ.named⟩
def Valid : Prop := w.Others 7 κ.arc.U ∧ κ.known.Valid w
/-- `D°`. -/
def own : Vec 6 Fq := κ.D - shift w A κ.arc κ.known
/-- Step 4: `w₁`. -/
def top (x : Draw p) : High := fun i =>
  let core := x.items.2 (p.slot i)
  x.dither i + κ.known.U' i - p.lift' (κ.named (p.slot i)) κ.known.late (fun i => (κ.D i).val) core.xi core.coins i
/-- Step 7: `ψ' = ξ' + 16 D - 16 c s₂`. -/
def low (x : Draw p) (s : Pair) (c : Chal) : Vec 6 Fq := x.xi' + (16 : Fq) • κ.D - (16 : Fq) • scale c (modq s.2)
def view (x : Draw p) (s : Pair) (c : Chal) : View := (κ.top x, κ.low x s c, x.resp s c)
/-- **Test**: (T1) to (T4) with `β = 196`, `γ₂ = 261888` and `B = 524091`, and the profile's further test. -/
def Test (t : Vec 6 Fq) (c : Chal) (v : View) : Prop :=
  let ψ' (i : Fin (6 * 256)) : ℤ := (v.2.1 i).val; let ψ (i : Fin (5 * 256)) : ℤ := (v.2.2 i).val
  let V (i : Fin (6 * 256)) : ℤ := ψ' i + (v.1 i).val - 8 * G
  let up (i : Fin (6 * 256)) : ℤ := V i / 16 + w.c₀' i
  let dn (i : Fin (6 * 256)) : ℤ := -((15 * w.T - V i) / 16) - (w.R' - w.c₀' i)
  (∀ i, rest p (κ.D i) + p.above' i + 16 * 196 ≤ ψ' i ∧ ψ' i < rest p (κ.D i) + q - p.below' i - 16 * 196) ∧
  (∀ i, -(261888 - 196) < dn i ∧ up i < 261888 - 196) ∧
  #{i | 261888 < up i + scale c (Common.low t) i ∨ dn i + scale c (Common.low t) i ≤ -261888} ≤ 55 ∧
  (∀ i, max (p.above i + 8 * 196 : ℤ) (8 * (G + w.R - w.c₀ i - 524091) + 7 * w.T) ≤ ψ i ∧
    ψ i < min (q - p.below i - 8 * 196 : ℤ) (8 * (G - w.c₀ i + 524091) - 6)) ∧ w.admits c
/-- The nonce `y = (ξ + g - U)/8 - G - m + c₀` modulo `q`. -/
def nonce (x : Draw p) : Vec 5 Fq := (8⁻¹ : Fq) • (x.items.1.xi + up κ.arc.g - up x.items.1.u - modq κ.arc.U) +
  modq (w.c₀ - x.masks.1 - κ.known.m - fun _ => (G : ℤ))
/-- Step 5, from the view and what the release shows of `h`. -/
def signature (t : Vec 6 Fq) (ct : Bytes) (c : Chal) (v : View) (rel : Vec 5 ℤ) : Sig :=
  let z : Vec 5 Fq := modq fun i => ((v.2.2 i).val + (κ.arc.g i).val - (rel i + 8 * κ.known.m i + κ.arc.U i)) / 8 - G + w.c₀ i
  ⟨ct, z, fun i => highBits (A.app z - scale c (scaleUp (high t))) i ≠ v.1 i⟩
variable (H : Bytes → Out)
/-- What an attempt shows on `μ`, with its signature if it passes. -/
def settled (s : Pair) (mu : Bytes) (x : Draw p) : Outcome × Option Sig :=
  let c := Wrapped.chal H mu (κ.top x); let v := κ.view x s c
  if κ.Valid w ∧ κ.Test w (image A s) c v then
    ((v, some x.release), some (κ.signature w A (image A s) (take 48 (H (mu ++ w1Encode v.1))) c v x.release))
  else ((v, none), none)
/-- **Fit.** It reads `t` and a stock signature, and no key. -/
def fit (t : Vec 6 Fq) (σ : Sig) : PMF (Option Outcome) := do
  let u ← unif (Vec 5 (ZMod 8)); let m ← w.masks; let u' ← unif High
  let c := sampleInBall (H σ.ct); let r := A.app σ.z - scale c t
  let ψ : Vec 5 ℤ := fun i => 8 * (centred σ.z i + m.1 i + κ.known.m i + G - w.c₀ i) + ((u i).val + κ.arc.U i) - (κ.arc.g i).val
  let ψ' : Vec 6 ℤ := fun i => 16 * (lowBits r i + m.2 i + κ.known.m' i - w.c₀' i) + ((u' i).val + κ.known.U' i) + 8 * G -
    (highBits r i).val
  let v : View := (highBits r, modq ψ', modq ψ)
  pure (if (∀ i, 0 ≤ ψ i ∧ ψ i < q) ∧ (∀ i, 0 ≤ ψ' i ∧ ψ' i < q) ∧ κ.Valid w ∧ κ.Test w t c v
    then some (v, some fun i => 8 * m.1 i + (u i).val) else none)
end Scene

variable (p) in
/-- An attempt that is drawn when it is settled, as a preprocessing of the shared lemma. Each attempt has a record of its own, and
its whole view shows at once. -/
abbrev prep : Wrapped.Prep where
  Kn := Scene p
  Pub := Unit
  Arg := Unit
  View := View
  Rel := Vec 5 ℤ
  Early := View
  Late := Unit
  pub _ := pure ()
  zero := 0
  early v := v
  late _ := ()
  high v := v.1
  Passes κ _ t c v := κ.Valid w ∧ κ.Test w t c v
  masks := w.mask
  view H A s κ _ _ mu b := (fun x => κ.view x s (Wrapped.chal H mu (κ.top x))) <$> κ.start.probe A (κ.own w A) b
  real H A s κ _ _ mu := κ.settled w A H s mu <$> κ.start.behind w A (κ.own w A)
  fit H A t κ _ _ σ := κ.fit w A H t σ

/-! ## The claims -/
/-- The rounding of a new nonce is uniform, whatever late values are named, and given it the nonce is `again`. -/
def Rounding : Prop := ∀ (p : Profile) (first late : p.Named) (U : Vec 5 ℤ),
  (newNonce first).map (fun x => (arcOf x late U, x)) = (unif _).bind fun g => (Born.again ⟨first, some ⟨late, U, g⟩⟩).map (g, ·)
/-- On fresh items `D°` is uniform, and given it the draw is `behind`. -/
def Behind : Prop := ∀ (p : Profile) (w : Widths) (σ : Start p) (A : Mat),
  (σ.fresh >>= onItems w).map (fun x => (x.term A 0, x)) = (unif _).bind fun d => (σ.behind w A d).map (d, ·)
/-- **Lemma 2 (a pass is a stock signature).** If Test passes, FIPS 204's loop on the nonce `y` passes and gives the triple of step 5,
and `y` lies in the standard's range. -/
def StockPass : Prop := ∀ (p : Profile) (w : Widths) (κ : Scene p) (A : Mat) (H : Bytes → Out) (s : Pair) (mu : Bytes) (σ : Sig),
  Ok p w → Short s → ∀ x ∈ (κ.start.behind w A (κ.own w A)).support, (κ.settled w A H s mu x).2 = some σ →
  fixed (V := fun _ => Out) H (Nunatak.stockOn call A s mu (κ.nonce w x)) = pure (some σ) ∧ size (centred (κ.nonce w x)) < 524288
/-- **Lemmas 3 and 4.** `Fit` is Lemma 3: a passing outcome has `κ₀ = (2^23/q)^1280` times the chance that a stock pass signs and fits.
`Uniform` is Lemma 4 for one attempt. `Masks` says that view and verdict read the masks through `b` alone, and `Rare` that a uniform view
passes with chance at most 0.19. -/
def Meets : Prop := ∀ (p : Profile) (w : Widths), Ok p w → (prep p w).Masks ∧ (prep p w).Uniform ∧ (prep p w).Fit ∧ (prep p w).Rare
/-- **Lemma 4, on items.** A true `b` gives the draw behind `D°` up to its masks, and a uniform `b` makes items and dither fresh and
independent. Items that are opened in an adaptive order are the claim `Detached` on the game. -/
def Probes : Prop := ∀ (p : Profile) (w : Widths) (σ : Start p) (A : Mat) (own : Vec 6 Fq),
  (w.mask.bind fun e => σ.probe A own (image A e)) = (σ.behind w A own).map (fun x => { x with masks := 0 }) ∧
  (unif _).bind (σ.probe A own) = (σ.fresh >>= onItems w).map fun x => { x with masks := 0 }
/-- Check shows no dither in this form. On a true low part that meets (T1), `u'` is a function of shown values anyway. -/
def DitherShown : Prop := ∀ (p : Profile) (w : Widths) (κ : Scene p) (s : Pair) (x : Draw p) (o : Out), Ok p w → Short s →
  let ψ' := κ.low x s (sampleInBall o)
  (∀ i, rest p (κ.D i) + p.above' i + 16 * 196 ≤ (ψ' i).val ∧ (ψ' i).val < rest p (κ.D i) + q - p.below' i - 16 * 196) →
  ∀ i, x.dither i = κ.top x i - κ.known.U' i + down 16 ψ' i
/-- Nine times uniform values on `[0, n]` and `[0, n']`, with shifts. -/
def beyond (n n' : ℕ) : PMF Pair := do
  let v ← boxInt 5 0 n; let v' ← boxInt 6 0 n'
  pure (fun i => 9 * v i + 4, fun i => -9 * v' i - 4)
/-- If 9 divides `W I` and `W' I'`, the masks are a stock key plus an independent value. -/
def Widens : Prop := ∀ (w : Widths) (n n' : ℕ), w.W * w.I = 9 * (n + 1) → w.W' * w.I' = 9 * (n' + 1) → w.mask = conv Stock.key (beyond n n')
end NunatakCores.Plain
