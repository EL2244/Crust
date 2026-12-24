import MoulinCores.Statement.Numbers

/-! # Serac: the profile and the ideal steps

The signer runs over ideal steps: key generation, the functionality for cores (proofs/cores.md, section 1), the outputs of the batches
for nonces and kits, Mask and Release. The *vault* holds all secret values of these steps, with the noise that honest signers
draw. It answers the calls `Ask` and tests no rule. The file `Signers` says when honest signers and the functionality make these calls.

In each of the following points the model differs from proofs/serac.md, and the adversary sees more or names more.

* It sees each honest term `d_j` whole, where section 1 of proofs/cores.md shows its cells. So no attempt is void, and the set `C⁺` plays no part.
* The dither `U'` is its hidden part. The parts that the adversary sees are added to the values `R` and `υ`, which it names.
* A block has a residue at each place, of which an attempt reads those of its slot. A spoil shows them all.
* Points of degree `f` enter through sums alone. A signer's weighted point of a nonce is `λ_j k x + b_j`, and the adversary names all `λ_j`
  and `b_j`, with `∑ λ_j = 1` over the honest signers (`Points`). Release shows `∑ y_j + c s₁`, the sum of the honest `z_j` less `c` times known points.
* It may move the centre of an honest signer's noise by any real vector `δ`. The theorem of proofs/serac.md has `δ = 0`, and section 2 of proofs/serac-keys.md reads a
  sampler as such a move.
* Check shows the dither whenever the true low part lies in the window. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical

/-- What is fixed outside the protocol. A *crew* stands for a signer set `S` with its preparers. An attempt has one block in each
*slot*, and the slots are opened in the stages 0 to `last`. -/
structure Profile where
  (N f T k r r₂ slots last : ℕ)
  /-- The deviations of a signer's noise on the two parts. -/
  dev : ℝ × ℝ
  (Crew Named Coins : Type)
  [named : Inhabited Named] [coined : Inhabited Coins]
  signers : Crew → Finset (Fin N)
  slot : Place → Fin slots
  stage : Fin slots → ℕ
  openers : Crew → Fin slots → Finset (Fin N)
  /-- The range `(κ'⁻, κ'⁺)` at each place. -/
  (below above : Place → ℕ)
  /-- The hidden coins of a new block, given the adversary's values and the residues. -/
  coins : Named → Vec 6 Fq → PMF Coins
  /-- The rule that picks the lift. It reads the adversary's values at the birth of the block and at the rounding, `J`, the residues and
  the coins. It reads no key and no dither. -/
  lift : Named → Named → Vec 6 ℕ → Vec 6 Fq → Coins → Place → ℤ
attribute [instance] Profile.named Profile.coined

namespace Profile
variable (p : Profile)
abbrev Party := Fin p.N
abbrev Slot := Fin p.slots
/-- `Γ J` for the cell `Γ = (q - 1)/2^r`. -/
def moved (J : Vec 6 ℕ) : Vec 6 Fq := fun i => ((q - 1) / 2 ^ p.r * J i : ℕ)
/-- All entries of `J` lie in `ℤ/2^r` and are multiples of `2^(r - r₂)`. -/
def OnGrid (J : Vec 6 ℕ) : Prop := ∀ i, J i < 2 ^ p.r ∧ 2 ^ (p.r - p.r₂) ∣ J i
/-- The window `[κ'⁺ + 16 β, q - κ'⁻ - 16 β)`. -/
def Inside (i : Place) (v : Fq) : Prop := p.above i + 16 * 196 ≤ v.val ∧ v.val + p.below i + 16 * 196 < q
/-- `h₀ = max(1, T - f)`. -/
def sure : ℕ := max 1 (p.T - p.f)
/-- The bounds on a profile that the proof reads. Both kinds of key are cases: all of `S` open each block, or runs of signers do. The rule
that any two signers open a block together is not read. -/
structure Ok : Prop where
  scale : p.k = 320 ∨ p.k = 384 ∨ p.k = 480
  sizes : p.f + 1 ≤ p.T ∧ p.T ≤ 256 ∧ ∀ c, #(p.signers c) = p.T
  widths : (deviation p.k p.sure).1 ≤ p.dev.1 ∧ (deviation p.k p.sure).2 ≤ p.dev.2
  stages : ∀ b, p.stage b ≤ p.last
  openers : ∀ c b, p.openers c b ⊆ p.signers c ∧ p.f + 1 ≤ #(p.openers c b)
  places : ∀ c, ∀ j ∈ p.signers c, 768 ≤ #{i | j ∈ p.openers c (p.slot i)}
  /-- The lift is a rounding in range. A residue in `[κ'⁺, q - κ'⁻)` is then its own lift. -/
  range : ∀ v v' J ξ ω i, p.OnGrid J → let n := p.lift v v' J ξ ω i
    (n : Fq) = ξ i + 16 * p.moved J i ∧ -(p.below i : ℤ) ≤ n ∧ n < q + p.above i
end Profile

/-- A batch and an index in it. Attempts, nonces and kits have such names. -/
abbrev Name := ℕ × ℕ
/-- The dither `U'`, with entries in `[0, 16)`. -/
abbrev Dither := Vec 6 (ZMod 16)
variable (p : Profile)
/-- A block is named by the attempt for which it was made, and its slot. -/
abbrev Block := Name × p.Slot
/-- The weighted points of a nonce: signer `j` holds `unit j * k x + base j`. -/
structure Split where (unit : p.Party → Short) (base : p.Party → Vec 5 Short)
/-- What an attempt names: its honest signers `H`, its nonce with the points, and the birth of the block in each slot. -/
structure Plan where (honest : Finset p.Party) (nonce : Name) (split : Split p) (born : p.Slot → Name)
/-- The message and all values that a signer was told, with the challenge `c*` that they fix and the kit. -/
structure View where
  msg : Bytes
  /-- The reported `w₁`. -/
  top : High := 0
  chal : Chal := 0
  /-- The reported `ψ'` on the stages so far, and zeros elsewhere. -/
  low : Vec 6 Fq := 0
  kit : Name := 0
  /-- The reported masked number `D`. -/
  mask : Fp := 0

/-- The calls of the ideal steps. -/
inductive Ask
  /-- Key generation. -/
  | key
  /-- A new nonce, with the known pieces of `r`. It shows `e_u`. -/
  | nonce (n : Name) (known : Pieces (Fin 256 → Short))
  /-- A new kit, with the known pieces of `r̂`. -/
  | kit (κ : Name) (known : Pieces Fp)
  /-- Step 2 for one new block. -/
  | block (b : Block p) (v : p.Named)
  /-- Step 3: the dither of an attempt. -/
  | start (a : Name) (plan : Plan p)
  /-- Step 3: an honest entry. It shows `d_j`. The value `R` counts at the last entry alone, and `δ` moves the centre of the noise. -/
  | enter (a : Name) (j : p.Party) (R : Vec 6 Fq) (δ : Vec 5 ℝ)
  /-- Step 4. -/
  | round (a : Name) (J : Vec 6 ℕ) (υ : High) (v : p.Named)
  /-- Step 5: a spoil shows a block, or the dither of an attempt. It shows no nonce, since a batch of attempts holds no share of one. -/
  | spoilBlock (b : Block p) | spoilDither (a : Name)
  /-- Step 6 on some slots. -/
  | top (a : Name) (slots : Finset p.Slot)
  /-- Step 6 at the call that settles the attempt. -/
  | settle (a : Name) (msg : Bytes)
  /-- Step 7 on some slots. -/
  | low (a : Name) (slots : Finset p.Slot) (c : Chal)
  | mask (a : Name) (v : View)
  /-- Step 8, which comes with the last stage. -/
  | check (a : Name) (v : View)
  /-- Release: whether all reported values are true. -/
  | truth (a : Name) (v : View)
  /-- Release: the verdict, and the response if it is a pass. -/
  | verdict (a : Name) (v : View)
variable {p} in
abbrev Ask.Reply : Ask p → Type
  | key => Option Public | nonce .. => Fin 256 → Short | kit .. | block .. | start .. | round .. => Unit
  | enter .. | low .. => Vec 6 Fq | spoilBlock _ => Vec 6 Fq × p.Coins | spoilDither _ => Dither | top .. | settle .. => High
  | mask .. => Fp | check .. => Prop × Option Dither | truth .. => Prop | verdict .. => Option (Vec 5 Fq)

/-- A block: the adversary's values, the residues `ξ'` and the hidden coins. -/
structure Core where (named : p.Named) (residue : Vec 6 Fq) (coins : p.Coins)
/-- An attempt in the vault. -/
structure Try where
  plan : Plan p
  dither : Dither := 0
  entered : Finset p.Party := ∅
  /-- The sum of the pairs `(y_j, y'_j)` so far. -/
  noise : Pair := 0
  /-- The sum of the terms `d_j` so far. -/
  terms : Vec 6 Fq := 0
  /-- `x = ξ' + 16 Γ J`. -/
  point : Vec 6 Fq := 0
  /-- `w₁`. -/
  arc : High := 0
/-- All secrets beside the key. A name that was not drawn holds zeros. -/
structure Vault where
  nonces : Name → Nonce := fun _ => ⟨⟨0, 0⟩, 0, 0⟩
  kits : Name → Kit := fun _ => ⟨0, 0, 0⟩
  cores : Block p → Core p := fun _ => ⟨default, 0, default⟩
  tries : Name → Try p := fun _ => { plan := ⟨∅, 0, ⟨0, 0⟩, 0⟩ }

variable {p}
/-- The block at a place. -/
def Plan.block (π : Plan p) (i : Place) : Block p := (π.born (p.slot i), p.slot i)
/-- The share `a_j` of a nonce. -/
def Split.share (s : Split p) (x : Vec 5 ℤ) (j : p.Party) : Vec 5 Short := fun i => s.unit j * p.k * x i + s.base j i
/-- A signer's noise `(y_j, y'_j)`, around `(q a_j/2^17 + δ, 0)`. -/
def Profile.noise (p : Profile) (a : Vec 5 Short) (δ : Vec 5 ℝ) : PMF Pair :=
  indep₂ (fun i => gauss p.dev.1 (q * (a i).val / 2 ^ 17 + δ i)) fun _ => gauss p.dev.2
/-- The values on the places of some slots, and zeros elsewhere. -/
def onSlots {β : Type} [Zero β] (slots : Finset p.Slot) (v : Place → β) : Place → β := fun i => if p.slot i ∈ slots then v i else 0
/-- The dither modulo `q`. -/
def Dither.modq (U : Dither) : Vec 6 Fq := fun i => (U i).val
/-- The reported top, and the reported low part of the stages before the last, are `w₁` and `ψ'`. -/
def View.Early (v : View) (w : High) (ψ : Vec 6 Fq) : Prop := v.top = w ∧ ∀ i, p.stage (p.slot i) < p.last → v.low i = ψ i

namespace Vault
variable (key : Key) (V : Vault p)
/-- `ψ' = x - 16 c s₂`. -/
def low (a : Name) (c : Chal) : Vec 6 Fq := (V.tries a).point - 16 * scale c (modq key.2.2)
/-- `D = T(c) + r̂`. -/
def masked (a : Name) (v : View) : Fp := statistic p.k key.2.1 (V.nonces (V.tries a).plan.nonce) v.chal + (V.kits v.kit).mask
/-- The true answers. The arc `(X' - n)/q` modulo 16 is `U' + υ - n`, since `q` is 1 modulo 16 (`Arc`). -/
def answer : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .key, V => pure (if KeyTest key.2.1 then some key.pub else none, V)
  | .nonce n known, V => do
    let x ← table; let r ← unif (Fin 256 → Short)
    let e := (fun i => (cross x key.2.1 i : Short)) - ∑ U, known U - r
    pure (e, { V with nonces := update V.nonces n ⟨⟨known, e⟩, x, r⟩ })
  | .kit κ known, V => do pure ((), { V with kits := update V.kits κ ⟨known, ← unif Fp, ← coin p.k⟩ })
  | .block b v, V => do
    let ξ ← unif (Vec 6 Fq)
    pure ((), { V with cores := update V.cores b ⟨v, ξ, ← p.coins v ξ⟩ })
  | .start a plan, V => do pure ((), { V with tries := update V.tries a { plan, dither := ← unif Dither } })
  | .enter a j R δ, V => do
    let t := V.tries a
    let y := t.noise + (← p.noise (t.plan.split.share (V.nonces t.plan.nonce).x j) δ)
    let d ← if insert j t.entered = t.plan.honest then
        pure (image key.1.2 y + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms)
      else unif (Vec 6 Fq)
    pure (d, { V with tries := update V.tries a { t with entered := insert j t.entered, noise := y, terms := t.terms + d } })
  | .round a J υ v, V =>
    let t := V.tries a; let core i := V.cores (t.plan.block i)
    pure ((), { V with tries := update V.tries a { t with
      point := fun i => (core i).residue i + 16 * p.moved J i
      arc := fun i => t.dither i + υ i - p.lift (core i).named v J (core i).residue (core i).coins i } })
  | .spoilBlock b, V => pure (((V.cores b).residue, (V.cores b).coins), V)
  | .spoilDither a, V => pure ((V.tries a).dither, V)
  | .top a slots, V => pure (onSlots slots (V.tries a).arc, V)
  | .settle a _, V => pure ((V.tries a).arc, V)
  | .low a slots c, V => pure (onSlots slots (V.low key a c), V)
  | .mask a v, V => pure (V.masked key a v, V)
  | .check a v, V => let ψ := V.low key a v.chal
    pure ((v.Early (p := p) (V.tries a).arc ψ, if ∀ i, p.Inside i (ψ i) then some (V.tries a).dither else none), V)
  | .truth a v, V => pure (v.top = (V.tries a).arc ∧ v.low = V.low key a v.chal ∧ v.mask = V.masked key a v, V)
  | .verdict a v, V =>
    pure (if (V.kits v.kit).Passes p.k v.mask then some (modq ((V.tries a).noise.1 + scale v.chal key.2.1)) else none, V)
end Vault

end MoulinCores
