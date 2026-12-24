import Common.KeyOnly.Statement
import Common.Regularity.Statement
/-! # Nunatak on cores: one attempt

The values of one attempt and the four lemmas of proofs/nunatak-cores.md, section 2. As there, one honest signer `h` is
hidden, and the adversary has all values of the other signers. Here it names them, and they enter as known terms:

* `rest` is the sum of the other signers' bits `u_j` modulo 8, so `U = u + rest`.
* `R` holds the value `R` of the functionality, the other entries `W_j` less their terms `d_j`, the term of the first signer and
  the seen parts of the dither over 16. If `h` is not the last to enter, `-R` is the uniform value that the last entry shows.
* `turn` is `υ` plus the seen parts of the dither modulo 16, so `U'' = u' + turn`.

A block has a residue at each place, of which an attempt reads those of its slot. The others count among its hidden coins.
Coins and rules read no slot and no signer set, which the adversary's values may hold.
Since `q` is 1 modulo 8 and 16, the arc `(X - n)/q` of a lift `n` is `U - n` modulo 8, or `U'' - n` modulo 16. -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly Common.Regularity
open scoped ENNReal

abbrev Chal := Fin 256 → ℤ
/-- `G = 2γ₂ = (q - 1)/16`, which is also `c₀`. -/
abbrev G : ℕ := 523776
/-- Residues modulo 8 or 16, read as numbers from 0 on, modulo `q`. -/
def up {n k : ℕ} (u : Vec n (ZMod k)) : Vec n Fq := fun i => (u i).val
/-- Residues modulo `q`, read as numbers in `[0, q)`, modulo `k`. -/
def down {n : ℕ} (k : ℕ) (v : Vec n Fq) : Vec n (ZMod k) := fun i => (v i).val
/-- A key with coefficients in `[-4, 4]`. -/
def Short (s : Pair) : Prop := size s.1 ≤ 4 ∧ size s.2 ≤ 4

/-- What is fixed outside the protocol. An attempt has one block in each *slot*. -/
structure Profile where
  (r r₂ slots : ℕ)
  (Named Coins : Type)
  [named : Inhabited Named] [coined : Inhabited Coins]
  slot : Vec 6 (Fin slots)
  /-- The ranges `(κ⁻, κ⁺)` of a nonce and `(κ'⁻, κ'⁺)` of a block, at each place. -/
  (below above : Vec 5 ℕ) (below' above' : Vec 6 ℕ)
  /-- The hidden coins of a new nonce or block, given the adversary's values and the residues. -/
  (coins : Named → Vec 5 Fq → PMF Coins) (coins' : Named → Vec 6 Fq → PMF Coins)
  /-- The rule that picks the lift of a nonce. It reads no key and no dither. -/
  lift : Named → Vec 5 Fq → Coins → Vec 5 ℤ
  /-- The rule for a block. It reads the adversary's values at the birth of the block and at the rounding, and `J`. -/
  lift' : Named → Named → Vec 6 ℕ → Vec 6 Fq → Coins → Vec 6 ℤ
attribute [instance] Profile.named Profile.coined

namespace Profile
variable (p : Profile)
abbrev Slot := Fin p.slots
/-- `Γ = (q - 1)/2^r`. -/
def cell : ℕ := (q - 1) / 2 ^ p.r
/-- `Γ J`. -/
def moved (J : Vec 6 ℕ) : Vec 6 Fq := fun i => (p.cell * J i : ℕ)
/-- The cells of `d`, or `none` (*void*) if a coefficient is `q - 1`. -/
def cells (d : Vec 6 Fq) : Option (Vec 6 ℕ) := if ∃ i, d i = -1 then none else some fun i => (d i).val / p.cell
/-- All entries of `J` lie in `ℤ/2^r` and are multiples of `2^(r - r₂)`. -/
def OnGrid (J : Vec 6 ℕ) : Prop := ∀ i, J i < 2 ^ p.r ∧ 2 ^ (p.r - p.r₂) ∣ J i
/-- The bounds on a profile that the proofs read. Row E1 of proofs/nunatak-cores.md asks for more: `5 ≤ r ≤ 11` (the lower bound by row A2 of proofs/cores.md), and 1, 3 or 6 stages. -/
structure Ok : Prop where
  cell : p.r ≤ 13
  width : ∀ i, p.below i + p.above i ≤ 8000
  width' : ∀ i, p.below' i + p.above' i + 64 < q
  range : ∀ v ξ ω i, let n := p.lift v ξ ω i
    (n : Fq) = ξ i ∧ -(p.below i : ℤ) ≤ n ∧ n < q + p.above i
  range' : ∀ v v' J ξ ω i, p.OnGrid J → let n := p.lift' v v' J ξ ω i
    (n : Fq) = ξ i + 16 * p.moved J i ∧ -(p.below' i : ℤ) ≤ n ∧ n < q + p.above' i
/-- (T1), the window. -/
def Window (ψ' : Vec 6 Fq) : Prop := ∀ i, p.above' i + 16 * 196 ≤ (ψ' i).val ∧ (ψ' i).val + p.below' i + 16 * 196 < q
end Profile

/-! ## Items and the values of an attempt -/
variable (p : Profile)
/-- A nonce: the residues `ξ`, the hidden coins, and the bits `u` of the hidden signer. -/
structure Nonce where (xi : Vec 5 Fq) (coins : p.Coins) (u : Vec 5 (ZMod 8))
/-- A block: the residues `ξ'` and the hidden coins. -/
structure Core where (xi : Vec 6 Fq) (coins : p.Coins)
/-- The nonce and the blocks of one attempt. -/
abbrev Items := Nonce p × (p.Slot → Core p)
/-- All secret values of one attempt: its items, the masks `(m, m')` and the dither `u'`. -/
structure Draw where (items : Items p) (masks : Pair) (dither : High)
/-- What is public of a nonce: the adversary's values and the rounding `g`. -/
structure Birth where (named : p.Named) (rest g : Vec 5 (ZMod 8))
/-- What is public of an attempt before its entry. -/
structure Setting where (birth : Birth p) (named : p.Slot → p.Named) (R : Vec 6 Fq)
/-- What the adversary names for step 4. -/
structure Round where (J : Vec 6 ℕ) (turn : High) (late : p.Named)
/-- `(w₁, ψ', ψ)`. -/
abbrev View := High × Vec 6 Fq × Vec 5 Fq
/-- A view, with `8 m + u` if it passes. -/
abbrev Outcome := View × Option (Vec 5 ℤ)
/-- **Test**: (T1) and (T2). -/
def Profile.Test (v : View) : Prop :=
  p.Window v.2.1 ∧ ∀ i, p.above i + 8 * 196 ≤ (v.2.2 i).val ∧ (v.2.2 i).val + p.below i + 8 * 196 < q

variable {p}
/-- A new nonce. -/
def newNonce (v : p.Named) : PMF (Nonce p) := do
  let ξ ← unif (Vec 5 Fq); pure ⟨ξ, ← p.coins v ξ, ← unif (Vec 5 (ZMod 8))⟩
/-- The rounding `g`. -/
def Nonce.arc (x : Nonce p) (v : p.Named) (rest : Vec 5 (ZMod 8)) : Vec 5 (ZMod 8) :=
  fun i => x.u i + rest i - p.lift v x.xi x.coins i
/-- A nonce with a given rounding: one `u` gives `g`. -/
def Birth.again (B : Birth p) : PMF (Nonce p) := do
  let ξ ← unif (Vec 5 Fq); let ω ← p.coins B.named ξ
  pure ⟨ξ, ω, fun i => B.g i - B.rest i + p.lift B.named ξ ω i⟩
/-- A new block. -/
def newCore (v : p.Named) : PMF (Core p) := do let ξ ← unif (Vec 6 Fq); pure ⟨ξ, ← p.coins' v ξ⟩
/-- Items drawn afresh, with the same `g`. -/
def Setting.fresh (σ : Setting p) : PMF (Items p) := do pure (← σ.birth.again, ← each _ fun b => newCore (σ.named b))
/-- The masks of an attempt are uniform on `[-4, 4]`, as a key is, and its dither is uniform. -/
def onItems (X : Items p) : PMF (Draw p) := do pure ⟨X, ← Stock.key, ← unif High⟩

namespace Draw
variable (x : Draw p)
/-- `ξ'`, joined from the blocks. -/
def xi' : Vec 6 Fq := fun i => (x.items.2 (p.slot i)).xi i
/-- Step 3: `d_h = W_h + A ξ/8 + (u' - ξ')/16 + R` for `W_h = m' - A (u/8 + m)`. -/
def term (A : Mat) (R : Vec 6 Fq) : Vec 6 Fq :=
  modq x.masks.2 - A.app ((8⁻¹ : Fq) • up x.items.1.u + modq x.masks.1) + A.app ((8⁻¹ : Fq) • x.items.1.xi) +
    (16⁻¹ : Fq) • (up x.dither - x.xi') + R
/-- Step 4: `x = ξ' + 16 Γ J`. -/
def point (J : Vec 6 ℕ) : Vec 6 Fq := x.xi' + (16 : Fq) • p.moved J
/-- Step 4: `w₁`. -/
def top (σ : Setting p) (ρ : Round p) : High := fun i =>
  let core := x.items.2 (p.slot i)
  x.dither i + ρ.turn i - p.lift' (σ.named (p.slot i)) ρ.late ρ.J core.xi core.coins i
/-- Step 7: `ψ' = x - 16 c s₂`. -/
def low (s : Pair) (J : Vec 6 ℕ) (c : Chal) : Vec 6 Fq := x.point J - (16 : Fq) • scale c (modq s.2)
/-- Step 7: `ψ = ξ + 8 c s₁`. -/
def resp (s : Pair) (c : Chal) : Vec 5 Fq := x.items.1.xi + (8 : Fq) • scale c (modq s.1)
def view (s : Pair) (σ : Setting p) (ρ : Round p) (c : Chal) : View := (x.top σ ρ, x.low s ρ.J c, x.resp s c)
/-- What the last step shows of `h`: `8 m + u`. -/
def release : Vec 5 ℤ := fun i => 8 * x.masks.1 i + (x.items.1.u i).val
def outcome (s : Pair) (σ : Setting p) (ρ : Round p) (c : Chal) : Outcome :=
  (x.view s σ ρ c, if p.Test (x.view s σ ρ c) then some x.release else none)
end Draw

/-! ## The same values in another order, and with no key -/
variable (p) in
/-- `e`, uniform on `[0, Γ)`. -/
def Profile.error : PMF (Vec 6 ℤ) := boxInt 6 0 (p.cell - 1)
variable (p) in
/-- **Mask**: the secret `m` and the error `e - m'`. -/
def Profile.mask : PMF Pair := do let m ← Stock.key; pure (m.1, (← p.error) - m.2)
variable (p) in
/-- `d_h` given its cells. A void value takes about 5,500 uniform draws. -/
def Profile.fill : Option (Vec 6 ℕ) → PMF (Vec 6 Fq)
  | none => given (unif _) (p.cells · = none)
  | some own => (p.moved own + modq ·) <$> p.error
/-- Blocks whose residues on their own places are `ξ'`. -/
def planted (named : p.Slot → p.Named) (ξ' : Vec 6 Fq) : PMF (p.Slot → Core p) := each _ fun b => do
  let ζ ← unif (Vec 6 Fq); let ξ : Vec 6 Fq := fun i => if p.slot i = b then ξ' i else ζ i
  pure ⟨ξ, ← p.coins' (named b) ξ⟩
namespace Setting
variable (σ : Setting p) (A : Mat)
/-- A draw whose `ξ'` is set last, by the proof of Lemma 1: `ξ'/16 = A (ξ - u)/8 - b + u'/16 + R - d`. -/
def solved (masks : Pair) (b d : Vec 6 Fq) : PMF (Draw p) := do
  let x ← σ.birth.again; let u' ← unif High
  let ξ' := (16 : Fq) • (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - b + σ.R - d) + up u'
  pure ⟨(x, ← planted σ.named ξ'), masks, u'⟩
/-- The draw behind a term `d`. -/
def behind (d : Vec 6 Fq) : PMF (Draw p) := do let m ← Stock.key; σ.solved A m (image A (m.1, -m.2)) d
/-- The draw behind the cells `J_h`, with `b` in place of `A m - m' + e`. It has no masks. -/
def probe (own : Vec 6 ℕ) (b : Vec 6 Fq) : PMF (Draw p) := σ.solved A 0 b (p.moved own)
/-- A real draw with given cells `J_h`. -/
def real (own : Vec 6 ℕ) : PMF (Draw p) := p.fill (some own) >>= σ.behind A
/-- **The simulated pass.** It reads `t` and no key. Here `ψ'` is `Ẋ'` modulo `q`, and `w₁ = ⌊Ẋ'/q⌋` is `U'' - ψ'` modulo 16. -/
def pass (t : Vec 6 Fq) (own : Vec 6 ℕ) (ρ : Round p) (c : Chal) : PMF (View × Vec 5 ℤ) := do
  let ψ ← unif (Vec 5 Fq); let e ← p.error; let m ← Stock.key; let u' ← unif High
  let u := down 8 ψ + σ.birth.g - σ.birth.rest
  let ψ' := (16 : Fq) • (A.app ((8⁻¹ : Fq) • (ψ - up u)) - scale c t - image A (m.1, e - m.2) + σ.R - p.moved own +
    p.moved ρ.J) + up u'
  pure ((u' + ρ.turn - down 16 ψ', ψ', ψ), fun i => 8 * m.1 i + (u i).val)
/-- The vector `δ` of Lemma 1, where `U₀` and `U₁` are the known integer parts of `U` and `U''`. It reads nothing of `h` but `J_h`. -/
def delta (own J : Vec 6 ℕ) (U₀ : Vec 5 ℤ) (U₁ : Vec 6 ℤ) : Vec 6 Fq :=
  σ.R - p.moved own + p.moved J - A.app ((8⁻¹ : Fq) • (up σ.birth.g - modq U₀) - fun _ => (G : Fq)) - (16⁻¹ : Fq) • modq U₁
end Setting

/-! ## The claims -/
/-- The rounding of a new nonce is uniform, and given it the nonce is `again`. -/
def Rounding : Prop := ∀ (p : Profile) (v : p.Named) (rest : Vec 5 (ZMod 8)),
  (newNonce v).map (fun x => (x.arc v rest, x)) = (unif _).bind fun g => (Birth.again ⟨v, rest, g⟩).map (g, ·)
/-- On fresh items the term `d_h` is uniform, and given it the draw is `behind`. Given its cells, the term is `fill`. -/
def Behind : Prop := ∀ (p : Profile) (σ : Setting p) (A : Mat), p.Ok →
  (σ.fresh >>= onItems).map (fun x => (x.term A σ.R, x)) = (unif _).bind (fun d => (σ.behind A d).map (d, ·)) ∧
  (unif _).map (fun d => (p.cells d, d)) = ((unif _).map p.cells).bind fun o => (p.fill o).map (o, ·)
/-- **Lemma 1 (the commitment).** Modulo `q`, `X' = 16 (A y° - b + δ) + U''`. Modulo 16 both sides are `U''`, which is how `Draw.top` is defined. -/
def Commitment : Prop := ∀ (p : Profile) (σ : Setting p) (A : Mat) (x : Draw p) (own J : Vec 6 ℕ) (U₀ : Vec 5 ℤ) (U₁ : Vec 6 ℤ),
  p.Ok → p.cells (x.term A σ.R) = some own → x.items.1.arc σ.birth.named σ.birth.rest = σ.birth.g →
  (∀ i, (U₀ i : ZMod 8) = σ.birth.rest i) →
  let e : Vec 6 ℤ := fun i => (x.term A σ.R i).val - p.cell * own i
  let n : Vec 5 ℤ := fun i => p.lift σ.birth.named x.items.1.xi x.items.1.coins i + (σ.birth.g i).val - ((x.items.1.u i).val + U₀ i)
  (∀ i, 0 ≤ e i ∧ e i < p.cell) ∧ (∀ i, 8 ∣ n i) ∧
  x.point J = (16 : Fq) • (A.app (modq fun i => n i / 8 - G) - image A (x.masks.1, e - x.masks.2) + σ.delta A own J U₀ U₁) +
    (up x.dither + modq U₁)
/-- **Lemma 2 (one distribution).** For a challenge that is fixed apart from the draw, real draws and simulated draws pass with
equal chances and equal views, under each short key. -/
def OneLaw : Prop := ∀ (p : Profile) (σ : Setting p) (A : Mat) (s : Pair) (own : Vec 6 ℕ) (ρ : Round p) (o : Out),
  p.Ok → Short s → p.OnGrid ρ.J → let c := sampleInBall o
  (σ.real A own).map (fun x => if p.Test (x.view s σ ρ c) then some (x.view s σ ρ c, x.release) else none) =
    (σ.pass A (image A s) own ρ c).map fun y => if p.Test y.1 then some y else none
/-- **Lemma 3 (uniform views), for one attempt.** A true `b` gives the real draw up to its masks. A uniform `b` makes items and
dither fresh and independent, and the view uniform under each key and challenge. Items that are opened in an adaptive order
are the claim `Detached` on the game. -/
def UniformViews : Prop := ∀ (p : Profile) (σ : Setting p) (A : Mat) (own : Vec 6 ℕ),
  (p.mask.bind fun e => σ.probe A own (image A e)) = (σ.real A own).map (fun x => { x with masks := 0 }) ∧
  (unif _).bind (σ.probe A own) = (σ.fresh >>= onItems).map (fun x => { x with masks := 0 }) ∧
  ∀ s ρ c, ((unif _).bind (σ.probe A own)).map (·.view s σ ρ c) = unif View
/-- **Lemma 4 (fresh points).** The mean of `fine` over uniform matrices is at most `2^-395` (`Regularity.MeanFine`). -/
def FreshPoints : Prop := ∀ (p : Profile) (σ : Setting p) (A : Mat) (own : Vec 6 ℕ) (ρ : Round p) (w : High),
  p.Ok → p.OnGrid ρ.J → ((σ.real A own).map (·.top σ ρ)) w ≤ .ofReal ((1 + fine A) / 2 ^ 4605)
/-- A uniform view passes with chance under 0.2. -/
def Rare : Prop := ∀ p : Profile, (unif View).toOuterMeasure {v | p.Test v} < 1 / 5
/-- Where Check shows `u'`, it is a function of shown values, under each challenge that a hash gives. So the game has no call for it. -/
def DitherShown : Prop := ∀ (p : Profile) (σ : Setting p) (s : Pair) (ρ : Round p) (x : Draw p) (o : Out),
  p.Ok → Short s → p.OnGrid ρ.J → let ψ' := x.low s ρ.J (sampleInBall o)
  p.Window ψ' → x.dither = x.top σ ρ - ρ.turn + down 16 ψ'
/-- A sample of ML-DSA-65's own MLWE instance plus a uniform `e` is a sample of Mask. -/
def Widens : Prop := ∀ p : Profile, p.mask = conv Stock.key ((0, ·) <$> p.error)
/-- **A pass signs.** Let `U` and `m` be the sums over at most 100 signers, and let `X' = 16 (A y + γ₂ + ε)` with `|ε| < 61,000`
for `y = y° - m`. Here `η` is `16 ε`. If Test passes, the triple of step 5 is valid unless it has over 55 hints. `Statement.Honest`
ties it to the release and to honest values. -/
def Signs : Prop := ∀ (p : Profile) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (σ : Setting p) (ρ : Round p) (x : Draw p)
    (msg : Bytes) (U m : Vec 5 ℤ) (η : Vec 6 ℤ), p.Ok → Short s → p.OnGrid ρ.J →
  (∀ i, 0 ≤ U i ∧ U i ≤ 700) → size m ≤ 400 → size η < 16 * 61000 → (∀ i, (η i : ZMod 16) = x.dither i + ρ.turn i) →
  let g : Vec 5 ℤ := fun i => (σ.birth.g i).val
  let y : Vec 5 ℤ := fun i => (p.lift σ.birth.named x.items.1.xi x.items.1.coins i + g i - U i) / 8 - G - m i
  x.point ρ.J = (16 : Fq) • (a.2.app (modq y) + fun _ => 261888) + modq η →
  let pk := PK.of a (image a.2 s); let w := x.top σ ρ
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode w)); let c := sampleInBall (H ct)
  let z : Vec 5 Fq := modq fun i => ((x.resp s c i).val + g i - U i) / 8 - G - m i
  let hint : Vec 6 Bool := fun i => highBits (a.2.app z - scale c (scaleUp pk.t1)) i ≠ w i
  p.Test (x.view s σ ρ c) → weight hint ≤ 55 → fixed (V := fun _ => Out) H (accepts call 55 pk msg ⟨ct, z, hint⟩) = pure True
end NunatakCores
