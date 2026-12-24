import LargeFew.Statement.Wire.Translator
import LargeTables.Statement.Sampled

/-! # Frazil for large groups with few signers, on messages: noise from a finite table

In Wire/Game the noise of all makers is drawn exactly, at the first hand-off on a name. Here each maker draws its own noise when it hands off, by a sampler such as
Moulin's chains of table draws (LargeTables/Statement/Sampled). The key may also come from another distribution, with values that show beside it, if their
joint masses are at most a factor above those of a stock key beside values that read no key. A helper hands an attempt once, so there are at most Q N draws.
This gives the term Q N 2^-88.4. The bytes that a sampler reads are uniform and unseen, and the forger still draws exactly.

The shown values are drawn before the adversary acts and read neither ρ nor t, and fake is taken as cheap to draw. No key generation is shown to give F₀, centres stay
ideal, and the bound ends in key-only forgery. The moves that the adversary against exact noise draws are read entry by entry. -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits)
open MoulinTables (Name Shares Shift ChainsFit)
open LargeTables (Under drawn devs roundings beside)
variable {p : Profile} {R : Rings p} {W : Type} (ν : Shares → PMF Pair) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ)

/-- The helper a draws its noise for each attempt of x among whose makers it is, on shares that read the nonces X. Outside R₁ the first part does not count. -/
def drawing (y : Named R) (X : Name → Pair) (x : p.Req) (a : p.Helper) (V : Vault p) : PMF (Vault p) :=
  (univ : Finset (Fin p.most × Slot R × Fin p.T₂)).toList.foldlM (fun V z => let n := nameOf x.attempts z.1 z.2.1; let t := z.2.2
    if n ∈ x.allAttempts ∧ p.maker x n t = a then
      (fun u : Pair => { V with noise := update V.noise x (update (V.noise x) n (update (V.noise x n) t (if t.val < p.T₁ then u.1 else 0, u.2))) }) <$>
        ν (((y.split n).fixed (corrupt C x n) n).shares n X t)
    else pure V) V
variable (R) in
/-- The desk, and for each name the nonces that were drawn by its first hand-off. -/
abbrev Stand := Desk R × (p.Req → Option (Name → Pair))
/-- One move, where makers draw by ν. The moves of centres that the adversary names are not read. -/
def moveBy (key : Key) : (x : Move R) → Stand R → With R Bytes (fun _ => Out) (x.Reply × Stand R)
  | .hand a x y, (D, seen) => do
    let (r, D) ← booked C Cs Q key True (.hand a x) D
    if r then do
      let y := (D.named x).getD y; let X := (seen x).getD D.vault.nonces; let V ← sample (drawing ν C y X x a D.vault)
      let u ← hand C C' Cs key V y x a
      (fun c => (some ⟨u.1, u.2, c⟩, { D with named := update D.named x (some y), vault := V }, update seen x (some X))) <$> macs Cs x a
    else pure (none, D, seen)
  | x, (D, seen) => (fun r => (r.1, r.2, seen)) <$> move C C' Cs Q key x D
/-- The game with the sampler, on a key and shown values from start. -/
def gameShown (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : P Prop := do
  let (key, w) ← sample start
  let ((msg, σ), D, _) ← aside Table.law ((A w).serve (σ := Stand R) (fun
    | .inl z, D => (·, D) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, D => moveBy ν C C' Cs Q key x D) ({}, fun _ => none))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ D.book.key ≠ none ∧ msg ∉ D.book.signed)
/-- The adversary against exact noise. At each hand-off it names moves drawn from μ. -/
def moving {α : Type} (μ : PMF Shift) (A : Player R α) : Player R α :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  A.via fun
    | .inr (.hand a x y) => do
      let δ ← sample (each p.most fun _ => each R.κ fun _ => each p.T₂ fun _ => μ)
      ask (.inr (.hand a x { y with split := fun n => let z := n.unpair.2.unpair
        if h : z.1 < p.most ∧ z.2 < R.κ then { y.split n with move₁ := fun t => (δ ⟨_, h.1⟩ ⟨_, h.2⟩ t).1, move₂ := fun t => (δ ⟨_, h.1⟩ ⟨_, h.2⟩ t).2 } else y.split n }))
    | x => ask x

/-- **A sampler costs its factor for each helper and attempt, and the start costs its factor once.** The counts of calls stay. -/
def Shows : Prop := ∀ (p : Profile) (R : Rings p) (W : Type) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (ν : Shares → PMF Pair) (μ : PMF Shift)
  (F F₀ : ℝ) (start : PMF (Key × W)) (fake : PMF W) (A : W → Player R (Bytes × Sig)), Fine R C Cs C' → Under p.dev ν μ F → RatioLe (.ofReal F₀) start (beside fake) →
  Pr (gameShown ν C C' Cs Q start A) ≤ F₀ * F ^ (Q * p.N) * Pr (game C C' Cs Q (moving μ (sample fake >>= A))) ∧
  ∀ h g m u k, (∀ w, (A w).Calls h g m u k) → (moving μ (sample fake >>= A)).Calls h g m u k
/-- With a move from μ and then the exact draw as the sampler, and a stock key, each adversary wins this game as often as the adversary against exact noise,
which draws the moves and the shown values itself, wins that of Wire/Game. -/
def Ties : Prop := ∀ (p : Profile) (R : Rings p) (W : Type) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (μ : PMF Shift) (fake : PMF W)
  (A : W → Player R (Bytes × Sig)), Fine R C Cs C' → Pr (gameShown (fun a => μ.bind (LargeTables.exactNoise p.dev a)) C C' Cs Q (beside fake) A) =
    Pr (game C C' Cs Q (moving μ (sample fake >>= A)))
/-- **In numbers, with the noise from chains** that fit and give the deviations of the profile. -/
def NumbersShown : Prop := ∀ (p : Profile) (R : Rings p) (d : LargeTables.Chains) (W : Type) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (F₀ : ℝ)
  (start : PMF (Key × W)) (fake : PMF W) (A : W → Player R (Bytes × Sig)) (h g m u k : ℕ) (a : ℝ), Fine R C Cs C' → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 →
  RatioLe (.ofReal F₀) start (beside fake) → (∀ w, (A w).Calls h g m u k) →
  let m' := passes R m u; let B := translate C Cs (moving roundings (sample fake >>= A))
  Pr (gameShown (drawn d) C C' Cs Q start A) ≤ F₀ * Real.exp (Q * p.N * bits 88.4) *
    (layer R g u (min k (16 * Q)) + floor Q h m' + 2 ^ (0.19 + a / 256) * max (endTerm C Cs Q B h m') (bits a))

end LargeFew.Wire
