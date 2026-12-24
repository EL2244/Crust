import Cost.Proof.Range.Certify
/-! # Range keys on the machine: the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
variable (F : Form) [Fine F]
/-- The identity keys sign, on `H` alone. On (the code of the secret key, the message). -/
def SignCode : Prop := ∀ L < 2 ^ 16, Made 52000 fun c => ∀ g W (k : (Rho × Mat) × Pair) (m : Bytes), Little 12 k.2 → (code m).size ≤ W →
  Ex lib 0 (bare g).port (pair (code k) (code m)) (Stock.sign (bare g).hash 55 L k.1 k.2 m) (sized (2 ^ 16)) c (signFee g L W)
/-- What a step leaves: the reply and the state. -/
abbrev after (W : ℕ) {β : Type} [Data β] : Rep (β × State F.G) := both (sized (wide F)) (state W)
/-- The kinds of request, by their tags. -/
def early {G : Setting} : Ask G → Prop | .vouch .. | .request .. | .open _ | .answer .. => False | _ => True
/-- The lots that a request touches, those whose points it deals, and the steps for it. -/
def lots (F : Form) {G : Setting} : Ask G → ℕ | .spares => F.N * F.Λ | .deal | .take _ => F.Λ | _ => 0
def dealt' (F : Form) {G : Setting} : Ask G → ℕ | .deal => F.Λ | _ => 0
def actFee (F : Form) {G : Setting} (W : ℕ) (y : Fees) (x : Ask G) : ℕ := (lots F x + 2 ^ 6) * y.φ + dealt' F x * y.φ' + y.ψ + 4 * toll y.γ (W + 2 ^ 15) + 2 ^ 41 + 2 ^ 12 * W
theorem actFee_le (F : Form) {G : Setting} (W : ℕ) (y : Fees) (x : Ask G) : actFee F W y x + y.σ ≤ hostFee F W y := by
  have a : lots F x ≤ (F.N + 2) * F.Λ := by cases x <;> simp only [lots] <;> nlinarith
  have b : dealt' F x ≤ F.Λ := by cases x <;> simp [dealt']
  have := Nat.mul_le_mul_right y.φ (Nat.add_le_add_right a (2 ^ 6)); have := Nat.mul_le_mul_right y.φ' b
  unfold actFee hostFee; omega
abbrev left' {F : Form} (V : View F) (W : ℕ) {β : Type} [Data β] : Rep (β × State V.G) := both (sized (wide F)) (full V W)
/-- Code for the requests that `kinds` names. On (the code of (κ, l, request), the world, the state with the corrupt set). -/
def StepCode (F : Form) (kinds : ∀ {G : Setting}, Ask G → Prop) : Prop := Made (2 ^ 16) fun c => ∀ {V : View F} W y a u s w κ l (x : Ask V.G), kinds x → Neat (.ask κ l x) →
  (code x).size ≤ W → world a u → full V W s w → Ex lib 0 (stepPort V.G W y) (pair (code (κ, l, x)) (pair u w)) (act s κ l a x) (left' V W) c (actFee F W y x - 2 ^ 20)
/-- One code for the steps of all views. On (the code of (κ, l, request), the context, the state). -/
def ActCode (F : Form) : Prop := Made (2 ^ 17 + 2 ^ 8) fun c => ∀ {V : View F} W y a u s w κ l (x : Ask V.G), Neat (.ask κ l x) → (code x).size ≤ W → ctx V a u → state W s w →
  Ex lib 0 (stepPort V.G W y) (pair (code (κ, l, x)) (pair u w)) (act s κ l a x) (both (sized (wide F)) (state W)) c (actFee F W y x - 2 ^ 19)
/-- The game's host on moves other than queries. On (the code of the move, the world, the state). -/
def HostCode : Prop := Made (2 ^ 18) fun c => ∀ W y a u s w (x : Move F.G), ¬ x.isHash → Neat x → (code x).size ≤ W → world a u → state W s w →
  Ex lib 0 (needPort F W y) (pair (code x) (pair u w)) (host a x s) (after F W) c (hostFee F W y)
/-- The forger for party `i`. -/
def EufProgram : Prop := ∀ i : Party F.G, ∃ M : Reduction, M.size ≤ 2 ^ 20 ∧ ∀ g x (A : Adversary F.G), Capped A x →
  (∀ ζ, Monotone ζ → let E := library g (signed g ζ)
    Runs (Signs F.G) E M Instance (Bytes × Sig) A (steps F g x + x.qS * ζ (x.w + 3)) Sum.isLeft 1 fun s =>
      Quickly F (Signs F.G) g E M s ∧ Passes g E M (node (known (num 0))) s) ∧
  (stock F.L).euf World.rom.env (toEuf A i) ≤
    (World.romWith (Side.law (G := F.G))).euf65 false F.L ((around (Signs F.G) (library g (signed g 0)) M Instance (Bytes × Sig)).run A)
def MsisProgram : Prop := ∃ M : Reduction, M.size ≤ 2 ^ 20 ∧ ∀ g x (A : Adversary F.G), Capped A x → let E := library g (long g)
  (Runs (Plain F.G) E M (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A (steps F g x) (fun _ => true) 1 fun s => Quickly F (Plain F.G) g E M s ∧ Passes g E M id s) ∧
  World.rom.msis65 (toMsis A) ≤ (World.romWith (Side.law (G := F.G))).msis65 ((around (Plain F.G) E M (Rho × Mat) _).run A)

/-! ## The simulation for one session -/
variable {F}
abbrev LowsAt (G : Setting) := Two (ShortLived.Move.Reply (X := Pad G.b) (Off := Mat × Pad G.b)) (Side.Ans (G := G))
abbrev DrawnAt (G : Setting) := (z : Own G) → Option z.Ans
abbrev Lows (F : Form) := LowsAt F.G
abbrev Drawn (F : Form) := DrawnAt F.G
/-- The reduction's own oracles: digests and pads go to the further oracles, and the others are drawn and kept. -/
def held {G : Setting} : (z : ToSigner G ⊕ Own G) → DrawnAt G → Prog (ToSigner G ⊕ Side G) (LowsAt G) (Two ShortLived.Move.Reply Own.Ans z × DrawnAt G)
  | .inl m, T => (·, T) <$> call (R := LowsAt G) (.inl m)
  | .inr (.cm e op), T => (·, T) <$> call (R := LowsAt G) (.inr (.cm e op))
  | .inr (.pad e d), T => (·, T) <$> call (R := LowsAt G) (.inr (.pad e d))
  | .inr z, T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (Own.law z)) fun v => pure (v, T)
abbrev Ring (F : Form) := Party F.G → (stock F.L).PK × (stock F.L).SK
/-- The host of `toOne`, and the same with the drawn values in its state. -/
def inner (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U) (A : Mat) (k : Ring F) : (x : Asked F) → Shown F.G → Lower F.G (RangeKeys.Below F.G x × Shown F.G)
  | .inl y, K => simulated E A (some τ) y K
  | .inr y, K => (·, K) <$> ((stock F.L).sign (k y.1).2 y.2).via fun x => call (Sum.inl (ShortLived.Move.hash x : ToSigner F.G))
def simHost (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U) (A : Mat) (k : Ring F) (x : Asked F) (s : Shown F.G × Drawn F) :
    Prog (ToSigner F.G ⊕ Side F.G) (Lows F) (RangeKeys.Below F.G x × Shown F.G × Drawn F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (inner E τ A k x s.1).serve held s.2
/-- The cell of an opening: the digest and the pad of a lot that is shown with it. -/
def cellOf {G : Setting} (s : Shown G × DrawnAt G) (y : Label G × (Fin 17 → Fq)) : Option (Dig × Cover G) :=
  ((s.1 y.1).filter (·.1 = y.2)).bind fun o => (s.2 (.sealed y.1)).map fun d => (d.1, o.2)
abbrev cellTable (b : ℕ) : Shape := Shape.table (num 0) (padded b)
/-- The table of cells, as the routine for queries reads it. A lot that is shown has its digest drawn. -/
def cells {G : Setting} : Rep (Shown G × DrawnAt G) := fun s t => table asCode (cellOf s) t ∧ (∀ key : Val, (padded G.b).Holds (t.get key.path)) ∧
  (∀ e, s.1 e ≠ none → s.2 (.sealed e) ≠ none) ∧ (cellTable G.b).Writes keyBits (num 0) t (#{e | s.1 e ≠ none} * 2 ^ 18)
/-- The same, at the keys that `K` gives. -/
def cellsBy {G : Setting} (K : Keying G) : Rep (Shown G × DrawnAt G) := fun s t => (∀ y, t.get (K.key y).path = code (cellOf s y)) ∧ (∀ key : Val, (padded G.b).Holds (t.get key.path)) ∧
  (∀ e, s.1 e ≠ none → s.2 (.sealed e) ≠ none) ∧ (cellTable G.b).Writes keyBits (num 0) t (#{e | s.1 e ≠ none} * 2 ^ 18)
/-- A query of `H` and a call of a further oracle pay at `γ`, and another move of the one signer pays `m` more. -/
def lowAt (G : Setting) (γ m : ℕ) : Port (ToSigner G ⊕ Side G) (LowsAt G) where
  call x u := u = .inl (code x)
  reply x r w := w = code r ∧ w.size ≤ 2 ^ 17
  fee | .inl (.hash y) => toll γ (code y).size | .inl y => m + toll γ (code y).size | .inr z => toll γ (code z).size + 61 * γ
abbrev lowPort (F : Form) (γ m : ℕ) := lowAt F.G γ m
/-- The prices of needs in the simulation. Each lot that is shown leaves a credit `Γ`. -/
def simFees (F : Form) (γ m W Γ : ℕ) : Fees :=
  ⟨3 * γ + 2 ^ 14, 2 ^ 32 + 2 ^ 8 * γ + Γ, 2 ^ 35, 2 ^ 38 + m + 2 ^ 13 * γ + 2 * toll γ (W + 2 ^ 19) + 2 ^ 4 * W + 2 ^ 6 * Γ, signFee (3 * γ + 2 ^ 14) F.L W + 2 ^ 10⟩
variable (F)
/-- The simulation as code, on (the code of a need, the desk). The desk holds the table of cells first. -/
def SimCode : Prop := ∀ (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U), ∃ (desk : Mat → Ring F → Rep (Shown F.G × Drawn F)) (start c : Code),
  start.size ≤ 2 ^ 18 ∧ c.size ≤ 2 ^ 21 ∧ (∀ A k s w, desk A k s w → ∃ t rest, w = pair t rest ∧ cells s t) ∧
  (∀ (a : Rho × Mat) k u v, world a u → table keyPair k v →
    Ev lib (pair u v) (fun _ => none, fun _ => none) (fun s z => desk a.2 k s z ∧ z.fst = num 0) start (2 ^ 24)) ∧
  ∀ γ m W Γ A k t₀, Hosts lib 0 (needPort F W (simFees F γ m W Γ)) (lowPort F γ m)
    (fun j s w => desk A k s w ∧ ∃ i, j = i * Γ ∧ (cellTable F.r.b).Writes keyBits t₀ w.fst (i * 2 ^ 19)) (simHost E τ A k) c
/-- With the drawn values in the state and the further oracles aside, the reduction has the law of `toOne`. -/
def HeldLaw : Prop := ∀ (α : Type) (p : Lower F.G α), Ladder.Same (aside (V := ShortLived.Move.Reply) Own.law p)
  (aside (V := ShortLived.Move.Reply) Side.law (Prod.fst <$> p.serve held fun _ => none))
/-- The same in any setting. -/
def HeldAt : Prop := ∀ (G : Setting) (α : Type) (p : Lower G α), Ladder.Same (aside (V := ShortLived.Move.Reply) Own.law p)
  (aside (V := ShortLived.Move.Reply) Side.law (Prod.fst <$> p.serve held fun _ => none))
end Cost.Range
