import MoulinCores.Statement.Claims
import Common.KeyOnly.Statement.Unguarded

/-! # The hybrid vaults and the steps between them -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} (N : Counts)

/-- The rest of the summed noise, once the variance `V_s` is taken out of its first part. -/
def Plan.rest (π : Plan p) (z : Vec 5 ℤ) : PMF Pair :=
  let h : ℝ := #π.honest
  indep₂ (fun i => gauss √(h * p.dev.1 ^ 2 - smoothing p.k) (z i)) fun _ => gauss (√h * p.dev.2)

/-! ## The summed image is drawn first -/
/-- The vault in which the last entry draws a uniform image, and then the summed noise on its coset in two steps. -/
def flatAnswer (key : Key) (s : Seen p) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .enter a j R u, V =>
    let t := V.tries a
    if insert j t.entered = t.plan.honest then do
      let Ω ← unif (Vec 6 Fq)
      let z ← smoothed p.k (t.plan.offset (s.moves a + u)) (V.nonces t.plan.nonce).x
      let y ← given (t.plan.rest z) (image key.1.2 · = Ω)
      let d := Ω + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms
      pure (d, { V with tries := update V.tries a { t with entered := insert j t.entered, noise := y, terms := t.terms + d } })
    else do
      let d ← unif (Vec 6 Fq)
      pure (d, { V with tries := update V.tries a { t with entered := insert j t.entered, terms := t.terms + d } })
  | x, V => Vault.answer key x V
def flat (key : Key) (x : Ask p) (s : Seen p × Vault p) : PMF (x.Reply × Seen p × Vault p) :=
  if s.1.Allows N x then (fun r => (r.1, s.1.note x r.1, r.2)) <$> flatAnswer key s.1 x s.2 else pure (x.refuse, s)

/-! ## Only the verdict reads secrets -/
/-- The blind vault with another rule for the verdict. -/
def blindWith (k : Public) (test : Seen p → Name → View → PMF (Option (Vec 5 Fq))) :
    (x : Ask p) → Seen p × (Name → High) → PMF (x.Reply × Seen p × (Name → High))
  | .verdict a v, s => if s.1.Allows N (.verdict a v) then (fun r => (r, s.1.note (.verdict a v) r, s.2)) <$> test s.1 a v
      else pure (none, s)
  | x, s => blind N k x s
/-- One true test on a fresh nonce and coin, given the public values. The first part marks the far end. In the second, `none` is a refusal, and
a pass gives the smoothed nonce plus the shift. -/
def trueTest (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (o : Vec 5 ℝ) :
    PMF (Prop × Option (Vec 5 ℤ)) := do
  let x ← table; let E ← coin k
  let n : Nonce := ⟨r, x, (fun i => (cross x s₁ i : Short)) - ∑ U, r.known U - r.reply⟩
  let κ : Kit := ⟨known, D - statistic k s₁ n c - ∑ U, known U, E⟩
  let far := logRatio k (scale c s₁) x < -farEnd k
  if κ.Passes k D then (fun z => (far, some (z + scale c s₁))) <$> smoothed k o x else pure (far, none)
/-- The test by a coin. -/
def coinTest (k : ℕ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (o : Vec 5 ℝ) : PMF (Option (Vec 5 ℤ)) := do
  if ← biased (.ofReal (passRate k r known c D)) then do some <$> smoothed k o (← table) else pure none
/-- From the smoothed value to the response on the coset. -/
def Seen.finish (s : Seen p) (k : Public) (a : Name) (v : View) : Option (Vec 5 ℤ) → PMF (Option (Vec 5 Fq))
  | none => pure none
  | some z => (fun Z => some (modq Z.1)) <$> given ((s.plan a).rest z) (image k.1.2 · = s.coset k.2 a v)
def Seen.cover (s : Seen p) (a : Name) : Cover := (s.covers (s.plan a).nonce).getD ⟨0, 0⟩
def lateTest (key : Key) (s : Seen p) (a : Name) (v : View) : PMF (Option (Vec 5 Fq)) := do
  s.finish key.pub a v (← trueTest p.k key.2.1 (s.cover a) ((s.pools v.kit).getD 0) v.chal v.mask ((s.plan a).offset (s.moves a))).2
def midTest (k : Public) (s : Seen p) (a : Name) (v : View) : PMF (Option (Vec 5 Fq)) := do
  s.finish k a v (← coinTest p.k (s.cover a) ((s.pools v.kit).getD 0) v.chal v.mask ((s.plan a).offset (s.moves a)))

/-- A run of a vault, with the caller's result as the event. -/
abbrev runOf {τ : Type} (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (s : τ) : Run (Ask.Reply (p := p)) Prop := ⟨τ, h, s, (·.1)⟩
/-- A short key that passes its test, under a good matrix. -/
def GoodKey (key : Key) : Prop := Good key.1.2 ∧ size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1

/-- Hop 3 and the first factor of hop 6. -/
def StepFlat : Prop := ∀ (p : Profile) (N : Counts) (key : Key), p.Ok → GoodKey key →
  Bounded (runOf (ruled (p := p) N key) ({}, {})) (runOf (flat N key) ({}, {})) fun y => smoothFactor ^ N.tries * y
/-- Hop 7, with the late draws of hops 3 and 6. It is exact. -/
def StepLate : Prop := ∀ (p : Profile) (N : Counts) (key : Key), p.Ok → GoodKey key →
  Bounded (runOf (flat (p := p) N key) ({}, {})) (runOf (blindWith N key.pub (lateTest key)) ({}, 0)) fun y => y
/-- One test. -/
def OneTest : Prop := ∀ (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (o : Vec 5 ℝ) (α : ℝ),
  Scale k → Fit c → ShortShift (scale c s₁) → 2 ≤ α → α ≤ 1024 →
  (trueTest k s₁ r known c D o).toOuterMeasure {y | y.1} ≤ .ofReal (bits 167) ∧
  ∑' y, trueTest k s₁ r known c D o (False, y) ^ α / coinTest k r known c D o y ^ (α - 1) ≤ .ofReal (Real.exp (α * loss k α))
/-- Hops 5 and 6. -/
def StepTests : Prop := ∀ (p : Profile) (N : Counts) (key : Key) (α : ℝ), p.Ok → GoodKey key → 2 ≤ α → α ≤ 1024 →
  Bounded (runOf (blindWith (p := p) N key.pub (lateTest key)) ({}, 0)) (runOf (blindWith N key.pub (midTest key.pub)) ({}, 0))
    fun y => N.tests * bits 167 + Real.exp (N.tests * loss p.k α) * y ^ (1 - 1 / α)
/-- From the draw in two steps to the draw on the coset. An attempt is tested at most once. -/
def StepCoset : Prop := ∀ (p : Profile) (N : Counts) (k : Public), p.Ok → Good k.1.2 →
  Bounded (runOf (blindWith (p := p) N k (midTest k)) ({}, 0)) (runOf (blind N k) ({}, 0)) fun y => smoothFactor ^ N.tries * y

/-! ## The blind vault as a signer of `Common/KeyOnly` -/
variable (p) in
structure Late where
  valid : Prop := False
  seen : Seen p := {}
  arc : Name → High := 0
  chal : Name → Option Chal := fun _ => none
/-- The blind vault that draws the unseen places of `w₁` afresh when the attempt is settled, reads the challenge, and gives a verdict under
this challenge alone. It refuses all calls under a key that is not good. -/
def lateStep (key : Key) (x : Ask p) (s : Late p) : Prog (KeyOnly.Ask High) Ask.Ans (x.Reply × Late p) :=
  let plain : Prog (KeyOnly.Ask High) Ask.Ans (x.Reply × Late p) :=
    (fun r => (r.1, { s with seen := r.2.1, arc := r.2.2 })) <$> sample (blind N key.pub x (s.seen, s.arc))
  if GoodKey key ∧ s.seen.Allows N x then match x, plain with
    | .key, _ => pure (some key.pub, { s with valid := True })
    | .settle a msg, _ => do
      let fill (w : High) : High := fun i => if p.slot i ∈ s.seen.tops a then s.arc a i else w i
      match ← call (R := Ask.Ans) (KeyOnly.Ask.attempt msg ((fun w => ([fill w], fill w)) <$> unif High)) with
      | none => pure (0, s)
      | some (o, w) => do
        let y := (o.head?.map (·.2)).getD 0
        let c := sampleInBall (← call (R := Ask.Ans) (KeyOnly.Ask.ball fun i => y (i.castLE (by norm_num))))
        pure (w, { s with seen := s.seen.note (.settle a msg) w, arc := update s.arc a w, chal := update s.chal a (some c) })
    | .verdict a v, plain => if s.chal a = some v.chal then plain else pure (none, s)
    | _, plain => plain
  else pure (x.refuse, s)
variable (p) in
abbrev late : Signer := { bare p N with
  State := Late p, Side := High, key := ideal Stock.key, start := {}, step := lateStep N, valid := (·.valid) }
def lateCaps : Caps := ⟨N.tries, 1, bits 3072⟩

/-- The game beside any vault `h` under one key, with the hash as a random oracle. -/
def beside {τ : Type} (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (pk : PK) (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (s : τ) :
    P Prop := do
  let (((msg, σ), B), _) ← (around C N A).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => sample (h x s)) s
  pure ((← accepts call 55 pk msg σ) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- A bound between two vaults holds for the game beside them. -/
def StepBeside : Prop := ∀ (p : Profile) (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (pk : PK) (τ τ' : Type)
  (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (h' : (x : Ask p) → τ' → PMF (x.Reply × τ')) s s' Φ,
  Bounded (runOf h s) (runOf h' s') Φ → Pr (beside N C A pk h s) ≤ Φ (Pr (beside N C A pk h' s'))
/-- The rules never refuse, a key that fails its test never wins, and bad matrices are paid for. -/
def StepRuled : Prop := ∀ (p : Profile) (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)), p.Ok → #C ≤ p.f →
  Pr (game C N A) ≤ bits 217 + (mean (ideal Stock.key) fun key =>
    if GoodKey key then .ofReal (Pr (beside N C A key.pub.pk (ruled N key) ({}, {}))) else 0).toReal
/-- The blind vault beside the hash is the late signer in the game of `Common/KeyOnly`. -/
def StepHash : Prop := ∀ (p : Profile) (N : Counts) (C : Finset p.Party) (A : Adversary p (Bytes × Sig)), p.Ok → #C ≤ p.f →
  (mean (ideal Stock.key) fun key => if GoodKey key then .ofReal (Pr (beside N C A key.pub.pk (blind N key.pub) ({}, 0))) else 0).toReal ≤
    Pr (gameAll (late p N) (lateCaps N) (Prod.fst <$> around C N A))
/-- Hop 8. -/
def StepClose : Prop := ∀ (p : Profile) (N : Counts), p.Ok →
  Close (late p N) (lateCaps N) (fun _ => True) (chain [⟨smoothFactor ^ N.tries, 1, 0⟩]) ∧
  Fresh (late p N) (lateCaps N) (fun _ => True) ∧ Light (late p N) 2

end MoulinCores
