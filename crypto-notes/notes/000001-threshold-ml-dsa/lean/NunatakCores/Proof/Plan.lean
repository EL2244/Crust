import NunatakCores.Proof.Base
import Common.KeyOnly.Statement.Together
import Common.KeyOnly.Statement.Unguarded
/-! # The hybrid games and the steps between them -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile}

/-! ## Attempts move to copies -/
/-- Attempts before `k` read copies, attempt `k` is entered by `X`, and later ones are true. -/
def mix (A : Mat) (k : ℕ) (X : Entry p) : ℕ → Entry p := fun j => if j < k then copyEntry A else if j = k then X else trueEntry A
/-- An entry that draws its items afresh and sets the originals to them. -/
def redrawEntry (A : Mat) : Entry p := fun σ a π V => (fun x => (p.cells (x.term A σ.R), V.plant a π x)) <$> (σ.fresh >>= onItems)
/-- An entry whose cells are apart from its items, which are drawn afresh. -/
def blindEntry (copies : Bool) : Entry p := fun σ a π V => do
  let own ← p.cells <$> unif (Vec 6 Fq)
  let x ← σ.fresh >>= onItems
  pure (own, if copies then V.copy a x else V.plant a π x)
/-- A test that is asked on `E_k` alone. -/
def onLost {α : Type} (k : ℕ) (F : α × Seen p → ℝ≥0∞) (r : α × Seen p) : ℝ≥0∞ := F r * ind (r.2.Lost k)

/-- The items of attempt `k` are unread when it starts, so they may be drawn again. -/
def StepRedraw : Prop := ∀ (p : Profile) (Q k : ℕ) (g : Bytes → Out) (key : Key) (α : Type) (D : Caller p α) (F : α × Seen p → ℝ≥0∞),
  (∀ r, F r ≤ 1) → value Q (direct g key (mix key.1.2 k (trueEntry key.1.2))) {} D F =
    value Q (direct g key (mix key.1.2 k (redrawEntry key.1.2))) {} D F
/-- Lemma 3 along a run. -/
def StepBlind : Prop := ∀ (p : Profile) (Q k : ℕ) (g : Bytes → Out) (key : Key) (α : Type) (D : Caller p α) (F : α × Seen p → ℝ≥0∞),
  (∀ r, F r ≤ 1) → value Q (direct g key (mix key.1.2 k (blindEntry false))) {} D (onLost k F) =
    value Q (direct g key (mix key.1.2 k (blindEntry true))) {} D (onLost k F)
/-- The game in which all attempts read copies. -/
def detached (Q : ℕ) (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  play Q A key (fun _ => copyEntry key.1.2) fun _ => True
def DetachPhase : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)), p.Ok →
  Pr (game Q A) ≤ Pr (detached Q A) +
    ∑ k ∈ range Q, (World.rom.mlwe p.mask (detach Q A false k) - World.rom.mlwe p.mask (detach Q A true k))

/-! ## The detached game as a signer of `Common/KeyOnly` -/
/-- The signer that draws an attempt when it is settled, and reads the hash. Other calls are those of `program`, which call nothing. -/
def lateStep (Q : ℕ) (key : Key) (x : Ask p) (s : Seen p × (Name → Outcome)) :
    Prog (KeyOnly.Ask (Draw p)) Ask.Ans (x.Reply × Seen p × (Name → Outcome)) :=
  let plain : Prog (KeyOnly.Ask (Draw p)) Ask.Ans (x.Reply × Seen p × (Name → Outcome)) :=
    (fun r => (some r.1.1, s.1.note x r.1.1, r.2)) <$>
      (program (trueSettle key) key.pub x s.1 s.2).via fun ct => call (R := Ask.Ans) (KeyOnly.Ask.ball ct)
  if s.1.Allows Q x then match x, plain with
    | .settle a msg ρ, _ => do
      let t := s.1.tries a
      match ← call (R := Ask.Ans) (KeyOnly.Ask.attempt msg
          ((fun x => ([x.top t.setting ρ], x)) <$> t.setting.real key.1.2 (t.own.getD 0))) with
      | none => pure (none, s)
      | some (o, x) => do
        let y := (o.head?.map (·.2)).getD 0
        let c := sampleInBall (← call (R := Ask.Ans) (KeyOnly.Ask.ball fun i => y (i.castLE (by norm_num))))
        let r := (x.top t.setting ρ, c)
        pure (some r, s.1.note (.settle a msg ρ) r, update s.2 a (x.outcome key.2 t.setting ρ c))
    | _, plain => plain
  else pure (none, s)
variable (p) in
abbrev late (Q : ℕ) : Signer := { programmed (p := p) Q simSettle with
  State := Seen p × (Name → Outcome), Side := Draw p, key := ideal Stock.key, start := ({}, fun _ => (0, none)), step := lateStep Q
  valid := fun _ => True }
def lateCaps (Q : ℕ) : Caps := ⟨Q, 1, 1 / 2 ^ 4604⟩
/-- All draws of an attempt wait until it is settled or spoiled. -/
def StepLate : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)), p.Ok →
  Pr (detached Q A) ≤ Pr (gameAll (late p Q) (lateCaps Q) A)
/-- Lemma 4 makes the points fresh under most matrices. -/
def StepFresh : Prop := ∀ (p : Profile) (Q : ℕ), p.Ok → Light (late p Q) 2 ∧
  ∃ good, Fresh (late p Q) (lateCaps Q) good ∧ spoilt (late p Q) good ≤ Q / 2 ^ 395
/-- Once all challenges are written over the hash, each attempt in turn is simulated. -/
def StepSwap : Prop := ∀ (p : Profile) (Q : ℕ) (A : Adversary p (Bytes × Sig)), p.Ok →
  Pr (writtenAll (late p Q) (lateCaps Q) A) ≤ Pr (KeyOnly.simulated (late p Q) Stock.key A) +
    ∑ k ∈ range Q, World.rom.mlwe p.mask (swap Q A k) + Q / 2 ^ 300
end NunatakCores
