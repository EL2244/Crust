import Pingo.Statement.Protocol
import Pingo.Scores.Statement.Attempt
import JointTest.Statement.Held
import JointTest.Statement.Core

/-! # Pingo: exact draws, and the game on attempts

The private draws of an attempt as exact samples in real arithmetic (`exact`), the key check on a part (`Part.Passes`), and what
Pingo fixes in the game on attempts that it shares with Glaze (`test`).

A signer draws a uniform unit vector `â` and rounds it to `a`, as line 4 of Direction does. It draws the radius `ϱ` from the chi
distribution within its shell, where the lowest shell begins at 8, and puts `g = ϱ O â`. The nonce and the score follow from
`g`. The real values are held as their distribution given all that was computed from them (`JointTest.look`).

Each set of `T'` parties is a team, which leaves out the keys of `proofs/pingo.md` on small families. The draw `tilted` is one step here, and
`Statement/Looped` writes it as a loop. The bit `cannot prove` is always false, and `watched` and `twist` are not read, since a failed
proof is priced before this game. -/
noncomputable section
namespace Pingo
open Classical Finset Function MeasureTheory ProbabilityTheory
open Common Coin Relation JointTest
open scoped ENNReal

/-- The variances `V₁` and `V₂` of `Σ₀`. -/
def variances (r : Row) : ℝ × ℝ := ((r.dev1 ^ 2 / r.active : ℕ), ((r.dev2 ^ 2 / r.active : ℕ) : ℝ) - 5592406)
/-- What the key check reads of a part, with `κ` over `ϖ` and `B = B̃/ϖ`. -/
def Part.checked (r : Row) (x : Part) : Glaze.Checked 11 where
  poly := x.rest
  kappa m := (whole x.kappa m : ℤ) / varpi
  dev p := √(if p.val < 5 then (variances r).1 else (variances r).2)
  round := 16
  reserve := max (1200 ^ 2 / (variances r).2) (32 * 1183 ^ 2 / (variances r).1)
  len := dev r
/-- The part passes the key check. -/
def Part.Passes (r : Row) (x : Part) : Prop := JointTest.Passes (x.checked r) 49 44.76
/-- The signer of the padded latent at the challenge `c`. -/
def Part.party (r : Row) (x : Part) (c : Challenge) : Glaze.Party (11 * 256) 256 := (x.checked r).party fun k => c k

/-- The radius within shell `l`. -/
def radiusLaw (l : ℕ) : Measure ℝ := (Glaze.chiLaw 257)[|Set.Ioc (max 8 (Scores.edge 257 l)) (Scores.reach 257 l)]
/-- The rotation of an attempt, and the distribution of its direction and radius. -/
abbrev Held := (Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) × Measure (Glaze.Vec 257 × ℝ)
/-- The latent `g = ϱ O â`. -/
def latentOf (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (x : Glaze.Vec 257 × ℝ) : Glaze.Vec 257 := x.2 • O x.1
/-- The exact draws. -/
def exact (r : Row) (tw : Twists) : Draws tw.W where
  Held := Held
  fix := do
    let u ← Scores.shift
    let a ← look (Glaze.sphereLaw 257) fun x => Squares.direction fun t => ⌊2 ^ 80 * x t⌋
    pure (fun | .dir t => a.1 t | .u => u, LinearIsometryEquiv.refl _ _, a.2.map (·, 0))
  commit A x w e h := (fun y => (y.1, tw.turn w, y.2)) <$>
    look ((h.2.map Prod.fst).prod (radiusLaw (Scores.shell (Scores.rank (e .u) (tw.shift w))))) fun z =>
      nonceLaw (images A) (x.party r 0) (latentOf (tw.turn w) z)
  score x c h := (fun y => (y.1, h.1, y.2)) <$> look h.2 fun z => Scores.scoreLaw ((x.party r c).padded (latentOf h.1 z))
  radius h := mix h.2 fun z => pure ⌊2 ^ 112 * z.2⌋

variable (Γ : Family) (C : Finset (Party Γ))
/-- An active set. -/
abbrev Team := {A : Finset (Party Γ) // #A = Γ.row.active}
/-- What the dealer draws beside the key. -/
abbrev Dealt := Γ.X × (Party Γ → Finset (Party Γ) → Part)
/-- A rest as a pair. -/
def Part.pair (x : Part) : RealPair := parts fun i => x.rest i.divNat i.modNat

/-- What the proof hands to the adversary of a deal, when the parties in `C` are corrupt, and what it gives. -/
structure Handed where
  Open : Type
  seen : Dealt Γ → Open
  more : Open → Γ.X
  /-- The parts of the corrupt parties. -/
  part : Open → Party Γ → Finset (Party Γ) → Part
  /-- The rests, and the shares, of the honest members of a team sum to the key plus these vectors. -/
  (rests : Open → Team Γ → RealPair) (shares : Open → Team Γ → Vec 5 Fq)
variable {Γ C} in
/-- The deal has these properties, and each part of a team passes the key check. -/
structure Handed.Fits (h : Handed Γ) (C : Finset (Party Γ)) (d : Dealt Γ) (s : Pair) : Prop where
  more : h.more (h.seen d) = d.1
  part : ∀ i ∈ C, h.part (h.seen d) i = d.2 i
  rests : ∀ A : Team Γ, ∑ i ∈ A.1 \ C, (d.2 i A.1).pair = JointTest.real s + h.rests (h.seen d) A
  shares : ∀ A : Team Γ, ∑ i ∈ A.1 \ C, (d.2 i A.1).share = modq s.1 + h.shares (h.seen d) A
  passes : ∀ A : Team Γ, ∀ i ∈ A.1, (d.2 i A.1).Passes Γ.row

section Test
variable {Γ C} (A : Team Γ) (e : Party Γ → Option Early) (ω : Party Γ → Γ.tw.W) (c : Challenge)
/-- The scores that a cheater can prove. A void rotation allows none. -/
def provable (j : Party Γ) : Set ℤ := if Γ.tw.void (ω j) then ∅ else allowed Γ.row c (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)) (e j)
variable (C)
/-- Each cheater of the team can prove some score. -/
def Open : Prop := ∀ j ∈ A.1 ∩ C, (provable e ω c j).Nonempty
/-- `m⁺` and `m⁻`, the largest and the least total that the cheaters can prove. -/
def top : ℤ := ∑ j ∈ A.1 ∩ C, sSup (provable e ω c j)
def bottom : ℤ := ∑ j ∈ A.1 ∩ C, sInf (provable e ω c j)
/-- The distribution of the honest total, for uncut latents. -/
def honest : PMF ℤ := Scores.honestTotal ↥(A.1 \ C) (dev Γ.row)
/-- The lack, which is zero if some cheater can prove no score. -/
def lackAt (v : ℤ) : ℝ≥0∞ := if Open C A e ω c then Γ.row.lack (honest C A) (top C A e ω c) (bottom C A e ω c) v else 0
/-- The weights of the tilted draw. -/
def tilt (x : (Party Γ → Γ.tw.W) × ℤ) : ℝ≥0∞ :=
  unif (Party Γ → Γ.tw.W) x.1 * (Γ.row.upsilon (honest C A) x.2 + lackAt C A e x.1 c x.2)
end Test

/-- What Pingo fixes in the game on attempts. -/
@[reducible] def test (h : Handed Γ) (some : 0 < Γ.row.active) : JointTest.Test where
  Known := Dealt Γ
  Open := h.Open
  seen := h.seen
  Team := Team Γ
  Member := Party Γ
  Twist := Γ.tw.W
  Latent := Γ.draws.Held
  Entries := Party Γ → Option Early
  Toss := Party Γ → Γ.tw.W
  Proof := Party Γ → ℤ
  crew A := A.1 \ C
  rules := Γ.rules
  dev := (√((variances Γ.row).1 + 256), √((variances Γ.row).2 + 256))
  rest d _ A i := (d.2 i A.1).pair
  off := h.rests
  draw d k A i w := do
    let x ← Γ.draws.fix; let y ← Γ.draws.commit k.1.2 (d.2 i A.1) w x.1 x.2
    pure (y.2, parts y.1)
  score d _ A i z c := (fun y => (y.1, false)) <$> Γ.draws.score (d.2 i A.1) c z
  coin := Γ.row.flagged
  toss _ := unif _
  passes A e ω c v n := (∀ j ∈ A.1 ∩ C, n j ∈ provable e ω c j) ∧ Γ.row.InWindow ((v + ∑ j ∈ A.1 ∩ C, n j : ℤ) : Score)
  total A := do let E ← Γ.row.flagged; pure (E.1 + (← honest C A), E.2)
  tilted A e c := if h : tsum (tilt C A e c) ≠ 0 ∧ tsum (tilt C A e c) ≠ ⊤ then .normalize _ h.1 h.2 else pure (Classical.arbitrary _)
  top A := upsilonInf (honest C A)
  safe A e ω c v := Open C A e ω c ∧ Γ.row.v0 - top C A e ω c ≤ v ∧ v < Γ.row.v1 - bottom C A e ω c
  watched A := A.1.min' (card_pos.1 (some.trans_eq A.2.symm))
  twist _ ω := Classical.arbitrary _
end Pingo
