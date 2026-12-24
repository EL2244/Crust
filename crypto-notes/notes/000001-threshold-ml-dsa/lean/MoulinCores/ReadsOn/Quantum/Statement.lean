import MoulinCores.Statement.Ends
import Fips204.ReadsOn.Statement
/-! # Serac where SampleInBall reads on, for quantum adversaries

The bounds hold for every game on ideal steps that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace MoulinCores.ReadsOn.Quantum
open Common Common.KeyOnly Finset Classical _root_.ReadsOn

/-- A game under one stock key, in three parts: whole answers a move, and New says that a message counts. -/
def underKey {X σ : Type} {R : X → Type} (start : σ) (whole : Key → (x : X) → σ → P (R x × σ)) (New : σ → Bytes → Prop) :
    Game Unit (Two (fun _ : Bytes => Out) R) (Bytes × Sig) :=
  .on (σ := Key × σ) (fun _ => unif Out) ((fun k => ((), k, start)) <$> sample (ideal Stock.key))
    (fun | .inl z, s => (·, s) <$> call z | .inr x, s => (fun r => (r.1, s.1, r.2)) <$> whole s.1 x s.2)
    fun o s => (fun ok => decide (ok ∧ New s.2 o.1)) <$> accepts call 55 s.1.pub.pk o.1 o.2
/-- `MoulinCores.game` in this form. -/
def parts {p : Profile} (C : Finset p.Party) (N : Counts) :=
  underKey (σ := Book p × Vault p) ({}, {}) (whole C N) fun s msg => s.1.key ≠ none ∧ msg ∉ s.1.signed
/-- This game has the model's chance. The step holds for classical and quantum adversaries with m moves, and a step of the game makes at most four calls of H. -/
def Step : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (v : Gains) (m : ℕ),
  v.Bounds Sum.isLeft (fun _ : Unit => A) → Sends Sum.isLeft (fun _ : Unit => A) m → (parts C N).chance (fun _ => A) = Pr (game C N A) ∧
  WithinGames (parts C N) alone Sum.isLeft (fun _ => A) (Pr (game C N A) + max 0 (v.search 1 (4 * (m + 2)) (1 / 2 ^ 425)))
/-- The bound of `MoulinCores.QuantumNumbers`. -/
def Numbers : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (F : Attacker p) (q d h m W : ℕ) (a : ℝ),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  q ≤ W → d ≤ W → h ≤ W → 64 * (m + 1) ≤ W →
  WithinGames (parts C N) alone Sum.isLeft F.shadow (bits 217 + N.tests * bits 166 +
    2 ^ (0.185 + a / 1024) * max (World.rom.nma65 true (forger N C (F.shadow ())) + W ^ 3 * bits 504) (bits a) +
    (Gains.quantum q d h).search 1 (4 * (m + 2)) (1 / 2 ^ 425))
/-- The bound of `MoulinCores.QuantumEnds`. -/
def Ends : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (F : Attacker p) (q d h m W D : ℕ) (E : End),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  q ≤ W → d ≤ D → h ≤ D → D ≤ W → (64 * (m + 1)) ^ 2 ≤ D * W → E.Ok →
  WithinGames (parts C N) alone Sum.isLeft F.shadow (bits 198 + N.tests * bits 166 +
    1.306 * (E.advantage (forger N C (F.shadow ())) + D * W ^ 2 * bits 504) + (Gains.quantum q d h).search 1 (4 * (m + 2)) (1 / 2 ^ 425))
end MoulinCores.ReadsOn.Quantum
