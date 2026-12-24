import Graupel.Statement.Circuit.Follows
open Common Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel (chance)
open Graupel.Proof.Two.Actual (engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (error)

def Peak : Prop := chance (partsOf sparseTernary) (fun v => ∃ σ : Emb, smax < ‖σ (RingSk.element v)‖) ≤ .ofReal (2 ^ (-133 : ℝ))
def Heavy : Prop :=
  chance (partsOf sparseTernary) (fun v => etot < ∑ σ : Emb with Kept σ, ‖σ (RingSk.element v)‖ ^ 2) ≤ .ofReal (2 ^ (-133 : ℝ))
def Second : Prop :=
  chance (coefficientsOf ternary) (fun y => ∃ σ : Emb, s2max < ‖σ (RingSk.ofOk (RingOk.element y))‖) ≤ .ofReal (2 ^ (-133 : ℝ))
def Line : Prop := chance (partsOf sparseTernary) (fun v => ∃ σ : Emb, ex < ∑ τ : Emb with odd τ = odd σ, ‖τ (RingSk.element v)‖ ^ 2) ≤
  .ofReal (2 ^ (-133 : ℝ))
def Far : Prop := chance (partsOf (gauss 4.53)) (42200 < Rows.size ·) ≤ .ofReal (2 ^ (-1000 : ℝ)) ∧
  chance (partsOf (gauss 284.3)) (prf < Rows.size ·) ≤ .ofReal (2 ^ (-1000 : ℝ))

def Short : Prop := ∀ s ∈ testedKey.support, ((∀ i, |s.1 i| ≤ 32) ∧ ∀ i, |s.2 i| ≤ 32) ∧
  ∀ γ ∈ (roundedGamma (gammaCentre s)).support, ∀ c, GoodChallenge c → |((∑ i, autocorrelation c i * γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)
def Quiet (l : List Row) (e : RowValues l) : Prop := ∀ i : Fin l.length, ∃ v, Rows.size v ≤ 42200 ∧
  ((∃ b, l[i].kind = .seed b) → v = 0) ∧ e i = RingSk.reduce _ (RingSk.element v)
def errorS {K : ℕ} {Z : Band K} {dS : Fin K → ℂ} (κ : Up.Keys (engine Z dS)) : (engine Z dS).main.R :=
  κ.table.main + κ.table.a * (engine Z dS).main.into κ.x - (engine Z dS).pay κ.x κ.k.s κ.k.γ
def Phased : Prop := ∀ K (Z : Band K) dS (κ : Up.Keys (engine Z dS)) d G, Inside (RingSk.element κ.x.1) →
  (∀ σ : Emb, ‖σ (RingSk.ofOk (RingOk.element κ.x'))‖ ≤ s2max) → (∀ b, Rows.size (κ.x.2 b) ≤ prf) →
  ((∀ i, |κ.k.s.1 i| ≤ 32) ∧ ∀ i, |κ.k.s.2 i| ≤ 32) → Quiet rowsUnderSk (errorS κ) →
  Quiet rowsUnderOk (error κ κ.table).1 → d.1 = 0 → Lifts (added κ.table d) G → Dealt G (hidden κ)

end Graupel.Proof.Noise.Tail
