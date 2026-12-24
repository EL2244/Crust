import Common.Hops.Statement.Boxes
import Rime.Proof.Box.Ideal
noncomputable section
namespace Rime.Core
open Classical Finset Function Shared.Games Common
def Each (claim : ∀ (F : Frame) (_ : Figures) (_ : Caller F.t), Prop) : Prop := ∀ F φ B, F.Fit φ → claim F φ B
def Loops : Prop := Each fun F φ B => ∀ real w,
  (ideal F φ real true .plain w).chance B ≤ loopFactor F φ ^ F.na * (ideal F φ real true (.loop .kept) w).chance B ∧
  (ideal F φ real true (.loop .kept) w).chance B ≤ φ.e ^ (2 * F.na) * (ideal F φ real true .plain w).chance B
def Guards : Prop := Each fun F φ B => ∀ real m w, (ideal F φ real true m w).chance B ≤ (ideal F φ real false m w).chance B ∧
  (ideal F φ real false m w).chance B ≤ (ideal F φ real true m w).chance B + φ.dA + φ.dE ∧
  (ideal F φ real true m (.claim true)).chance B ≤ (ideal F φ real true m .unset).chance B
def Keys : Prop := Each fun F φ B => ∀ w, (ideal F φ true false (.loop .kept) w).chance B ≤
  (ideal F φ false false (.loop .kept) w).chance B + mlweAt F.dist.exact ((toKey F w).run B)
def Flips : Prop := Each fun F φ B => (ideal F φ false true .plain (.claim false)).chance B ≤
  F.least / (F.least - 1) * (ideal F φ false true .plain .unset).chance B + 8 * F.na ^ 2 * φ.cell + 8 * F.na / 2 ^ 384
def Ghosts : Prop := Each fun F φ B => ∀ v : Gains, v.Bounds Call.isOra B →
  let μ := 2 * (F.na * (F.tries + 1) : ℕ) * φ.e * φ.cell; let x := |v.hideX 1 8 μ|; let e := |v.hideE 1 8 μ|
  (ideal F φ false true (.loop .kept) .unset).chance B ≤
    (ideal F φ false true (.loop .all) .unset).chance B + (e + 2 * x * √(1 + e) + x ^ 2)
def Calls : Prop := Each fun F φ B => ∀ v : Gains, v.Bounds Call.isOra B → let m := F.na * (F.tries + 1)
  Near ((ideal F φ false true (.loop .all) .unset).chance B) ((ideal F φ false true (.loop .called) .unset).chance B)
    (v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) (v.freshE 1 (8 * m + 8) m (φ.e * φ.cell))
def Solves : Prop := Each fun F φ B => (ideal F φ false false (.loop .called) .unset).chance B ≤ selfTarget ((toSis F).run B)
def Forges : Prop := Each fun F φ B => ∀ v : Gains, v.Bounds Call.isOra B → (ideal F φ false false (.loop .called) .unset).chance B ≤
  forge (fun _ => unif _) (rename ((toMu F).run B)) + (v.under id (16 * ((F.tries + 1) * F.na) + 16)).factor 2 2 (2 ^ 512)
def Ends : Prop := Each fun F φ B => ∀ (v : Gains) weak, v.Bounds Call.isOra B →
  (ideal F φ true true .plain (.claim weak)).chance B ≤ endBound F φ v B weak
def reading {t : Rounding} (d : Option Constants.Table × Cover) : (x : Call t) → P x.Reply
  | .f y => read d.1 d.2 y | .deal _ => pure none | .draw _ => pure none | .peek .. => pure none
def Small (F : Frame) (k : ℕ) (s : State) : Prop :=
  s.g = none ∧ {y | s.set y ≠ none}.encard ≤ (k * s.atts.length : ℕ) ∧ s.atts.length ≤ F.na
def Profiles : Prop := ∀ (F : Frame) w,
  (toKey F w).Reads Call.isOra (fun _ => false) (fun s => (s.g, s.set)) (fun d x => Hop.lower (reading d x)) (fun _ => 1) ∧
  (toKey F w).Steps Call.isOra (fun _ => true) (Small F 8) (9 * (F.tries + 1)) ∧
  (toSis F).Reads Call.isOra (fun _ => true) (fun s => (s.g, s.set)) (fun d x => upper (reading d x)) id ∧
  (toSis F).Steps Call.isOra (fun _ => true) (Small F 1) (16 * (F.tries + 1))
end Rime.Core
