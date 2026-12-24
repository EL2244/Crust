import Common.Hops.Statement.Boxes
import Rime.Mldsa87.Masked.Proof.Box.IdealSpec
/-! # The masked form at ML-DSA-87: the steps from the ideal box to the problems

Each step bounds one form of the ideal box by another, or by an advantage in a problem. Ends joins them into endBound,
and Profiles counts the calls of the solvers of MLWE and SelfTargetMSIS. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Finset Function Shared.Games Common
/-- A claim on each frame, figures that fit it, and caller. -/
def Each (claim : ∀ (F : Frame) (_ : Figures) (_ : Caller F.t), Prop) : Prop := ∀ F φ B, F.Fit φ → claim F φ B
/-- Under the guard, the move from plain draws to the loop costs a factor loopFactor for each attempt, and the move back a
factor e² for each attempt. -/
def Loops : Prop := Each fun F φ B => ∀ real w,
  (ideal F φ real true .plain w).chance B ≤ loopFactor F φ ^ F.na * (ideal F φ real true (.loop .kept) w).chance B ∧
  (ideal F φ real true (.loop .kept) w).chance B ≤ φ.e ^ (2 * F.na) * (ideal F φ real true .plain w).chance B
/-- The guard goes at no cost and comes back at dA + dE. A weak win is a win on an input that was not programmed. -/
def Guards : Prop := Each fun F φ B => ∀ real m w, (ideal F φ real true m w).chance B ≤ (ideal F φ real false m w).chance B ∧
  (ideal F φ real false m w).chance B ≤ (ideal F φ real true m w).chance B + φ.dA + φ.dE ∧
  (ideal F φ real true m (.claim true)).chance B ≤ (ideal F φ real true m .unset).chance B
/-- From a real t* to a uniform one, at the advantage of toKey in MLWE. -/
def Keys : Prop := Each fun F φ B => ∀ w, (ideal F φ true false (.loop .kept) w).chance B ≤
  (ideal F φ false false (.loop .kept) w).chance B + mlweAt F.dist.exact ((toKey F w).run B)
/-- The released win is at most M/(M - 1) times a win on an input that was not programmed, for the least M, plus two
terms. A win on an attempt whose coins are all set and not all shown becomes such a win when a coin that was not shown
is flipped. The added terms pay for equal challenge inputs and for a challenge hash that is zero. -/
def Flips : Prop := Each fun F φ B => (ideal F φ false true .plain (.claim false)).chance B ≤
  F.least / (F.least - 1) * (ideal F φ false true .plain .unset).chance B + 8 * F.na ^ 2 * φ.cell + 8 * F.na / 2 ^ 512
/-- Discarded tries write their values too, at one step of hiding. -/
def Ghosts : Prop := Each fun F φ B => ∀ v : Gains, v.Bounds Call.isOra B →
  let μ := 2 * (F.na * (F.tries + 1) : ℕ) * φ.e * φ.cell; let x := |v.hideX 1 8 μ|; let e := |v.hideE 1 8 μ|
  (ideal F φ false true (.loop .kept) .unset).chance B ≤
    (ideal F φ false true (.loop .all) .unset).chance B + (e + 2 * x * √(1 + e) + x ^ 2)
/-- Tries call the hash in place of writing new values, at one step of reprogramming. -/
def Calls : Prop := Each fun F φ B => ∀ v : Gains, v.Bounds Call.isOra B → let m := F.na * (F.tries + 1)
  Near ((ideal F φ false true (.loop .all) .unset).chance B) ((ideal F φ false true (.loop .called) .unset).chance B)
    (v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) (v.freshE 1 (8 * m + 8) m (φ.e * φ.cell))
/-- A win on an input that was not programmed solves SelfTargetMSIS. -/
def Solves : Prop := Each fun F φ B => (ideal F φ false false (.loop .called) .unset).chance B ≤ selfTarget ((toSis F).run B)
/-- The same win is a key-only forgery under a uniform key, up to the price of renaming μ. -/
def Forges : Prop := Each fun F φ B => ∀ v : Gains, v.Bounds Call.isOra B → (ideal F φ false false (.loop .called) .unset).chance B ≤
  forge (fun _ => unif _) (rename ((toMu F).run B)) + (v.under id (16 * ((F.tries + 1) * F.na) + 16)).factor 2 2 (2 ^ 512)
/-- The bound on the ideal box with a real t*, the guard and plain draws. -/
def Ends : Prop := Each fun F φ B => ∀ (v : Gains) weak, v.Bounds Call.isOra B →
  (ideal F φ true true .plain (.claim weak)).chance B ≤ endBound F φ v B weak
/-- The answer to a call of the hash, from the table if there is one and the written values. -/
def reading {t : ℕ} (d : Option Constants.Table × Cover) : (x : Call t) → P x.Reply
  | .f y => read d.1 d.2 y | .deal _ => pure none | .draw _ => pure none | .peek .. => pure none
/-- The state holds no whole table, at most na attempts, and at most k written values for each attempt. -/
def Small (F : Frame) (k : ℕ) (s : State) : Prop :=
  s.g = none ∧ {y | s.set y ≠ none}.encard ≤ (k * s.atts.length : ℕ) ∧ s.atts.length ≤ F.na
/-- Each solver answers a call of the hash from its written values or by one call. toKey keeps at most eight written
values for each attempt and makes at most 9 (tries + 1) calls in a step. toSis keeps at most one and makes at most 16
(tries + 1). -/
def Profiles : Prop := ∀ (F : Frame) w,
  (toKey F w).Reads Call.isOra (fun _ => false) (fun s => (s.g, s.set)) (fun d x => Hop.lower (reading d x)) (fun _ => 1) ∧
  (toKey F w).Steps Call.isOra (fun _ => true) (Small F 8) (9 * (F.tries + 1)) ∧
  (toSis F).Reads Call.isOra (fun _ => true) (fun s => (s.g, s.set)) (fun d x => upper (reading d x)) id ∧
  (toSis F).Steps Call.isOra (fun _ => true) (Small F 1) (16 * (F.tries + 1))
end Rime.Mldsa87.MaskedForm.Core
