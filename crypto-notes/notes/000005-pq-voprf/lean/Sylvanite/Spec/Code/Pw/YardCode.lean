import Sylvanite.Spec.Code.Pw.YardPlays
import Sylvanite.Spec.Code.Pw.Joined
/-! The raid on the whole web server, played by code/pw on the core's API, and the claims as bounds on that code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

open Classical in
noncomputable def onYard {α} (rates tenant)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) (O : Bytes → Block) :=
  @yard _ (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) α rates tenant fun a b f => decide (win a b f)

/-- The verdicts of `Yard.guessing` and `Yard.forging`. -/
noncomputable def onGuessing (rates tenant g p) := onYard X rates tenant fun (x : Bytes) b f =>
  b.pw.map Prod.snd = some x ∧ b.Fair false g (g + 1) p ∧ f = none
noncomputable def onForging (rates tenant g p) := onYard X rates tenant fun (_ : Unit) _ f => ∃ b ∈ f, b.Fair false g g p

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (β : Budget → ℝ≥0∞)
  (thief : ∀ {α}, Bytes → Adv M (Option Bool) Op Op.Ans α → Adv M (Option Bool) Raid.Op Raid.Op.Ans α)

/-- `Yard.Raided` on the code, for tenants below 2^20 bytes. -/
structure RaidedOnCode : Prop where
  covers : ∀ α rates tenant (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) A b m T O,
    Op.weights.Bounds A b → Calls A (Sum.elim Op.fee fun _ => 0) m →
    o.fits (Op.weights.count (b.playing m)) (Op.weights.extra (b.playing m)) T →
    o.Covers Raid.Op.weights (b.playing m) T (thief tenant ((onYard X rates tenant win O).clip A))
  guessing : ∀ rates (tenant : Bytes) g p A b m T O, tenant.length < 2 ^ 20 → Calls A (Sum.elim Op.fee fun _ => 0) m →
    Op.weights.Bounds A b →
    let b := b.playing m
    let c := onGuessing X rates tenant g p
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    wins N c A ≤ p + μ (g + 1) (work b) + o.at' Raid.Op.weights b T (Raid.guessing X.shapes (ratesV rates) false g p)
      (thief tenant ((c O).clip A)) + δ b.calls (work b) + β b
  forging : ∀ rates (tenant : Bytes) g p A b m T O, tenant.length < 2 ^ 20 → Calls A (Sum.elim Op.fee fun _ => 0) m →
    Op.weights.Bounds A b →
    let b := b.playing m
    let c := onForging X rates tenant g p
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    wins N c A ≤ p + μ g (work b) + o.at' Raid.Op.weights b T (Raid.forging X.shapes (ratesV rates) false g p)
      (thief tenant ((c O).clip A)) + δ b.calls (work b) + β b

end Sylvanite.Impl.Pw.YardPlay
